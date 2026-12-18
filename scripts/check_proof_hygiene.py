#!/usr/bin/env python3
"""
Track B+ Proof Hygiene & Quality Ratchet Linter (`scripts/check_proof_hygiene.py`).

Enforces:
1. Strict ZERO `partial def` and ZERO panicking ops (`[i]!`, `.back!`, `.head!`,
   `.get!`, `fromUTF8!`, `panic!`) in every file listed in `ZERO_PARTIAL_FILES`
   and `ZERO_PANIC_FILES` (grown at each Track B+ phase).
2. Global monotonically non-increasing ratchets (`MAX_GLOBAL_PARTIALS`,
   `MAX_GLOBAL_BANGS`) across all production modules under `LeanEmscripten/`
   (excluding `Proofs.lean` and `Proofs/`).
3. Zero `sorry` / `admit` / `native_decide` / `bv_decide` / custom `axiom`
   anywhere in `LeanEmscripten/Proofs*` (defense-in-depth alongside `ProofAudit`).
"""

import argparse
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BASE = os.path.join(ROOT, "LeanEmscripten")

# Global ratchets — lowered monotonically at every Track B+ phase!
MAX_GLOBAL_PARTIALS = 0
MAX_GLOBAL_BANGS = 793

# Files required to have ZERO `partial def` (strictly enforced — ALL production modules!).
ZERO_PARTIAL_FILES = {
    "AbiFingerprint.lean",
    "Building.lean",
    "Cache.lean",
    "Cmdline.lean",
    "Compile.lean",
    "Config.lean",
    "Diagnostics.lean",
    "Driver/Emcc.lean",
    "Emscript.lean",
    "Encoding/Base64.lean",
    "Encoding/Hash.lean",
    "Encoding/Leb128.lean",
    "Encoding/Lz4.lean",
    "Encoding/Vlq.lean",
    "FeatureMatrix.lean",
    "FileLock.lean",
    "Html.lean",
    "Js/Ast.lean",
    "Js/Eval.lean",
    "Js/Jsifier.lean",
    "Js/Lexer.lean",
    "Js/Manipulation.lean",
    "Js/Modules.lean",
    "Js/Optimizer.lean",
    "Js/ParseTools.lean",
    "Js/Parser.lean",
    "Js/Preprocessor.lean",
    "Js/Printer.lean",
    "Link.lean",
    "Main.lean",
    "Ports.lean",
    "Process.lean",
    "ResponseFile.lean",
    "Settings.lean",
    "SysIO.lean",
    "SystemLibs.lean",
    "TempFiles.lean",
    "Tools/Binutils.lean",
    "Tools/BuildWrappers.lean",
    "Tools/EmSymbolizer.lean",
    "Tools/Embuilder.lean",
    "Tools/Emrun.lean",
    "Tools/FilePackager.lean",
    "Tools/Profiler.lean",
    "Tools/WasmSourceMap.lean",
    "Tools/WebIdlBinder.lean",
    "Utils.lean",
    "Version.lean",
    "Wasm/Asyncify.lean",
    "Wasm/CtorEval.lean",
    "Wasm/ElasticStack.lean",
    "Wasm/ElasticStack/Codegen.lean",
    "Wasm/ElasticStack/Target.lean",
    "Wasm/ElasticStack/Validate.lean",
    "Wasm/Encoder.lean",
    "Wasm/Finalize.lean",
    "Wasm/LocalColoring.lean",
    "Wasm/MetaDce.lean",
    "Wasm/Metadata.lean",
    "Wasm/Optimize.lean",
    "Wasm/Parser.lean",
    "Wasm/SizePasses.lean",
    "Wasm/Split.lean",
    "Wasm/TailCallOpt.lean",
    "Wasm/Types.lean",
}

# Files required to have ZERO panicking ops (`!`, `fromUTF8!`, `panic!`).
ZERO_PANIC_FILES = {
    "AbiFingerprint.lean",
    "Building.lean",
    "Cache.lean",
    "Cmdline.lean",
    "Compile.lean",
    "Diagnostics.lean",
    "Driver/Emcc.lean",
    "Encoding/Leb128.lean",
    "Encoding/Vlq.lean",
    "FeatureMatrix.lean",
    "FileLock.lean",
    "Html.lean",
    "Js/Ast.lean",
    "Js/Eval.lean",
    "Js/Lexer.lean",
    "Js/Manipulation.lean",
    "Js/Modules.lean",
    "Js/Parser.lean",
    "Js/Preprocessor.lean",
    "Js/Printer.lean",
    "Link.lean",
    "Main.lean",
    "Ports.lean",
    "ResponseFile.lean",
    "SysIO.lean",
    "SystemLibs.lean",
    "TempFiles.lean",
    "Tools/Emrun.lean",
    "Version.lean",
    "Wasm/Encoder.lean",
    "Wasm/Types.lean",
}

# Prefixes where EVERY new module must have ZERO `partial` AND ZERO `!`.
STRICT_DIR_PREFIXES = (
    "Wasm/Spec/",
    "Js/Spec/",
)

PARTIAL_RE = re.compile(r"^\s*(?:(?:private|protected|noncomputable)\s+)*(?:partial|unsafe)\s+(?:def|instance)\b", re.M)
BANG_RE = re.compile(r"\]!|\.back!|\.head!|\.get!|\.set!|\.pop!|fromUTF8!|\bpanic!|\bunreachable!")
PROOF_FORBIDDEN_RE = re.compile(r"\b(?:sorry|admit|native_decide|bv_decide|sorryAx|ofReduceBool|trustCompiler)\b|^\s*axiom\b", re.M)


def _match_lean_char_lit(text: str, i: int) -> int:
    """If text[i:] starts a Lean char literal ('c', '\\n', '\\xHH', '\\uHHHH'), return end index, else -1."""
    n = len(text)
    if i >= n or text[i] != "'":
        return -1
    # Do not mistake identifier prime (e.g. `x'`, `st'`, `a0'`) for a char literal.
    if i > 0 and (text[i - 1].isalnum() or text[i - 1] in "_?!'"):
        return -1
    if i + 2 < n and text[i + 1] == "\\":
        esc = text[i + 2]
        if esc == "x" and i + 5 < n and text[i + 5] == "'":
            return i + 6
        if esc == "u" and i + 7 < n and text[i + 7] == "'":
            return i + 8
        if i + 3 < n and text[i + 3] == "'":
            return i + 4
        return -1
    if i + 2 < n and text[i + 1] != "'" and text[i + 1] != "\n" and text[i + 2] == "'":
        return i + 3
    return -1


def strip_comments_and_strings(text: str) -> str:
    """Strip `-- ...` line comments, `/- ... -/` block comments, string literals, and char literals."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if text[i:i+2] == "/-":
                depth += 1
                i += 2
            elif text[i:i+2] == "-/":
                depth -= 1
                i += 2
            elif text[i] == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
        elif in_str:
            if text[i] == "\\" and i + 1 < n:
                i += 2
            elif text[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if text[i:i+2] == "/-":
                depth = 1
                i += 2
            elif text[i:i+2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            elif text[i] == "'":
                end_ch = _match_lean_char_lit(text, i)
                if end_ch != -1:
                    out.append(" ")
                    i = end_ch
                else:
                    out.append(text[i])
                    i += 1
            elif text[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(text[i])
                i += 1
    return "".join(out)


def main() -> int:
    parser = argparse.ArgumentParser(description="Track B+ proof hygiene ratchet linter")
    parser.add_argument("--report", action="store_true", help="Print per-file table")
    args = parser.parse_args()

    files = sorted(glob.glob(os.path.join(BASE, "**", "*.lean"), recursive=True))
    prod = [f for f in files if "/Proofs/" not in f and not f.endswith("/Proofs.lean")]
    proofs = [f for f in files if "/Proofs/" in f or f.endswith("/Proofs.lean")]

    total_partials = 0
    total_bangs = 0
    errors = []

    for f in prod:
        rel = os.path.relpath(f, BASE)
        raw = open(f, encoding="utf-8").read()
        clean = strip_comments_and_strings(raw)
        p_cnt = len(PARTIAL_RE.findall(clean))
        b_cnt = len(BANG_RE.findall(clean))
        total_partials += p_cnt
        total_bangs += b_cnt

        if args.report:
            print(f"{rel:42s} partial={p_cnt:2d} bang={b_cnt:3d}")

        strict_dir = any(rel.startswith(pfx) for pfx in STRICT_DIR_PREFIXES)
        if (rel in ZERO_PARTIAL_FILES or strict_dir) and p_cnt > 0:
            errors.append(f"FAIL: {rel} has {p_cnt} `partial`/`unsafe` def(s) (must be 0)")
        if (rel in ZERO_PANIC_FILES or strict_dir) and b_cnt > 0:
            errors.append(f"FAIL: {rel} has {b_cnt} panicking ops (`!`/`panic!`/`unreachable!`) (must be 0)")

    # Check #3: defense-in-depth scan over all `LeanEmscripten/Proofs*` files
    for pf in proofs:
        rel = os.path.relpath(pf, BASE)
        clean = strip_comments_and_strings(open(pf, encoding="utf-8").read())
        m = PROOF_FORBIDDEN_RE.search(clean)
        if m:
            errors.append(f"FAIL: {rel} contains forbidden proof token `{m.group(0).strip()}`")

    if total_partials > MAX_GLOBAL_PARTIALS:
        errors.append(
            f"FAIL: global `partial`/`unsafe` count {total_partials} exceeds ratchet {MAX_GLOBAL_PARTIALS}"
        )
    if total_bangs > MAX_GLOBAL_BANGS:
        errors.append(
            f"FAIL: global panicking ops count {total_bangs} exceeds ratchet {MAX_GLOBAL_BANGS}"
        )

    if errors:
        for e in errors:
            print(e, file=sys.stderr)
        return 1

    print(
        f"OK: Track B+ hygiene ratchet passed "
        f"(files={len(prod)}, proofs={len(proofs)}, partial={total_partials}/{MAX_GLOBAL_PARTIALS}, "
        f"bang={total_bangs}/{MAX_GLOBAL_BANGS}, "
        f"strict_zero_partial={len(ZERO_PARTIAL_FILES)}, strict_zero_panic={len(ZERO_PANIC_FILES)})."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
