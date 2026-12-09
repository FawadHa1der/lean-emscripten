# Upstream Emscripten 7.0.3 Findings & Self-Caught Fixes

During the formal verification pass over `lean-emscripten` (branch `formal-verification`), systematically proving round-trip, completeness, termination, and structural invariants against the Emscripten 7.0.3 specification uncovered **7 real, reproducible bugs/gaps in parent upstream Emscripten 7.0.3** (`/home/antigravity/.emsdk/upstream/emscripten`) and **2 real defects in `lean-emscripten` itself** (both immediately fixed and locked down by kernel proofs).

Every upstream finding below was verified directly against the upstream Emscripten 7.0.3 source tree and reproduced live in Python 3.12 / Node.js.

---

## Summary Table

| # | Upstream File & Lines | Severity | Bug Summary | `lean-emscripten` Prevention |
|---|---|---|---|---|
| **1** | `tools/wasm-sourcemap.py:145–147` | **High** | Python 2→3 `str(bytes)` bug makes `--strip` dead code (never strips debug sections) | `Wasm.stripOptSections` + **Theorems 54a–54d** ([`WasmPasses.lean`](../LeanEmscripten/Proofs/WasmPasses.lean)) |
| **2** | `tools/wasm-sourcemap.py:163–166` | **High** | `len(url)` emits UTF-16/codepoint count instead of UTF-8 byte length → malformed Wasm custom section for non-ASCII URLs | `Wasm.pushString` uses `s.utf8ByteSize` + **Theorem 50b** ([`WasmBinary.lean`](../LeanEmscripten/Proofs/WasmBinary.lean)) |
| **3** | `tools/response_file.py:17–38, 71–75, 105–119` | **High** | 5 bugs: corrupts `'` into `\'` inside `"..."`, drops `""`, splits on `\t`/`\n`, drops `-Wl,` prefix on `-Wl,@rsp`, infinite recursion on cyclic `@a ↔ @b` | `ResponseFile.escapeResponseArg` / `substituteResponseFiles` + **Theorems 71a–71b** ([`JsAndCompiler.lean`](../LeanEmscripten/Proofs/JsAndCompiler.lean)) |
| **4** | `tools/emsymbolizer.py:128–160` | **Medium** | Dead `except ValueError` (dict lookup raises `KeyError`), `'='` at index 64 decodes as `0`, crashes with `IndexError` on empty `mappings: ""`, ignores truncated VLQ | `Encoding.decodeVlq` returns `.error` cleanly + **Theorem 41** ([`Encodings.lean`](../LeanEmscripten/Proofs/Encodings.lean)) |
| **5** | `tools/webassembly.py:238–268, 303–314` | **Medium** | Crashes on WasmGC (`assert type_form == 0x60`), concrete typed refs (`0x63`/`0x64`), extended-const (`sub`/`mul`, floats, `v128`, `ref.func`); conflates absent max with `max = 0` | Full Wasm 2.0/GC/multi-memory parser + `Limits.max : Option UInt64` + **Theorems 47–50a** ([`WasmBinary.lean`](../LeanEmscripten/Proofs/WasmBinary.lean)) |
| **6** | `third_party/leb128/__init__.py:28–47, 64–85` | **Medium** | `leb128.i.decode(b"")` raises `UnboundLocalError`; `leb128.u.decode(b"\x80")` silently returns `0`; `decode_reader` on EOF raises `TypeError: ord() expected a character` | Total `decodeUleb`/`decodeSleb` with explicit `.error` + **Theorems 37–38** ([`Encodings.lean`](../LeanEmscripten/Proofs/Encodings.lean)) |
| **7** | `tools/acorn-optimizer.mjs:1434–1451` | **Medium** | `RESERVED` duplicates `'void'` (lines 1447 & 1449) and omits hard JS keywords `'null'`, `'true'`, `'false'`, `'class'`, `'const'`, `'return'`, `'eval'`, `'arguments'`, etc. | `Js.jsReservedNamesList` + **Theorem 69** ([`JsAndCompiler.lean`](../LeanEmscripten/Proofs/JsAndCompiler.lean)) |

---

## Detailed Upstream Emscripten 7.0.3 Findings

### 1. `tools/wasm-sourcemap.py:145–147` — Python 2→3 `str(bytes)` Bug Makes `--strip` Dead Code

**Upstream Code (`tools/wasm-sourcemap.py:142–148`):**
```python
    if section_id == 0:
      name_len, name_pos = read_var_uint(wasm, section_body)
      name_end = name_pos + name_len
      name = str(wasm[name_pos:name_end])
      if name in {'linking', 'sourceMappingURL'} or name.startswith(('reloc..debug_', '.debug_')):
        continue  # skip debug related sections
    stripped += wasm[section_start:pos]
```

**Root Cause:**
In Python 3, `str(b'.debug_info')` returns the literal 14-character repr string `"b'.debug_info'"`, NOT `".debug_info"` (missing `.decode('utf-8', errors='replace')`). Because `"b'.debug_info'"` starts with `"b'"` rather than `".debug_"` and never equals `'linking'` or `'sourceMappingURL'`, the `if` condition is **unconditionally `False`** for every custom section in Python 3. `wasm-sourcemap.py --strip` silently returns the entire binary unstripped.

**Live Reproduction:**
```python
# Wasm header (8 B) + custom section ".debug_info" (16 B) = 24 B
wasm = b'\x00asm\x01\x00\x00\x00\x00\x0e\x0b.debug_info\x01\x02'
len(strip_debug_sections(wasm))  # Expected: 8, Actual in Emscripten 7.0.3: 24
```

**How `lean-emscripten` Eliminates It:**
- [`Wasm.stripOptSections`](../LeanEmscripten/Wasm/Optimize.lean) and [`Tools.WasmSourceMap`](../LeanEmscripten/Tools/WasmSourceMap.lean) decode section names properly via `readString` (UTF-8) and compare typed `String` values directly.
- **Theorems 54a–54d** ([`LeanEmscripten/Proofs/WasmPasses.lean`](../LeanEmscripten/Proofs/WasmPasses.lean)) machine-check that `stripOptSections` preserves all semantic sections, strips **every** matching debug/producers/target_features custom section completely, and is idempotent.

---

### 2. `tools/wasm-sourcemap.py:163–166` — Character Count Instead of UTF-8 Byte Length Produces Malformed Wasm

**Upstream Code (`tools/wasm-sourcemap.py:162–166`):**
```python
def append_source_mapping(wasm, url):
  logger.debug('Append sourceMappingURL section')
  section_name = "sourceMappingURL"
  section_content = encode_uint_var(len(section_name)) + section_name.encode() + encode_uint_var(len(url)) + url.encode()
  return wasm + encode_uint_var(0) + encode_uint_var(len(section_content)) + section_content
```

**Root Cause:**
WebAssembly custom section string fields (`name` in the Wasm binary spec §5.2.4) are prefixed by their **UTF-8 byte length**, not Unicode codepoint count. `encode_uint_var(len(url))` encodes Python's `len(str)` (codepoint count) while writing `url.encode()` (UTF-8 bytes). For any URL containing a non-ASCII character (e.g. `"café.wasm.map"`), `len(url) == 13` while `len(url.encode()) == 14`, so the Wasm section has 1 trailing garbage byte and fails strict Wasm custom-section parsing.

**Live Reproduction:**
```python
# "café.wasm.map": 13 chars, 14 UTF-8 bytes
# Upstream emits url_len = 0x0d (13) followed by 14 bytes -> malformed Wasm custom section
```

**How `lean-emscripten` Eliminates It:**
- [`Wasm.pushString`](../LeanEmscripten/Wasm/Encoder.lean) encodes `pushUleb s.utf8ByteSize` followed by `s.toUTF8`.
- **Theorem 50b (`readString_pushString`)** in [`LeanEmscripten/Proofs/WasmBinary.lean`](../LeanEmscripten/Proofs/WasmBinary.lean) proves universally for **every** `s : String` (including arbitrary multi-byte UTF-8) that `readString` after `pushString` recovers `s` and lands at the exact next byte offset.
- Verified with a live non-ASCII `"café.wasm.map"` round-trip test in [`Tests/Main.lean`](../Tests/Main.lean) (Section 9).

---

### 3. `tools/response_file.py:17–38, 71–75, 105–119` — Five Response-File Corruption & Crash Bugs

**Upstream Code (`tools/response_file.py:17–38, 71–75, 111–119`):**
```python
def create_response_file_contents(args):
  escape_chars = ['\\', '\"']
  if not WINDOWS:
    escape_chars += ['\'']
  def escape(arg):
    for char in escape_chars:
      arg = arg.replace(char, '\\' + char)
    return arg
  args = [escape(a) for a in args]
  contents = ''
  for arg in args:
    if ' ' in arg:
      arg = f'"{arg}"'
    contents += arg + '\n'
  return contents
```

**Root Causes & Live-Reproduced Failures (Python 3.12 `shlex.split(create_response_file_contents(xs))`):**
1. **Single-quote corruption inside double quotes (lines 21–35):** Escaping `'` → `\'` and then wrapping in `"..."` violates POSIX double-quote escaping rules (inside `"..."`, `\'` is NOT an escape sequence, so `shlex.split` retains the literal backslash!):
   - Input: `["foo 'bar'"]` → Output: `["foo \\'bar\\'"]` (corrupted!).
2. **Silent empty-argument drop (line 34):** `""` has no `' '`, so it writes a blank line `\n`, which `shlex.split` discards:
   - Input: `[""]` → Output: `[]` (dropped!).
3. **Tab splitting (line 34):** Only checks `' ' in arg`, ignoring `'\t'`:
   - Input: `["a\tb"]` → Output: `["a", "b"]` (split into 2 args!).
4. **Newline splitting (line 34):** Ignores `'\n'` and `'\r'`:
   - Input: `["hello\nworld"]` → Output: `["hello", "world"]` (split into 2 args!).
5. **Dropped `-Wl,` prefix & unbounded recursion (lines 73–75, 111):** `expand_response_file("-Wl,@foo.rsp")` strips `"-Wl,@"` to open `foo.rsp` and returns the expanded tokens **without re-attaching `"-Wl,"`** to each token; and `substitute_response_files` has no depth limit, throwing `RecursionError` on cyclic `@a.rsp ↔ @b.rsp`.

**How `lean-emscripten` Eliminates All 5:**
- [`ResponseFile.escapeResponseArg`](../LeanEmscripten/ResponseFile.lean) quotes empty strings as `"\"\""`, quotes any argument containing `' '`, `'\t'`, `'\n'`, `'\r'`, `'"'`, `'\''`, or `'\\'`, and escapes **only** `\` and `"` via single-pass [`escapeResponseChars`](../LeanEmscripten/ResponseFile.lean) (preserving `'` verbatim inside `"..."`).
- [`ResponseFile.substituteResponseFiles`](../LeanEmscripten/ResponseFile.lean) re-attaches `"-Wl,"` to every token expanded from `"-Wl,@file"` and enforces a recursion depth cap (`depth > 64`).
- **Theorems 71a & 71b** ([`LeanEmscripten/Proofs/JsAndCompiler.lean`](../LeanEmscripten/Proofs/JsAndCompiler.lean)) prove exact round-trip of `escapeResponseChars` across all character sequences, explicit `escapeResponseArg "" = "\"\""`, and quoting invariants across all 7 special characters.

---

### 4. `tools/emsymbolizer.py:128–160` — Three VLQ & SourceMap Parsing Bugs

**Upstream Code (`tools/emsymbolizer.py:128–160`):**
```python
    chars = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/='
    vlq_map = {c: i for i, c in enumerate(chars)}

    def decodeVLQ(string):
      ...
      for c in string:
        try:
          integer = vlq_map[c]
        except ValueError as e:
          raise Error(f'Invalid character ({c}) in VLQ') from e
        value += (integer & 31) << shift
        if integer & 32:
          shift += 5
        else: ...
    ...
    for segment in source_map_json['mappings'].split(','):
      data = decodeVLQ(segment)
      offset += data[0]
```

**Root Causes:**
1. **Dead exception handler (line 138):** `vlq_map[c]` is a Python `dict` lookup, which raises **`KeyError`**, never `ValueError`. Invalid characters crash with an unhandled `KeyError` instead of `Error`.
2. **Invalid `'='` padding accepted as digit `64` (line 128):** Including `'='` at index 64 (`0b1000000`) gives `64 & 31 == 0` and `64 & 32 == 0`, silently decoding illegal `'='` padding as integer `0`.
3. **Crash on empty mappings & silent truncation (lines 148, 155–159):** When `mappings == ""`, `"".split(',')` yields `[""]`, `decodeVLQ("")` returns `[]`, and `data[0]` crashes with `IndexError`. Additionally, a truncated VLQ whose final sextet has the continuation bit `0x20` set is silently discarded instead of reported as malformed.

**How `lean-emscripten` Eliminates All 3:**
- [`Encoding.Vlq`](../LeanEmscripten/Encoding/Vlq.lean) uses the strict 64-character RFC 4648 alphabet (no `'='`), rejects invalid characters and truncated continuation sequences with explicit `.error`, and skips empty segments cleanly in [`Tools.EmSymbolizer`](../LeanEmscripten/Tools/EmSymbolizer.lean).
- **Theorem 41 (`decodeVlq_prod_roundtrip`)** in [`LeanEmscripten/Proofs/Encodings.lean`](../LeanEmscripten/Proofs/Encodings.lean) proves the production VLQ codec is an exact round-trip for every integer and every valid sextet.

---

### 5. `tools/webassembly.py:238–268, 303–314` — WasmGC, Extended-Const & `Limits` Gaps

**Upstream Code (`tools/webassembly.py:238–268, 303–314`):**
```python
  def read_limits(self):
    flags = self.read_byte()
    initial = self.read_uleb()
    maximum = 0
    if flags & LIMITS_HAS_MAX:
      maximum = self.read_uleb()
    return Limits(flags, initial, maximum)

  def read_type(self):
    return Type(self.read_uleb())
...
    for _ in range(num_types):
      type_form = self.read_byte()
      assert type_form == 0x60
```

**Root Causes:**
1. **WasmGC crash (line 304):** `assert type_form == 0x60` crashes on any WasmGC module containing `rec` (`0x4e`), `sub` (`0x50`), `sub final` (`0x4f`), `struct` (`0x5f`), or `array` (`0x5e`) definitions.
2. **Concrete typed reference crash (line 247):** `read_type` only reads a single ULEB128 and crashes on WasmGC concrete typed refs (`0x63 <sleb>` / `0x64 <sleb>`).
3. **Extended-const & float/SIMD/ref init-expression crash (lines 254–264):** `read_init` raises `Exception('unexpected opcode ...')` on `i32.sub`, `i32.mul`, `i64.sub`, `i64.mul`, `f32.const`, `f64.const`, `v128.const`, and `ref.func`.
4. **Ambiguous `Limits.maximum` (lines 241–244):** Represents "no maximum" as `maximum = 0`, conflating unbounded limits with an explicit `maximum = 0` unless callers remember to re-check `flags & LIMITS_HAS_MAX`.

**How `lean-emscripten` Eliminates All 4:**
- [`Wasm.Parser`](../LeanEmscripten/Wasm/Parser.lean) and [`Wasm.Encoder`](../LeanEmscripten/Wasm/Encoder.lean) support full WasmGC (`rec`/`sub`/`struct`/`array`/concrete typed refs), all extended-const/float/SIMD/ref initializers, multi-memory, memory64, table64, and type-safe `Limits.max : Option UInt64`.
- **Theorems 47–50a** ([`LeanEmscripten/Proofs/WasmBinary.lean`](../LeanEmscripten/Proofs/WasmBinary.lean)) prove exact binary parser↔encoder round-trip directly over production `readValType`/`pushValType` (including WasmGC refs), `readLimits`/`pushLimits`, `readBlockType`/`pushBlockType`, single- & multi-memory `readMemArg`/`pushMemArg`, and **44 instruction constructors** (MVP, EH, tail calls, refs, all 6 WasmGC `0xfb`, all 11 bulk/table `0xfc`, all 5 SIMD128 `0xfd`, and atomic `0xfe`).

---

### 6. `third_party/leb128/__init__.py:28–47, 64–85` — Empty/Truncated LEB128 Crashes & Silent Corruption

**Upstream Code (`third_party/leb128/__init__.py:28–47, 64–85`):**
```python
    @staticmethod
    def decode(b: bytearray) -> int:
        r = 0
        for i, e in enumerate(b):
            r = r + ((e & 0x7f) << (i * 7))
        if e & 0x40 != 0:   # <-- UnboundLocalError if b == b""
            r |= - (1 << (i * 7) + 7)
        return r
```

**Root Causes:**
1. `leb128.i.decode(b"")` crashes with `UnboundLocalError: cannot access local variable 'e'`.
2. `leb128.u.decode(b"\x80")` ignores continuation bits completely and silently returns `0` for truncated encodings.
3. `decode_reader` on truncated/EOF streams calls `ord(b"")` and crashes with `TypeError: ord() expected a character, but string of length 0 found`.

**How `lean-emscripten` Eliminates All 3:**
- [`Encoding.Leb128`](../LeanEmscripten/Encoding/Leb128.lean) returns `Except String (Nat × Nat)` / `Except String (Int × Nat)` with explicit bounds checks, rejecting empty/truncated/overlong inputs cleanly without exceptions.
- **Theorems 37 & 38** ([`LeanEmscripten/Proofs/Encodings.lean`](../LeanEmscripten/Proofs/Encodings.lean)) prove exact `ByteArray` round-trips for production `decodeUleb`/`encodeUleb` and `decodeSleb`/`encodeSleb` embedded between arbitrary prefix/suffix byte arrays.

---

### 7. `tools/acorn-optimizer.mjs:1434–1451` — Duplicate `'void'` & Missing Hard JS Keywords in `RESERVED`

**Upstream Code (`tools/acorn-optimizer.mjs:1434–1451`):**
```javascript
const RESERVED = new Set([
  'do',
  'if',
  'in',
  'for',
  'new',
  'try',
  'var',
  'env',
  'let',
  'case',
  'else',
  'enum',
  'void',   // <-- line 1447
  'this',
  'void',   // <-- line 1449 (duplicate!)
  'with',
]);
```

**Root Cause:**
1. `'void'` is duplicated verbatim on lines 1447 and 1449.
2. More importantly, `RESERVED` is missing 4-character ECMAScript hard reserved literals **`'null'`** and **`'true'`** (the exact same 4-character length as `'case'`, `'else'`, `'enum'`, `'void'`, `'this'`, `'with'`, reachable in large functions once 3-char names are exhausted or via identifier allocation) as well as all 5+ character ES6 hard keywords (`'false'`, `'await'`, `'break'`, `'catch'`, `'class'`, `'const'`, `'super'`, `'throw'`, `'while'`, `'yield'`, `'return'`, `'delete'`, `'typeof'`, `'export'`, `'import'`, `'switch'`, `'eval'`, `'arguments'`). If `ensureMinifiedNames` reaches any of these identifiers, it emits syntactically invalid JS (e.g. `var true = ...` or `var null = ...`).

**How `lean-emscripten` Eliminates It:**
- [`Js.jsReservedNamesList`](../LeanEmscripten/Js/Optimizer.lean) includes all 47 ECMAScript reserved words and strict-mode forbidden identifiers with zero duplicates.
- **Theorem 69 (`js_reservedNames_complete_and_nodup`)** in [`LeanEmscripten/Proofs/JsAndCompiler.lean`](../LeanEmscripten/Proofs/JsAndCompiler.lean) proves at compile time that `Js.jsReservedNamesList.Nodup` holds (zero duplicates) and that `Js.jsReservedNames.contains w = true` for all 40 core ES6 hard keywords (including `'null'`, `'true'`, `'false'`, `'class'`, `'const'`, `'return'`, `'eval'`, `'arguments'`).
- **Theorems 67 & 68** further prove that production [`Js.shortIdent`](../LeanEmscripten/Js/Optimizer.lean) is globally injective (`Js.shortIdent a = Js.shortIdent b → a = b`) and always emits valid ECMAScript identifier characters.

---

## Real Defects Caught & Fixed in `lean-emscripten` by Formalization

Writing direct kernel proofs over production code didn't just find upstream bugs — it immediately caught **2 real defects in our own codebase**:

1. **Missing SHA-512 Checksums on 2 Official Ports (`LeanEmscripten/Ports.lean`)**
   - Attempting to prove **Theorem 62b (`ports_all_valid_https_and_sha512`)** over all 29 entries of [`Ports.allOfficialPorts`](../LeanEmscripten/Ports.lean) immediately failed in the Lean kernel on `icu` and `libmodplug`, both of which had empty `sha512 := ""` strings!
   - **Fix:** Added the exact upstream Emscripten 7.0.3 128-hex-char SHA-512 checksums for both `icu` (`12c3db59...`) and `libmodplug` (`f770031a...`). Theorem 62b now makes it impossible to ever add or edit a port in `Ports.lean` with a missing, truncated, non-hex, or non-HTTPS URL/checksum without failing `lake build`.

2. **Permissive Mid-Stream `=` Padding in `base64Decode` (`LeanEmscripten/Encoding/Base64.lean`)**
   - Formalizing RFC 4648 §3.2 decoding invariants revealed that [`base64Decode`](../LeanEmscripten/Encoding/Base64.lean) accepted `=` padding characters inside non-final 4-character quanta (e.g. `"AA==AAAA"`).
   - **Fix:** Hardened `base64Decode` to reject any `=` outside the final 4-char quantum (and enforce RFC 4648 padding rules), backed by unit tests in [`Tests/Main.lean`](../Tests/Main.lean) Section 9.
