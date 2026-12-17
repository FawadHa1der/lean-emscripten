import LeanEmscripten.Utils
import LeanEmscripten.Config
import LeanEmscripten.Settings
import LeanEmscripten.Cmdline
import LeanEmscripten.Cache
import LeanEmscripten.Html
import LeanEmscripten.Compile
import LeanEmscripten.Building
import LeanEmscripten.Emscript
import LeanEmscripten.SystemLibs
import LeanEmscripten.Js.Modules
import LeanEmscripten.Js.Optimizer
import LeanEmscripten.Wasm.SizePasses
import LeanEmscripten.Wasm.Optimize
import LeanEmscripten.Wasm.Wasm2Js
import LeanEmscripten.Proofs.Encodings

namespace LeanEmscripten.Proofs

open LeanEmscripten

/-!
# Direct Production Regression-Prevention Proofs for Issues #1–#7 & Bonus Fixes

Every theorem in this module proves a **universal safety or correctness invariant directly over
the production Lean functions** executed by `lean-emscripten` (zero shadow models, zero `sorry`,
zero custom axioms, zero `Lean.ofReduceBool`):

- **Issue #1 (`Js/Modules.lean`)**: `defaultJsLibraryNames`, `resolveUserJsLibrary`, and
  `calculateLibraries` NEVER pull in `libnodepath.js` unless `NODERAWFS=1` (or the user explicitly
  listed it), `-lnodefs.js` resolves strictly to `libnodefs.js ≠ libnodepath.js`, and `NODERAWFS=1`
  always includes `libnodepath.js`.
- **Issue #2 (`Html.lean`)**: `expandTraditionalHtmlPlaceholders` fails closed whenever
  `{{{ SCRIPT }}}` is absent or `{{{ SHELL_CSS }}}` is referenced without `shell.css`.
- **Issue #3 (`Utils.lean`, `Emscript.lean`)**: `parseRadixNat?` succeeds ONLY when every digit is
  strictly valid in `radix` (any invalid digit forces `none`, never `some 0`), and
  `maybeDisableFilesystem` preserves `SYSCALLS_REQUIRE_FILESYSTEM` whenever `__syscall_umask` is
  imported or `FS` is in `EXPORTED_RUNTIME_METHODS`.
- **Issue #4 (`Js/Optimizer.lean`, `Building.lean`, `SystemLibs.lean`)**: All six fail-closed JS AST
  optimizer passes (`*Checked`) universally reject unparseable JS; `wasmLdUndefSymbolFlags` NEVER
  emits `--allow-undefined` and emits `--import-undefined` iff `!ERROR_ON_UNDEFINED_SYMBOLS &&
  !hasImportDynamic`; `demangleExportSyms` gates `__cxa_demangle` strictly on `DEMANGLE_SUPPORT`;
  all 39 `usableSystemLibrarySpecs` names are pairwise distinct, `libc_optz`/`libsockets`/
  `libsockets_proxy`/`libjsmath`/`libopenmp` are non-empty in `getUsableSystemLibraries s` for all
  `s`, and every `libsockets` source file is excluded from `libc`.
- **Issue #5 (`Compile.lean`)**: `getLlvmBackendFlags` and `getCflags` unconditionally emit
  `-mllvm -disable-lsr`, emit `-fignore-exceptions` when exceptions are disabled, never emit
  `-mthread-model`, and never emit `-fvisibility=default` for non-PIC builds.
- **Issue #6 (`Wasm/SizePasses.lean`, `Wasm/Optimize.lean`)**:
  - `localSortLess` is provably frequency-independent for `<= 128`-local functions.
  - `assembleThreeTierOrder` is a strict bijection (`Nodup`, exact membership `< nDef`) whose Tier 2
    and Tier 3 slices are strictly ascending (exact `wasm-ld` link order).
  - `checkInlineCalleeBody` rejects ALL EH instructions, tail calls, self-recursion, and (when
    `canUseCfg = false`) all CFG instructions.
  - `wrapInlinedBodyOps` eliminates ALL raw `return` (`.simple 0x0f`) instructions, shifts every
    callee local index to `>= base` (disjoint from caller locals), and wraps CFG bodies in
    `.block wrapperBt ... .simple 0x0b`.
- **Issue #7 (`Config.lean`)**: `checkAssetsVersionDecision` succeeds with no warning on exact
  match, fails closed on missing or mismatched `emscripten-version.txt` by default, and emits an
  explicit warning under `allowMismatch = true`.
- **Bonus (`Wasm/Wasm2Js.lean`)**: `emitLocalTeeStep` always pushes an immutable fresh temporary
  `t{c}` (never mutable `l{li}`), preventing lazy stack aliasing.
-/

-- ============================================================================
-- General Helper Lemmas (Array Flatten/Membership, String Prefix, FilePath)
-- ============================================================================

private theorem mem_flatten_iff {α : Type} (xss : Array (Array α)) (x : α) :
    x ∈ xss.flatten.toList ↔ ∃ xs ∈ xss.toList, x ∈ xs.toList := by
  simp only [Array.toList_flatten, List.mem_flatten, List.mem_map]
  exact ⟨fun ⟨_, ⟨xs, hxs, rfl⟩, hx⟩ => ⟨xs, hxs, hx⟩, fun ⟨xs, hxs, hx⟩ => ⟨xs.toList, ⟨xs, hxs, rfl⟩, hx⟩⟩

private theorem mem_toList_of_push_not_mem {α : Type} (xs : Array α) (a x : α)
    (hxs : x ∉ xs.toList) (hne : x ≠ a) : x ∉ (xs.push a).toList := by
  simp only [Array.toList_push, List.mem_append, List.mem_singleton, not_or]
  exact ⟨hxs, hne⟩

private theorem mem_toList_of_append_not_mem {α : Type} (xs ys : Array α) (x : α)
    (hxs : x ∉ xs.toList) (hys : x ∉ ys.toList) : x ∉ (xs ++ ys).toList := by
  simp only [Array.toList_append, List.mem_append, not_or]
  exact ⟨hxs, hys⟩

private theorem mem_toList_append_left {α : Type} (xs ys : Array α) (x : α)
    (h : x ∈ xs.toList) : x ∈ (xs ++ ys).toList := by
  simp only [Array.toList_append, List.mem_append]
  exact Or.inl h

private theorem str_ne_of_toList_getElem? (a b : String) (i : Nat)
    (h : a.toList[i]? ≠ b.toList[i]?) : a ≠ b :=
  fun heq => h (congrArg (fun s => s.toList[i]?) heq)

private theorem str_ne_append_of_prefix_char (x pref rest : String) (i : Nat)
    (hi : i < pref.toList.length)
    (hne : x.toList[i]? ≠ pref.toList[i]?) : x ≠ pref ++ rest := by
  apply str_ne_of_toList_getElem? x (pref ++ rest) i
  rw [String.toList_append, List.getElem?_append_left hi]
  exact hne

private theorem filePath_isAbsolute_false (s : String)
    (h1 : s.front ≠ '/' ∧ s.front ≠ '\\')
    (h2 : s.toList[1]? ≠ some ':') :
    (System.FilePath.mk s).isAbsolute = false := by
  unfold System.FilePath.isAbsolute System.FilePath.pathSeparators
  simp only [Id.run]
  have hat : Std.Iter.atIdxSlow? 1 s.chars = s.toList[1]? := by
    rw [← Std.Iter.getElem?_toList_eq_atIdxSlow?, String.toList_chars]
  rw [hat]
  have h1' : s.front?.getD 'A' ≠ '/' ∧ s.front?.getD 'A' ≠ '\\' := by
    simpa [String.front] using h1
  cases System.Platform.isWindows
  · simp [h1'.1]
  · simp [h1'.1, h1'.2, h2]

private theorem isAbsolute_false_of_lib_prefix (s rest : String) (heq : s = "lib" ++ rest) :
    (System.FilePath.mk s).isAbsolute = false := by
  subst heq
  apply filePath_isAbsolute_false
  · constructor
    · rw [String.front_eq, String.front?_eq, String.toList_append]; simp
    · rw [String.front_eq, String.front?_eq, String.toList_append]; simp
  · rw [String.toList_append]; simp

private theorem filePath_join_inj_rel (dir : System.FilePath) (a b : String)
    (ha : (System.FilePath.mk a).isAbsolute = false)
    (hb : (System.FilePath.mk b).isAbsolute = false)
    (heq : dir / a = dir / b) : a = b := by
  simp only [HDiv.hDiv, Div.div, System.FilePath.join, ha, hb, Bool.false_eq_true, ↓reduceIte] at heq
  have hst := congrArg System.FilePath.toString heq
  dsimp only at hst
  have hlist := congrArg String.toList hst
  simp only [String.toList_append] at hlist
  have htail := List.append_cancel_left hlist
  exact String.toList_injective htail

private theorem dedupPreserveOrder_subset {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (xs : Array α) (x : α) (hnot : x ∉ xs.toList) :
    x ∉ (dedupPreserveOrder xs).toList := by
  unfold dedupPreserveOrder
  suffices ∀ (l : List α) (seen : Std.HashSet α) (out : Array α),
      x ∉ l → x ∉ out.toList →
      x ∉ (Id.run (do
        let mut s := seen
        let mut o := out
        for e in l do
          if !s.contains e then
            s := s.insert e
            o := o.push e
        return o)).toList by
    have h := this xs.toList {} #[] hnot (by simp)
    simpa [Id.run, Array.forIn_toList] using h
  intro l
  induction l with
  | nil =>
    intro seen out _ hout
    simpa [Id.run, pure, Bind.bind] using hout
  | cons hd tl ih =>
    intro seen out hnotl hout
    have hne : x ≠ hd := fun heq => hnotl (heq ▸ List.mem_cons_self)
    have htl : x ∉ tl := fun hm => hnotl (List.mem_cons_of_mem hd hm)
    by_cases hc : hd ∈ seen
    · have hstep : Id.run (do
          let mut s := seen
          let mut o := out
          for e in (hd :: tl) do
            if !s.contains e then
              s := s.insert e
              o := o.push e
          return o) = Id.run (do
          let mut s := seen
          let mut o := out
          for e in tl do
            if !s.contains e then
              s := s.insert e
              o := o.push e
          return o) := by simp [Id.run, hc]
      rw [hstep]
      exact ih seen out htl hout
    · have hstep : Id.run (do
          let mut s := seen
          let mut o := out
          for e in (hd :: tl) do
            if !s.contains e then
              s := s.insert e
              o := o.push e
          return o) = Id.run (do
          let mut s := seen.insert hd
          let mut o := out.push hd
          for e in tl do
            if !s.contains e then
              s := s.insert e
              o := o.push e
          return o) := by simp [Id.run, hc]
      rw [hstep]
      exact ih (seen.insert hd) (out.push hd) htl (mem_toList_of_push_not_mem out hd x hout hne)

-- ============================================================================
-- Issue #1: `-lnodefs.js` Never Pulls In `libnodepath.js` Unless `NODERAWFS=1`
-- ============================================================================

private def isSafeDefaultLib (f : String) : Prop :=
  f ≠ "libnodepath.js" ∧ (System.FilePath.mk f).isAbsolute = false

private theorem isSafeDefaultLib_of (s rest : String) (heq : s = "lib" ++ rest)
    (hne : s ≠ "libnodepath.js") : isSafeDefaultLib s :=
  ⟨hne, isAbsolute_false_of_lib_prefix s rest heq⟩

private theorem isSafeDefaultLib_of_startsWith (s : String)
    (hpre : ['l', 'i', 'b'] <+: s.toList) (hne : s ≠ "libnodepath.js") :
    isSafeDefaultLib s := by
  rcases hpre with ⟨tl, htl⟩
  have heq : s = "lib" ++ String.ofList tl := by
    apply String.toList_injective
    simpa [String.toList_append] using htl.symm
  exact isSafeDefaultLib_of s (String.ofList tl) heq hne

private theorem defaultJsLibraryNames_all_safe (s : SettingsManager)
    (hNoRaw : s.getBool "NODERAWFS" = false) :
    ∀ f ∈ (Js.defaultJsLibraryNames s).toList, isSafeDefaultLib f := by
  unfold Js.defaultJsLibraryNames
  by_cases hBoot : s.getBool "BOOTSTRAPPING_STRUCT_INFO" = true
  · simp only [hBoot, ↓reduceIte]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
  · simp only [hBoot, hNoRaw, Bool.false_eq_true, ↓reduceIte]
    intro f hf
    rw [mem_flatten_iff] at hf
    rcases hf with ⟨seg, hseg, hf⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
    rcases hseg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- base 15 libs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
    · -- LINK_AS_CXX
      split at hf
      · split at hf <;> (simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp))
      · simp at hf
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · -- FILESYSTEM (with NODERAWFS = false already simplified out!)
      split at hf
      · simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hf
        rcases hf with rfl | hf2
        · exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
        · split at hf2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf2
            rcases hf2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
          · simp only [Array.toList_append, List.mem_append] at hf2
            rcases hf2 with (hfCore | hfSock) | hfEmpty
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfCore
              rcases hfCore with rfl | rfl | rfl | rfl | rfl | rfl <;>
                exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
            · split at hfSock
              · simp at hfSock; subst hfSock; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
              · simp at hfSock
            · simp at hfEmpty
      · simp at hf
    · -- AUTO_JS_LIBRARIES
      split at hf
      · simp only [Array.toList_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hfSdl
        · exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
        · exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
        · exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
        · exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
        · exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
        · exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
        · exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
        · exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
        · exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
        · exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
        · split at hfSdl
          · simp at hfSdl; subst hfSdl; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
          · simp at hfSdl
      · simp only [Array.toList_append, List.mem_append] at hf
        rcases hf with (hfA | hfS1) | hfS2
        · split at hfA
          · simp at hfA; subst hfA; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
          · simp at hfA
        · split at hfS1
          · simp at hfS1; subst hfS1; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
          · simp at hfS1
        · split at hfS2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfS2
            rcases hfS2 with rfl | rfl | rfl <;> exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
          · simp at hfS2
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf <;> (simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp))
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf; · simp at hf; subst hf; exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf
    · split at hf
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl <;> exact isSafeDefaultLib_of_startsWith _ (by simp) (by simp)
      · simp at hf

/-- **Theorem 108 (Issue #1 — `defaultJsLibraryNames` Excludes `libnodepath.js` Without `NODERAWFS`)**:
For **every** `SettingsManager` with `NODERAWFS = false`, regardless of all other settings
(`FILESYSTEM`, `WASMFS`, `PTHREADS`, `EMBIND`, `AUTO_JS_LIBRARIES`, `MAIN_MODULE`, etc.),
`libnodepath.js` is NEVER included in `Js.defaultJsLibraryNames s`. -/
theorem defaultJsLibraryNames_excludes_nodepath (s : SettingsManager)
    (hNoRaw : s.getBool "NODERAWFS" = false) :
    "libnodepath.js" ∉ (Js.defaultJsLibraryNames s).toList :=
  fun h => (defaultJsLibraryNames_all_safe s hNoRaw "libnodepath.js" h).1 rfl

/-- **Theorem 109 (Issue #1 — `defaultJsLibraryNames` Includes `libnodepath.js` Under `NODERAWFS=1`)**:
Whenever `BOOTSTRAPPING_STRUCT_INFO = false`, `FILESYSTEM = true`, `WASMFS = false`, and
`NODERAWFS = true`, production `Js.defaultJsLibraryNames s` ALWAYS includes `"libnodepath.js"`
(alongside `"libnodefs.js"` and `"libnoderawfs.js"`). -/
theorem defaultJsLibraryNames_includes_nodepath_when_noderawfs (s : SettingsManager)
    (hNoBoot : s.getBool "BOOTSTRAPPING_STRUCT_INFO" = false)
    (hFs : s.getBool "FILESYSTEM" = true)
    (hNoWasmFs : s.getBool "WASMFS" = false)
    (hRaw : s.getBool "NODERAWFS" = true) :
    "libnodepath.js" ∈ (Js.defaultJsLibraryNames s).toList := by
  unfold Js.defaultJsLibraryNames
  simp only [hNoBoot, hFs, hNoWasmFs, hRaw, Bool.false_eq_true, ↓reduceIte]
  rw [mem_flatten_iff]
  refine ⟨#["libfs_shared.js"] ++
      (#["libfs.js", "libmemfs.js", "libtty.js", "libpipefs.js", "libsockfs.js", "libepoll.js"] ++
        (if s.getBool "NODERAWSOCKETS" = true then #["libsockfs_node.js"] else #[]) ++
        #["libnodefs.js", "libnoderawfs.js", "libnodepath.js"]), ?_, ?_⟩
  · simp
  · simp

/-- **Theorem 110 (Issue #1 — `-lnodefs.js` Resolves Strictly to `libnodefs.js ≠ libnodepath.js`)**:
On every OS (Unix and Windows) and for every `sysLibDir`, all three spellings of `-lnodefs.js`
(`"nodefs.js"`, `"libnodefs.js"`, `"library_nodefs.js"`) resolve to `sysLibDir / "libnodefs.js"`,
which is provably distinct from `sysLibDir / "libnodepath.js"`. -/
theorem resolveUserJsLibrary_nodefs_ne_nodepath (sysLibDir : System.FilePath) :
    Js.resolveUserJsLibrary sysLibDir "nodefs.js" = sysLibDir / "libnodefs.js" ∧
    Js.resolveUserJsLibrary sysLibDir "libnodefs.js" = sysLibDir / "libnodefs.js" ∧
    Js.resolveUserJsLibrary sysLibDir "library_nodefs.js" = sysLibDir / "libnodefs.js" ∧
    sysLibDir / "libnodefs.js" ≠ sysLibDir / "libnodepath.js" := by
  have hAbs1 : (System.FilePath.mk "nodefs.js").isAbsolute = false :=
    filePath_isAbsolute_false "nodefs.js"
      ⟨by rw [String.front_eq, String.front?_eq]; simp, by rw [String.front_eq, String.front?_eq]; simp⟩
      (by simp)
  have hAbs2 : (System.FilePath.mk "libnodefs.js").isAbsolute = false :=
    isAbsolute_false_of_lib_prefix "libnodefs.js" "nodefs.js" (by simp)
  have hAbs3 : (System.FilePath.mk "library_nodefs.js").isAbsolute = false :=
    isAbsolute_false_of_lib_prefix "library_nodefs.js" "rary_nodefs.js" (by simp)
  have hAbsNp : (System.FilePath.mk "libnodepath.js").isAbsolute = false :=
    isAbsolute_false_of_lib_prefix "libnodepath.js" "nodepath.js" (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Js.resolveUserJsLibrary
    simp only [hAbs1, Bool.false_eq_true, ↓reduceIte]
    have h1 : ("nodefs.js".contains '/') = false := by rw [String.contains_char_eq]; simp
    have h2 : ("nodefs.js".startsWith "library_") = false := by rw [String.startsWith_string_eq_false_iff]; decide
    have h3 : ("nodefs.js".startsWith "lib") = false := by rw [String.startsWith_string_eq_false_iff]; decide
    have h4 : (Js.shortSysJsLibNames.contains "nodefs.js") = true := by simp [Js.shortSysJsLibNames]
    simp only [h1, h2, h3, h4, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  · unfold Js.resolveUserJsLibrary
    simp only [hAbs2, Bool.false_eq_true, ↓reduceIte]
    have h1 : ("libnodefs.js".contains '/') = false := by rw [String.contains_char_eq]; simp
    have h2 : ("libnodefs.js".startsWith "library_") = false := by rw [String.startsWith_string_eq_false_iff]; decide
    have h3 : ("libnodefs.js".startsWith "lib") = true := by rw [String.startsWith_string_iff]; decide
    simp only [h1, h2, h3, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · unfold Js.resolveUserJsLibrary
    simp only [hAbs3, Bool.false_eq_true, ↓reduceIte]
    have h1 : ("library_nodefs.js".contains '/') = false := by rw [String.contains_char_eq]; simp
    have h2 : ("library_nodefs.js".startsWith "library_") = true := by rw [String.startsWith_string_iff]; decide
    have hdrop : strDrop "library_nodefs.js" 8 = "nodefs.js" := by
      apply String.toList_injective
      unfold strDrop
      change ("library_nodefs.js".drop 8).copy.toList = _
      rw [String.toList_copy_drop]
      simp
    simp only [h1, h2, hdrop, Bool.not_false, ↓reduceIte]
    rfl
  · intro heq
    have hstr := filePath_join_inj_rel sysLibDir "libnodefs.js" "libnodepath.js" hAbs2 hAbsNp heq
    have hne : ("libnodefs.js" : String) ≠ "libnodepath.js" := by simp
    exact hne hstr

/-- **Theorem 111 (Issue #1 — `calculateLibraries` Browser Safety Under `-lnodefs.js`)**:
For **every** `SettingsManager` with `NODERAWFS = false` and **every** `srcDir` (on every OS),
if no user entry in `JS_LIBRARIES` explicitly resolves to `srcDir / "lib" / "libnodepath.js"`
(for example, `-lnodefs.js` / `-lworkerfs.js`), then `srcDir / "lib" / "libnodepath.js"` is NEVER
present in production `Js.calculateLibraries s srcDir`. -/
theorem calculateLibraries_excludes_nodepath (s : SettingsManager) (srcDir : System.FilePath)
    (hNoRaw : s.getBool "NODERAWFS" = false)
    (hUser : ∀ u ∈ (s.getList "JS_LIBRARIES").toList,
      Js.resolveUserJsLibrary (srcDir / "lib") u ≠ srcDir / "lib" / "libnodepath.js") :
    (srcDir / "lib" / "libnodepath.js") ∉ (Js.calculateLibraries s srcDir).toList := by
  unfold Js.calculateLibraries
  apply dedupPreserveOrder_subset
  apply mem_toList_of_append_not_mem
  · simp only [Array.toList_map, List.mem_map, not_exists, not_and]
    intro f hf heq
    have hfSafe := defaultJsLibraryNames_all_safe s hNoRaw f hf
    have hNpAbs : (System.FilePath.mk "libnodepath.js").isAbsolute = false :=
      isAbsolute_false_of_lib_prefix "libnodepath.js" "nodepath.js" (by simp)
    have hBase : f = "libnodepath.js" :=
      filePath_join_inj_rel (srcDir / "lib") f "libnodepath.js" hfSafe.2 hNpAbs heq
    exact hfSafe.1 hBase
  · simp only [Array.toList_map, List.mem_map, not_exists, not_and]
    intro u hu heq
    exact hUser u hu heq

-- ============================================================================
-- Issue #2: Traditional HTML Shell Preprocessing & Fail-Closed Substitution
-- ============================================================================

/-- **Theorem 112 (Issue #2 — HTML Shell Fails Closed Without `{{{ SCRIPT }}}`)**:
For **every** HTML input lacking `{{{ SCRIPT }}}`, production `expandTraditionalHtmlPlaceholders`
returns `.error`. -/
theorem html_missing_script_fails_closed (html scriptTag exportName : String)
    (cssOpt logoHtmlOpt : Option String)
    (hNoScript : strContainsSubstr html "{{{ SCRIPT }}}" = false) :
    (expandTraditionalHtmlPlaceholders html scriptTag exportName cssOpt logoHtmlOpt).isOk = false := by
  unfold expandTraditionalHtmlPlaceholders
  simp [hNoScript, Except.isOk, Except.toBool]

/-- **Theorem 113 (Issue #2 — HTML Shell Fails Closed When `{{{ SHELL_CSS }}}` Asset Is Missing)**:
Whenever `{{{ SCRIPT }}}` and `{{{ SHELL_CSS }}}` are present in the shell template `html`,
omitting `cssOpt` (`none`) causes `expandTraditionalHtmlPlaceholders` to fail closed. -/
theorem html_missing_css_fails_closed (html scriptTag exportName : String)
    (logoHtmlOpt : Option String)
    (hHasScript : strContainsSubstr html "{{{ SCRIPT }}}" = true)
    (hHasCss : strContainsSubstr html "{{{ SHELL_CSS }}}" = true) :
    (expandTraditionalHtmlPlaceholders html scriptTag exportName none logoHtmlOpt).isOk = false := by
  unfold expandTraditionalHtmlPlaceholders
  simp [hHasScript, hHasCss, Except.isOk, Except.toBool]

-- ============================================================================
-- Issue #3: Strict Radix Parsing & Filesystem Umask Preservation
-- ============================================================================

private theorem parseRadixFold_none_of_init_none (radix : Nat) (cs : List Char) :
    cs.foldl (init := (none : Option Nat)) (fun acc c =>
      acc.bind fun v => (parseRadixDigit? radix c).map fun d => v * radix + d) = none := by
  induction cs with
  | nil => rfl
  | cons _ rest ih => exact ih

private theorem parseRadixFold_some_implies_all_valid (radix : Nat) (cs : List Char)
    (init : Option Nat) (n : Nat)
    (h : cs.foldl (init := init) (fun acc c =>
      acc.bind fun v => (parseRadixDigit? radix c).map fun d => v * radix + d) = some n) :
    ∀ c ∈ cs, ∃ d, parseRadixDigit? radix c = some d ∧ d < radix := by
  induction cs generalizing init with
  | nil => intro _ hc; cases hc
  | cons hd tl ih =>
    simp only [List.foldl_cons] at h
    cases init with
    | none =>
      rw [Option.bind_none, parseRadixFold_none_of_init_none] at h
      cases h
    | some v =>
      rw [Option.bind_some] at h
      cases hdig : parseRadixDigit? radix hd with
      | none =>
        rw [hdig, Option.map_none, parseRadixFold_none_of_init_none] at h
        cases h
      | some d =>
        rw [hdig, Option.map_some] at h
        intro c hc
        rcases List.mem_cons.mp hc with heq | htl
        · subst heq
          exact ⟨d, hdig, parseRadixDigit_lt radix c d hdig⟩
        · exact ih (some (v * radix + d)) h c htl

/-- **Theorem 114 (Issue #3 — `parseRadixNat?` Rejects Every Invalid Digit Globally)**:
Directly on production `LeanEmscripten.parseRadixNat?`:
(a) If `parseRadixNat? radix cs = some n`, then `cs` is non-empty and EVERY character in `cs`
    decodes to a valid digit `< radix`;
(b) Conversely, if ANY character in `cs` is not a valid digit in `radix`, `parseRadixNat?`
    MUST return `none` (never silently `some 0`!). -/
theorem parseRadixNat_all_valid_iff (radix : Nat) (cs : List Char) :
    (∀ n, parseRadixNat? radix cs = some n →
      cs ≠ [] ∧ ∀ c ∈ cs, ∃ d, parseRadixDigit? radix c = some d ∧ d < radix) ∧
    (∀ c ∈ cs, parseRadixDigit? radix c = none → parseRadixNat? radix cs = none) := by
  have h1 : ∀ n, parseRadixNat? radix cs = some n →
      cs ≠ [] ∧ ∀ c ∈ cs, ∃ d, parseRadixDigit? radix c = some d ∧ d < radix := by
    intro n h
    unfold parseRadixNat? at h
    cases cs with
    | nil => simp at h
    | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨List.cons_ne_nil hd tl, parseRadixFold_some_implies_all_valid radix (hd :: tl) (some 0) n h⟩
  refine ⟨h1, ?_⟩
  intro c hc hnone
  cases hres : parseRadixNat? radix cs with
  | none => rfl
  | some n =>
    rcases (h1 n hres).2 c hc with ⟨d, hd, _⟩
    rw [hnone] at hd
    cases hd

/-- **Theorem 115 (Issue #3 — `maybeDisableFilesystem` Preserves `SYSCALLS_REQUIRE_FILESYSTEM` for `umask` & Exported `FS`)**:
Directly on production `LeanEmscripten.maybeDisableFilesystem`:
(a) If `"FS"` is in `EXPORTED_RUNTIME_METHODS`, `maybeDisableFilesystem s imports = s`;
(b) If `"__syscall_umask"` is imported by the Wasm module, `maybeDisableFilesystem s imports = s`.
In both cases, `SYSCALLS.currentUmask = 0o022` is guaranteed to remain enabled. -/
theorem maybeDisableFilesystem_preserves_umask_and_fs (s : SettingsManager) (imports : Array String) :
    ((s.getList "EXPORTED_RUNTIME_METHODS").contains "FS" = true →
      maybeDisableFilesystem s imports = s) ∧
    ("__syscall_umask" ∈ imports.toList →
      maybeDisableFilesystem s imports = s) := by
  constructor
  · intro hFs
    unfold maybeDisableFilesystem
    dsimp -zeta only [Id.run]
    by_cases h1 : (!s.getBool "FILESYSTEM" || s.getBool "FORCE_FILESYSTEM" ||
        s.getBool "MAIN_MODULE" || s.getBool "WASMFS") = true
    · simp only [h1, ↓reduceIte, pure]
    · simp only [h1, hFs, Bool.false_eq_true, ↓reduceIte, pure]
  · intro hUmask
    unfold maybeDisableFilesystem
    dsimp -zeta only [Id.run]
    by_cases h1 : (!s.getBool "FILESYSTEM" || s.getBool "FORCE_FILESYSTEM" ||
        s.getBool "MAIN_MODULE" || s.getBool "WASMFS") = true
    · simp only [h1, ↓reduceIte, pure]
    · by_cases h2 : (s.getList "EXPORTED_RUNTIME_METHODS").contains "FS" = true
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, pure]
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        have hInFs : (Array.contains #[
          "__syscall_openat", "__syscall_stat64", "__syscall_lstat64", "__syscall_fstat64",
          "__syscall_newfstatat", "__syscall_unlinkat", "__syscall_mkdirat", "__syscall_rmdir",
          "__syscall_renameat", "__syscall_chmod", "__syscall_fchmod", "__syscall_faccessat",
          "__syscall_chdir", "__syscall_getcwd", "__syscall_getdents64", "__syscall_readlinkat",
          "__syscall_symlink", "__syscall_symlinkat", "__syscall_truncate64", "__syscall_ftruncate64",
          "__syscall_ioctl", "__syscall_fcntl64", "__syscall_dup", "__syscall_dup3",
          "__syscall_umask",
          "fd_read", "fd_pread", "fd_pwrite", "fd_seek", "fd_close", "fd_sync"
        ] "__syscall_umask") = true := by
          rw [Array.contains_iff_mem, Array.mem_def]
          simp
        have hAny : (imports.any fun imp => #[
          "__syscall_openat", "__syscall_stat64", "__syscall_lstat64", "__syscall_fstat64",
          "__syscall_newfstatat", "__syscall_unlinkat", "__syscall_mkdirat", "__syscall_rmdir",
          "__syscall_renameat", "__syscall_chmod", "__syscall_fchmod", "__syscall_faccessat",
          "__syscall_chdir", "__syscall_getcwd", "__syscall_getdents64", "__syscall_readlinkat",
          "__syscall_symlink", "__syscall_symlinkat", "__syscall_truncate64", "__syscall_ftruncate64",
          "__syscall_ioctl", "__syscall_fcntl64", "__syscall_dup", "__syscall_dup3",
          "__syscall_umask",
          "fd_read", "fd_pread", "fd_pwrite", "fd_seek", "fd_close", "fd_sync"
        ].contains imp) = true := by
          rw [Array.any_eq_true]
          rcases List.mem_iff_getElem.mp hUmask with ⟨i, hi, heq⟩
          refine ⟨i, by simpa using hi, ?_⟩
          have hget : imports[i]'(by simpa using hi) = "__syscall_umask" := heq
          rw [hget]
          exact hInFs
        simp only [hAny, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure]

-- ============================================================================
-- Issue #4: Fail-Closed JS Optimizer Passes, `--import-undefined` Policy,
--           and System Library Manifest / `libc`–`libsockets` Disjointness
-- ============================================================================

/-- **Theorem 116 (Issue #4 — All Primary Checked JS AST Optimizer Passes Universally Fail Closed)**:
For **every** string `jsCode` on which `Js.parseJsProgram jsCode = .error err`, all five primary
checked AST passes (`runHeapTransformChecked`, `simplifyJsAstChecked`, `runJsDceChecked`,
`runClosureOptimizeChecked`, `emitDceGraphChecked`) MUST return `.error` (never silently return
`jsCode` unchanged!). -/
theorem js_checked_passes_fail_closed (jsCode err : String)
    (hErr : Js.parseJsProgram jsCode = .error err)
    (kind : Js.HeapTransformKind) (minify aggressive : Bool)
    (externs : Std.HashSet String)
    (wasmExports : Array String) (wasmImports : Array (String × String))
    (roots : Std.HashSet String) :
    (Js.runHeapTransformChecked jsCode kind).isOk = false ∧
    (Js.simplifyJsAstChecked jsCode minify).isOk = false ∧
    (Js.runJsDceChecked jsCode aggressive).isOk = false ∧
    (Js.runClosureOptimizeChecked jsCode aggressive externs).isOk = false ∧
    (Js.emitDceGraphChecked jsCode wasmExports wasmImports roots).isOk = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Js.runHeapTransformChecked; rw [hErr]; rfl
  · unfold Js.simplifyJsAstChecked; rw [hErr]; rfl
  · unfold Js.runJsDceChecked; rw [hErr]; rfl
  · unfold Js.runClosureOptimizeChecked; rw [hErr]; rfl
  · unfold Js.emitDceGraphChecked; simp [hErr, Except.isOk, Except.toBool, Bind.bind, Except.bind]

private theorem deadDefs_loop_nonempty (xs : List String) (s0 : Std.HashSet String)
    (h : s0.isEmpty = false ∨ ∃ n ∈ xs, n.startsWith "emcc$def$" = true) :
    (Id.run (do
      let mut s := s0
      for n in xs do
        if n.startsWith "emcc$def$" then s := s.insert (strDrop n 9)
      return s)).isEmpty = false := by
  induction xs generalizing s0 with
  | nil =>
    rcases h with h0 | ⟨_, hmem, _⟩
    · simpa [Id.run, pure, Bind.bind] using h0
    · cases hmem
  | cons hd tl ih =>
    by_cases hst : hd.startsWith "emcc$def$" = true
    · have hstep : Id.run (do
          let mut s := s0
          for n in (hd :: tl) do
            if n.startsWith "emcc$def$" then s := s.insert (strDrop n 9)
          return s) = Id.run (do
          let mut s := s0.insert (strDrop hd 9)
          for n in tl do
            if n.startsWith "emcc$def$" then s := s.insert (strDrop n 9)
          return s) := by
        simp only [Id.run, List.forIn_cons, hst, ↓reduceIte, pure, Bind.bind]
      rw [hstep]
      exact ih (s0.insert (strDrop hd 9)) (Or.inl Std.HashSet.isEmpty_insert)
    · have hstep : Id.run (do
          let mut s := s0
          for n in (hd :: tl) do
            if n.startsWith "emcc$def$" then s := s.insert (strDrop n 9)
          return s) = Id.run (do
          let mut s := s0
          for n in tl do
            if n.startsWith "emcc$def$" then s := s.insert (strDrop n 9)
          return s) := by
        simp only [Id.run, List.forIn_cons, hst, Bool.false_eq_true, ↓reduceIte, pure, Bind.bind]
      rw [hstep]
      have h' : s0.isEmpty = false ∨ ∃ n ∈ tl, n.startsWith "emcc$def$" = true := by
        rcases h with h0 | ⟨n, hmem, hn⟩
        · exact Or.inl h0
        · rcases List.mem_cons.mp hmem with heq | htl
          · subst heq; exact absurd hn hst
          · exact Or.inr ⟨n, htl, hn⟩
      exact ih s0 h'

/-- **Theorem 117 (Issue #4 — `applyDceGraphRemovalsChecked` Universally Fails Closed)**:
Whenever `Js.parseJsProgram jsCode = .error err` and `unusedNodes` contains at least one
`"emcc$def$..."` node to remove, production `Js.applyDceGraphRemovalsChecked` MUST fail closed
(return `.error`, never silently return `jsCode`). -/
theorem applyDceGraphRemovalsChecked_fails_closed (jsCode err : String)
    (unusedNodes : Array String)
    (hErr : Js.parseJsProgram jsCode = .error err)
    (hHasDef : ∃ n ∈ unusedNodes.toList, n.startsWith "emcc$def$" = true) :
    (Js.applyDceGraphRemovalsChecked jsCode unusedNodes).isOk = false := by
  unfold Js.applyDceGraphRemovalsChecked
  have hNonEmpty : (Id.run (do
      let mut s : Std.HashSet String := {}
      for n in unusedNodes do
        if n.startsWith "emcc$def$" then s := s.insert (strDrop n 9)
      return s)).isEmpty = false := by
    have h := deadDefs_loop_nonempty unusedNodes.toList {} (Or.inr hHasDef)
    simpa [Id.run, Array.forIn_toList] using h
  simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, hErr, Except.isOk, Except.toBool]

/-- **Theorem 118 (Issue #4 — `wasm-ld` Undefined Symbol & Demangle Policy)**:
Directly on production `wasmLdUndefSymbolFlags` and `demangleExportSyms`:
(a) `"--allow-undefined"` is NEVER emitted under any combination of flags;
(b) `"--import-undefined"` is emitted if and only if `errorOnUndef = false ∧ hasImportDynamic = false`;
(c) `"__cxa_demangle"` is exported if and only if `DEMANGLE_SUPPORT = true`. -/
theorem wasmLd_undef_and_demangle_policy :
    (∀ e d : Bool, (wasmLdUndefSymbolFlags e d).contains "--allow-undefined" = false) ∧
    (∀ e d : Bool, (wasmLdUndefSymbolFlags e d).contains "--import-undefined" = (!e && !d)) ∧
    (demangleExportSyms false = #[] ∧ demangleExportSyms true = #["__cxa_demangle"]) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro e d
    cases e <;> cases d <;> (
      rw [Bool.eq_false_iff]; intro h
      rw [Array.contains_iff_mem, Array.mem_def] at h
      simp [wasmLdUndefSymbolFlags] at h)
  · intro e d
    cases e <;> cases d <;> simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false]
    · rw [Array.contains_iff_mem, Array.mem_def]; simp [wasmLdUndefSymbolFlags]
    · rw [Bool.eq_false_iff]; intro h; rw [Array.contains_iff_mem, Array.mem_def] at h; simp [wasmLdUndefSymbolFlags] at h
    · rw [Bool.eq_false_iff]; intro h; rw [Array.contains_iff_mem, Array.mem_def] at h; simp [wasmLdUndefSymbolFlags] at h
    · rw [Bool.eq_false_iff]; intro h; rw [Array.contains_iff_mem, Array.mem_def] at h; simp [wasmLdUndefSymbolFlags] at h

private theorem specs_loop_preserves (xs : List SysLibSpec) (m : Std.HashMap String SysLibSpec)
    (k : String) (hnot : k ∉ xs.map SysLibSpec.name) :
    (Id.run (do
      let mut acc := m
      for sp in xs do
        acc := acc.insert sp.name sp
      return acc))[k]? = m[k]? := by
  induction xs generalizing m with
  | nil => rfl
  | cons hd tl ih =>
    have hne : hd.name ≠ k := fun heq => hnot (heq ▸ List.mem_cons_self)
    have htl : k ∉ tl.map SysLibSpec.name := fun hm => hnot (List.mem_cons_of_mem hd.name hm)
    have hbeq : (hd.name == k) = false := beq_false_of_ne hne
    have hstep : Id.run (do
        let mut acc := m
        for sp in (hd :: tl) do
          acc := acc.insert sp.name sp
        return acc) = Id.run (do
        let mut acc := m.insert hd.name hd
        for sp in tl do
          acc := acc.insert sp.name sp
        return acc) := by simp [Id.run]
    rw [hstep, ih (m.insert hd.name hd) htl]
    simp [Std.HashMap.getElem?_insert, hbeq]

private theorem specs_loop_getElem? (xs : List SysLibSpec) (m : Std.HashMap String SysLibSpec)
    (hnd : (xs.map SysLibSpec.name).Nodup) (sp : SysLibSpec) (hmem : sp ∈ xs) :
    (Id.run (do
      let mut acc := m
      for e in xs do
        acc := acc.insert e.name e
      return acc))[sp.name]? = some sp := by
  induction xs generalizing m with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_tl⟩
    have hstep : Id.run (do
        let mut acc := m
        for e in (hd :: tl) do
          acc := acc.insert e.name e
        return acc) = Id.run (do
        let mut acc := m.insert hd.name hd
        for e in tl do
          acc := acc.insert e.name e
        return acc) := by simp [Id.run]
    rw [hstep]
    rcases List.mem_cons.mp hmem with heq | htl
    · subst heq
      have hpres := specs_loop_preserves tl (m.insert sp.name sp) sp.name hnotmem
      have hself : (m.insert sp.name sp)[sp.name]? = some sp := by simp
      rw [hpres, hself]
    · exact ih (m.insert hd.name hd) hnd_tl htl

private theorem usableSpecs_names_eq (s : SettingsManager) :
    (usableSystemLibrarySpecs s).toList.map SysLibSpec.name = [
      "libemcc", "libclang_rt.builtins", "libclang_rt.profile", "libnoexit",
      "libllvmlibc", "libc", "libc_optz", "libprintf_long_double",
      "libwasm_workers", "libsockets", "libsockets_proxy",
      "crt1", "crt1_reactor", "crt1_proxy_main", "crtbegin-mt",
      "libc++abi", "libc++", "libunwind", "libmalloc", "libmimalloc",
      "libal", "libGL", "libembind", "libfetch", "libstb_image",
      "libwasmfs", "libwasmfs_no_fs", "libwasmfs_noderawfs", "libhtml5",
      "libclang_rt.ubsan_minimal", "libclang_rt.sanitizer_common",
      "libclang_rt.ubsan", "libclang_rt.lsan_common", "libclang_rt.lsan",
      "libclang_rt.asan", "libstandalonewasm", "libjsmath", "libstubs",
      "libopenmp"
    ] := by
  unfold usableSystemLibrarySpecs
  rfl

/-- **Theorem 119 (Issue #4 — System Library Specs Populated, Distinct & `libc`/`libsockets` Disjoint)**:
Universally for **every** `SettingsManager` `s`:
(a) All 39 entries in `usableSystemLibrarySpecs s` have pairwise distinct names (`Nodup`), so
    `getUsableSystemLibraries s` maps every spec's name to that exact spec;
(b) `libc_optz`, `libsockets`, `libsockets_proxy`, `libjsmath`, and `libopenmp` are ALL present in
    `getUsableSystemLibraries s` with non-empty `srcFiles` (zero empty stub archives!);
(c) `libc` includes `"system/lib/libc/musl/src/network"` in `srcDirs`, and EVERY source file in
    `libsockets.srcFiles` has its filename explicitly excluded in `libc.excludes` (preventing
    duplicate-symbol linker collisions between `libc` and `libsockets`). -/
theorem systemLibs_specs_populated_and_socket_disjoint (s : SettingsManager) :
    ((usableSystemLibrarySpecs s).toList.map SysLibSpec.name).Nodup ∧
    (∀ nm ∈ ["libc_optz", "libsockets", "libsockets_proxy", "libjsmath", "libopenmp"],
      ∃ sp, (getUsableSystemLibraries s)[nm]? = some sp ∧ 0 < sp.srcFiles.size) ∧
    (∃ libcSpec sockSpec,
      (getUsableSystemLibraries s)["libc"]? = some libcSpec ∧
      (getUsableSystemLibraries s)["libsockets"]? = some sockSpec ∧
      "system/lib/libc/musl/src/network" ∈ libcSpec.srcDirs.toList ∧
      ∀ f ∈ sockSpec.srcFiles.toList,
        ∃ ex ∈ libcSpec.excludes.toList, f = "system/lib/libc/musl/src/network/" ++ ex) := by
  have hNd : ((usableSystemLibrarySpecs s).toList.map SysLibSpec.name).Nodup := by
    rw [usableSpecs_names_eq s]
    simp
  have hLookup : ∀ sp ∈ (usableSystemLibrarySpecs s).toList,
      (getUsableSystemLibraries s)[sp.name]? = some sp := by
    intro sp hsp
    unfold getUsableSystemLibraries
    have h := specs_loop_getElem? (usableSystemLibrarySpecs s).toList {} hNd sp hsp
    simpa [Id.run, Array.forIn_toList] using h
  have hLen : (usableSystemLibrarySpecs s).size = 39 := by
    have h := congrArg List.length (usableSpecs_names_eq s)
    simpa using h
  have hGetIdx : ∀ (i : Nat) (hi : i < 39),
      (getUsableSystemLibraries s)[((usableSystemLibrarySpecs s)[i]'(by omega)).name]? =
        some ((usableSystemLibrarySpecs s)[i]'(by omega)) := by
    intro i hi
    exact hLookup _ (Array.getElem_mem_toList (by omega))
  -- Exact indices in `usableSystemLibrarySpecs`: libc=5, libc_optz=6, libsockets=9,
  -- libsockets_proxy=10, libjsmath=36, libopenmp=38.
  have hLibc := hGetIdx 5 (by omega)
  have hOptz := hGetIdx 6 (by omega)
  have hSock := hGetIdx 9 (by omega)
  have hSockProxy := hGetIdx 10 (by omega)
  have hJsMath := hGetIdx 36 (by omega)
  have hOpenMp := hGetIdx 38 (by omega)
  have hLibcNm : ((usableSystemLibrarySpecs s)[5]'(by omega)).name = "libc" := by
    unfold usableSystemLibrarySpecs; rfl
  have hOptzNm : ((usableSystemLibrarySpecs s)[6]'(by omega)).name = "libc_optz" := by
    unfold usableSystemLibrarySpecs; rfl
  have hSockNm : ((usableSystemLibrarySpecs s)[9]'(by omega)).name = "libsockets" := by
    unfold usableSystemLibrarySpecs; rfl
  have hSockProxyNm : ((usableSystemLibrarySpecs s)[10]'(by omega)).name = "libsockets_proxy" := by
    unfold usableSystemLibrarySpecs; rfl
  have hJsMathNm : ((usableSystemLibrarySpecs s)[36]'(by omega)).name = "libjsmath" := by
    unfold usableSystemLibrarySpecs; rfl
  have hOpenMpNm : ((usableSystemLibrarySpecs s)[38]'(by omega)).name = "libopenmp" := by
    unfold usableSystemLibrarySpecs; rfl
  rw [hLibcNm] at hLibc
  rw [hOptzNm] at hOptz
  rw [hSockNm] at hSock
  rw [hSockProxyNm] at hSockProxy
  rw [hJsMathNm] at hJsMath
  rw [hOpenMpNm] at hOpenMp
  refine ⟨hNd, ?_, ?_⟩
  · intro nm hnm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, hOptz, by unfold usableSystemLibrarySpecs; simp⟩
    · exact ⟨_, hSock, by unfold usableSystemLibrarySpecs; simp⟩
    · exact ⟨_, hSockProxy, by unfold usableSystemLibrarySpecs; simp⟩
    · exact ⟨_, hJsMath, by unfold usableSystemLibrarySpecs; simp⟩
    · exact ⟨_, hOpenMp, by unfold usableSystemLibrarySpecs; simp⟩
  · refine ⟨_, _, hLibc, hSock, ?_, ?_⟩
    · unfold usableSystemLibrarySpecs
      dsimp -zeta only [Id.run]
      exact mem_toList_append_left _ _ _ (by simp)
    · unfold usableSystemLibrarySpecs
      intro f hf
      change f ∈ [
        "system/lib/libc/musl/src/network/socket.c",
        "system/lib/libc/musl/src/network/socketpair.c",
        "system/lib/libc/musl/src/network/shutdown.c",
        "system/lib/libc/musl/src/network/bind.c",
        "system/lib/libc/musl/src/network/connect.c",
        "system/lib/libc/musl/src/network/listen.c",
        "system/lib/libc/musl/src/network/accept.c",
        "system/lib/libc/musl/src/network/getsockname.c",
        "system/lib/libc/musl/src/network/getpeername.c",
        "system/lib/libc/musl/src/network/send.c",
        "system/lib/libc/musl/src/network/recv.c",
        "system/lib/libc/musl/src/network/sendto.c",
        "system/lib/libc/musl/src/network/recvfrom.c",
        "system/lib/libc/musl/src/network/sendmsg.c",
        "system/lib/libc/musl/src/network/recvmsg.c",
        "system/lib/libc/musl/src/network/getsockopt.c",
        "system/lib/libc/musl/src/network/setsockopt.c",
        "system/lib/libc/musl/src/network/freeaddrinfo.c",
        "system/lib/libc/musl/src/network/gethostbyaddr.c",
        "system/lib/libc/musl/src/network/gethostbyaddr_r.c",
        "system/lib/libc/musl/src/network/gethostbyname.c",
        "system/lib/libc/musl/src/network/gethostbyname_r.c",
        "system/lib/libc/musl/src/network/gethostbyname2.c",
        "system/lib/libc/musl/src/network/gethostbyname2_r.c",
        "system/lib/libc/musl/src/network/in6addr_any.c",
        "system/lib/libc/musl/src/network/in6addr_loopback.c",
        "system/lib/libc/musl/src/network/accept4.c"
      ] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨"socket.c", by simp, by simp⟩
      · exact ⟨"socketpair.c", by simp, by simp⟩
      · exact ⟨"shutdown.c", by simp, by simp⟩
      · exact ⟨"bind.c", by simp, by simp⟩
      · exact ⟨"connect.c", by simp, by simp⟩
      · exact ⟨"listen.c", by simp, by simp⟩
      · exact ⟨"accept.c", by simp, by simp⟩
      · exact ⟨"getsockname.c", by simp, by simp⟩
      · exact ⟨"getpeername.c", by simp, by simp⟩
      · exact ⟨"send.c", by simp, by simp⟩
      · exact ⟨"recv.c", by simp, by simp⟩
      · exact ⟨"sendto.c", by simp, by simp⟩
      · exact ⟨"recvfrom.c", by simp, by simp⟩
      · exact ⟨"sendmsg.c", by simp, by simp⟩
      · exact ⟨"recvmsg.c", by simp, by simp⟩
      · exact ⟨"getsockopt.c", by simp, by simp⟩
      · exact ⟨"setsockopt.c", by simp, by simp⟩
      · exact ⟨"freeaddrinfo.c", by simp, by simp⟩
      · exact ⟨"gethostbyaddr.c", by simp, by simp⟩
      · exact ⟨"gethostbyaddr_r.c", by simp, by simp⟩
      · exact ⟨"gethostbyname.c", by simp, by simp⟩
      · exact ⟨"gethostbyname_r.c", by simp, by simp⟩
      · exact ⟨"gethostbyname2.c", by simp, by simp⟩
      · exact ⟨"gethostbyname2_r.c", by simp, by simp⟩
      · exact ⟨"in6addr_any.c", by simp, by simp⟩
      · exact ⟨"in6addr_loopback.c", by simp, by simp⟩
      · exact ⟨"accept4.c", by simp, by simp⟩

-- ============================================================================
-- Issue #5: Compile Flag Parity (`-mllvm -disable-lsr`, `-fignore-exceptions`,
--           No `-mthread-model`, No `-fvisibility=default` Without PIC)
-- ============================================================================

/-- **Theorem 120 (Issue #5 — `getLlvmBackendFlags` Always Disables LSR & Never Emits Forbidden Flags)**:
For **every** `SettingsManager`:
(a) `"-mllvm"` and `"-disable-lsr"` are unconditionally present in `getLlvmBackendFlags s`;
(b) `"-mthread-model"` and `"-fvisibility=default"` NEVER appear in `getLlvmBackendFlags s`. -/
theorem llvmBackendFlags_lsr_and_clean (s : SettingsManager) :
    ("-mllvm" ∈ (getLlvmBackendFlags s).toList ∧ "-disable-lsr" ∈ (getLlvmBackendFlags s).toList) ∧
    "-mthread-model" ∉ (getLlvmBackendFlags s).toList ∧
    "-fvisibility=default" ∉ (getLlvmBackendFlags s).toList := by
  have hNotMem : ∀ (x : String),
      x ≠ "-mllvm" → x ≠ "-combiner-global-alias-analysis=false" →
      x ≠ "-wasm-enable-sjlj" → x ≠ "-enable-emscripten-sjlj" →
      x ≠ "-wasm-use-legacy-eh" → x ≠ "-wasm-use-legacy-eh=0" →
      x ≠ "-disable-lsr" →
      (∀ rest, x ≠ "-emscripten-cxx-exceptions-allowed=" ++ rest) →
      x ∉ (getLlvmBackendFlags s).toList := by
    intro x h1 h2 h3 h4 h5 h6 h7 h8 hmem
    unfold getLlvmBackendFlags at hmem
    rw [mem_flatten_iff] at hmem
    rcases hmem with ⟨seg, hseg, hx⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
    rcases hseg with rfl | rfl | rfl | rfl | rfl
    · simp [h1, h2] at hx
    · split at hx
      · split at hx
        · simp [h1, h8] at hx
        · simp at hx
      · simp at hx
    · split at hx
      · simp [h1, h3] at hx
      · split at hx
        · simp [h1, h4] at hx
        · simp at hx
    · split at hx
      · split at hx
        · simp [h1, h5] at hx
        · simp [h1, h6] at hx
      · simp at hx
    · simp [h1, h7] at hx
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold getLlvmBackendFlags; rw [mem_flatten_iff]
    exact ⟨#["-mllvm", "-disable-lsr"], by simp, by simp⟩
  · unfold getLlvmBackendFlags; rw [mem_flatten_iff]
    exact ⟨#["-mllvm", "-disable-lsr"], by simp, by simp⟩
  · exact hNotMem "-mthread-model" (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
      (fun rest => str_ne_append_of_prefix_char _ _ rest 1 (by simp) (by simp))
  · exact hNotMem "-fvisibility=default" (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
      (fun rest => str_ne_append_of_prefix_char _ _ rest 1 (by simp) (by simp))

/-- **Theorem 121 (Issue #5 — `getCflags` Unconditionally Includes `-mllvm -disable-lsr` and
Respects `-fignore-exceptions`)**:
Directly on production `getCflags`:
(a) `"-mllvm"` and `"-disable-lsr"` are ALWAYS in `getCflags` for all configs, settings, and flags;
(b) Whenever `!WASM_EXCEPTIONS`, `DISABLE_EXCEPTION_CATCHING ≠ 0`, and `"-fexceptions" ∉ userFlags`,
    `"-fignore-exceptions"` is ALWAYS in `getCflags`. -/
theorem getCflags_lsr_and_ignore_exceptions (cfg : Config) (cache : Cache)
    (s : SettingsManager) (opts : EmccOptions) (isCxx : Bool) (userFlags : Array String) :
    ("-mllvm" ∈ (getCflags cfg cache s opts isCxx userFlags).toList ∧
     "-disable-lsr" ∈ (getCflags cfg cache s opts isCxx userFlags).toList) ∧
    (s.getBool "WASM_EXCEPTIONS" = false →
     s.getInt "DISABLE_EXCEPTION_CATCHING" ≠ 0 →
     userFlags.contains "-fexceptions" = false →
     "-fignore-exceptions" ∈ (getCflags cfg cache s opts isCxx userFlags).toList) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold getCflags; rw [mem_flatten_iff]
    exact ⟨getLlvmBackendFlags s, by simp, (llvmBackendFlags_lsr_and_clean s).1.1⟩
  · unfold getCflags; rw [mem_flatten_iff]
    exact ⟨getLlvmBackendFlags s, by simp, (llvmBackendFlags_lsr_and_clean s).1.2⟩
  · intro hNoWasmEh hNoCatch hNoUserEx
    unfold getCflags; rw [mem_flatten_iff]
    have hne : (s.getInt "DISABLE_EXCEPTION_CATCHING" != 0) = true := bne_iff_ne.mpr hNoCatch
    refine ⟨#["-fignore-exceptions"], ?_, by simp⟩
    simp only [hNoWasmEh, hne, hNoUserEx, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
    simp

private def getCflagsStaticFlagsNoVis : List String := [
  "-target", "wasm64-unknown-emscripten", "wasm32-unknown-emscripten",
  "-fwasm-exceptions", "-fignore-exceptions", "-femscripten-exceptions",
  "-fno-inline-functions", "-mtail-call", "-pthread", "-matomics", "-mbulk-memory", "-fPIC",
  "-D__EMSCRIPTEN_TRACING__=1", "-D__EMSCRIPTEN_SHARED_MEMORY__=1",
  "-D__EMSCRIPTEN_WASM_WORKERS__=1", "-msimd128",
  "-D__SSE__=1", "-D__SSE2__=1", "-D__SSE3__=1", "-D__SSSE3__=1",
  "-D__SSE4_1__=1", "-D__SSE4_2__=1", "-D__AVX__=1", "-D__AVX2__=1", "-D__FMA__=1",
  "-D__ARM_NEON__=1", "-Xclang", "-iwithsysroot/include/fakesdl",
  "-iwithsysroot/include/compat", "-Oz", "-Os", "-g", "-g1",
  "-flto=thin", "-flto=full", "-fno-omit-frame-pointer"
]

/-- **Theorem 122 (Issue #5 — `getCflags` Never Emits `-mthread-model`, and Never Emits
`-fvisibility=default` for Non-PIC Builds)**:
Directly on production `getCflags`:
(a) `"-mthread-model"` is NEVER emitted by `getCflags` (assuming port cflags don't inject it);
(b) When `!MAIN_MODULE`, `!SIDE_MODULE`, `!LINKABLE`, and `"-fPIC" ∉ userFlags`,
    `"-fvisibility=default"` is NEVER emitted by `getCflags` (assuming port cflags don't inject it). -/
theorem getCflags_no_mthread_model_and_no_default_vis_without_pic
    (cfg : Config) (cache : Cache) (s : SettingsManager) (opts : EmccOptions)
    (isCxx : Bool) (userFlags : Array String) :
    ("-mthread-model" ∉ (portsAddCflags cache s opts.usePorts).toList →
      "-mthread-model" ∉ (getCflags cfg cache s opts isCxx userFlags).toList) ∧
    ("-fvisibility=default" ∉ (portsAddCflags cache s opts.usePorts).toList →
      s.getBool "MAIN_MODULE" = false →
      s.getBool "SIDE_MODULE" = false →
      s.getBool "LINKABLE" = false →
      userFlags.contains "-fPIC" = false →
      "-fvisibility=default" ∉ (getCflags cfg cache s opts isCxx userFlags).toList) := by
  have hNotMem : ∀ (x : String),
      x ∉ getCflagsStaticFlagsNoVis →
      (x ≠ "-fvisibility=default" ∨
        (s.getBool "MAIN_MODULE" = false ∧ s.getBool "SIDE_MODULE" = false ∧
         s.getBool "LINKABLE" = false ∧ userFlags.contains "-fPIC" = false)) →
      x ∉ (getLlvmBackendFlags s).toList →
      x ∉ (portsAddCflags cache s opts.usePorts).toList →
      (∀ rest, x ≠ "--sysroot=" ++ rest) →
      (∀ rest, x ≠ "-O" ++ rest) →
      (∀ rest, x ≠ "-flto=" ++ rest) →
      (∀ rest, x ≠ "-fsanitize=" ++ rest) →
      x ∉ (getCflags cfg cache s opts isCxx userFlags).toList := by
    intro x hStatic hVis hBack hPorts hSysroot hOpt hLto hSan hmem
    have hNe : ∀ a : String, x = a → a ∈ getCflagsStaticFlagsNoVis → False :=
      fun a heq ha => hStatic (heq ▸ ha)
    unfold getCflags at hmem
    rw [mem_flatten_iff] at hmem
    rcases hmem with ⟨seg, hseg, hx⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
    rcases hseg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- target triple
      unfold getTargetTriple at hx
      cases h64 : s.getBool "MEMORY64"
      · simp only [h64, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with heq | heq <;> exact hNe _ heq (by simp [getCflagsStaticFlagsNoVis])
      · simp only [h64, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with heq | heq <;> exact hNe _ heq (by simp [getCflagsStaticFlagsNoVis])
    · -- exceptions
      split at hx
      · split at hx
        · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
        · simp at hx
      · split at hx
        · split at hx
          · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
          · simp at hx
        · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
    · -- inlining limit
      split at hx
      · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
      · simp at hx
    · -- tail-call
      split at hx
      · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
      · simp at hx
    · -- threading
      split at hx
      · split at hx
        · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
        · simp at hx
      · split at hx
        · simp only [Array.toList_append, List.mem_append] at hx
          rcases hx with h1 | h2
          · split at h1
            · exact hNe _ (by simpa using h1) (by simp [getCflagsStaticFlagsNoVis])
            · simp at h1
          · split at h2
            · exact hNe _ (by simpa using h2) (by simp [getCflagsStaticFlagsNoVis])
            · simp at h2
        · simp at hx
    · -- -fPIC
      split at hx
      · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
      · simp at hx
    · -- -fvisibility=default
      rcases hVis with hne | ⟨hm, hs, hl, hp⟩
      · split at hx
        · split at hx
          · exact hne (by simpa using hx)
          · simp at hx
        · simp at hx
      · simp only [hm, hs, hl, hp, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hx
        simp at hx
    · -- LLVM backend flags
      exact hBack hx
    · -- --sysroot=...
      exact hSysroot _ (by simpa using hx)
    · -- EMSCRIPTEN_TRACING
      split at hx
      · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
      · simp at hx
    · -- SHARED_MEMORY macro
      split at hx
      · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
      · simp at hx
    · -- WASM_WORKERS macro
      split at hx
      · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
      · simp at hx
    · -- portsAddCflags
      exact hPorts hx
    · -- -msimd128
      split at hx
      · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
      · simp at hx
    · -- SSE/AVX/NEON macros
      split at hx
      · rw [mem_flatten_iff] at hx
        rcases hx with ⟨sseg, hsseg, hsx⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsseg
        rcases hsseg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hNe _ (by simpa using hsx) (by simp [getCflagsStaticFlagsNoVis])
        · split at hsx
          · exact hNe _ (by simpa using hsx) (by simp [getCflagsStaticFlagsNoVis])
          · simp at hsx
        · split at hsx
          · exact hNe _ (by simpa using hsx) (by simp [getCflagsStaticFlagsNoVis])
          · simp at hsx
        · split at hsx
          · exact hNe _ (by simpa using hsx) (by simp [getCflagsStaticFlagsNoVis])
          · simp at hsx
        · split at hsx
          · exact hNe _ (by simpa using hsx) (by simp [getCflagsStaticFlagsNoVis])
          · simp at hsx
        · split at hsx
          · exact hNe _ (by simpa using hsx) (by simp [getCflagsStaticFlagsNoVis])
          · simp at hsx
        · split at hsx
          · exact hNe _ (by simpa using hsx) (by simp [getCflagsStaticFlagsNoVis])
          · simp at hsx
        · split at hsx
          · exact hNe _ (by simpa using hsx) (by simp [getCflagsStaticFlagsNoVis])
          · simp at hsx
        · split at hsx
          · exact hNe _ (by simpa using hsx) (by simp [getCflagsStaticFlagsNoVis])
          · simp at hsx
        · split at hsx
          · exact hNe _ (by simpa using hsx) (by simp [getCflagsStaticFlagsNoVis])
          · simp at hsx
      · simp at hx
    · -- -nostdinc compat/fakesdl
      split at hx
      · simp only [Array.toList_append, List.mem_append] at hx
        rcases hx with h1 | h2
        · split at h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with heq | heq <;> exact hNe _ heq (by simp [getCflagsStaticFlagsNoVis])
          · simp at h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with heq | heq <;> exact hNe _ heq (by simp [getCflagsStaticFlagsNoVis])
      · simp at hx
    · -- opt level
      split at hx
      · split at hx
        · split at hx
          · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
          · split at hx
            · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
            · simp only [List.mem_singleton] at hx
              change x = "-O" ++ toString (s.getInt "OPT_LEVEL") at hx
              exact hOpt _ hx
        · simp at hx
      · simp at hx
    · -- debug level
      split at hx
      · split at hx
        · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
        · split at hx
          · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
          · simp at hx
      · simp at hx
    · -- LTO
      split at hx
      · split at hx
        · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
        · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
        · simp only [List.mem_singleton] at hx
          change x = "-flto=" ++ _ at hx
          exact hLto _ hx
        · simp at hx
      · simp at hx
    · -- -fsanitize=
      split at hx
      · exact hSan _ (by simpa using hx)
      · simp at hx
    · -- -fno-omit-frame-pointer
      split at hx
      · exact hNe _ (by simpa using hx) (by simp [getCflagsStaticFlagsNoVis])
      · simp at hx
  constructor
  · intro hPorts
    exact hNotMem "-mthread-model" (by simp [getCflagsStaticFlagsNoVis]) (Or.inl (by simp))
      (llvmBackendFlags_lsr_and_clean s).2.1 hPorts
      (fun rest => str_ne_append_of_prefix_char _ _ rest 1 (by simp) (by simp))
      (fun rest => str_ne_append_of_prefix_char _ _ rest 1 (by simp) (by simp))
      (fun rest => str_ne_append_of_prefix_char _ _ rest 1 (by simp) (by simp))
      (fun rest => str_ne_append_of_prefix_char _ _ rest 1 (by simp) (by simp))
  · intro hPorts hm hs hl hp
    exact hNotMem "-fvisibility=default" (by simp [getCflagsStaticFlagsNoVis]) (Or.inr ⟨hm, hs, hl, hp⟩)
      (llvmBackendFlags_lsr_and_clean s).2.2 hPorts
      (fun rest => str_ne_append_of_prefix_char _ _ rest 1 (by simp) (by simp))
      (fun rest => str_ne_append_of_prefix_char _ _ rest 1 (by simp) (by simp))
      (fun rest => str_ne_append_of_prefix_char _ _ rest 2 (by simp) (by simp))
      (fun rest => str_ne_append_of_prefix_char _ _ rest 2 (by simp) (by simp))

-- ============================================================================
-- Issue #6: Canonical Local Packing, 3-Tier Locality Bijection, and
--           Safe Structured-CFG Single-Caller Inlining
-- ============================================================================

/-- **Theorem 123 (Issue #6 — `localSortLess` Is Strictly Frequency-Independent for `<= 128` Locals)**:
When `needsFreqOrder = false`, `Wasm.localSortLess` ignores both `typeTotals` and per-local
access counts `f1, f2`, sorting exclusively by canonical `(ValType.toByte, origIdx)` so similar
functions preserve identical local numbering for LZ77/gzip/brotli compression. -/
theorem localSortLess_canonical_freq_independent
    (t1 t2 : Std.HashMap Wasm.ValType Nat)
    (i1 i2 : Nat) (vt1 vt2 : Wasm.ValType) (f1 f1' f2 f2' : Nat) :
    Wasm.localSortLess false t1 (i1, vt1, f1) (i2, vt2, f2) =
    Wasm.localSortLess false t2 (i1, vt1, f1') (i2, vt2, f2') := by
  rfl

private theorem list_range_pairwise_lt (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    omega

private theorem list_pairwise_filter {α : Type} {R : α → α → Prop} {p : α → Bool}
    {l : List α} (h : l.Pairwise R) : (l.filter p).Pairwise R := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rcases List.pairwise_cons.mp h with ⟨hrel, htl⟩
    simp only [List.filter_cons]
    cases p hd
    · exact ih htl
    · exact List.pairwise_cons.mpr ⟨fun y hy => hrel y (List.mem_filter.mp hy).1, ih htl⟩

private theorem list_nodup_of_pairwise_lt {l : List Nat} (h : l.Pairwise (· < ·)) : l.Nodup :=
  h.imp (fun {_ _} hlt => Nat.ne_of_lt hlt)

/-- **Theorem 124 (Issue #6 — 3-Tier `assembleThreeTierOrder` Bijection & Link-Order Soundness)**:
Given any disjoint partition of `{0 .. nDef - 1}` into `tier1` (no duplicates, `< nDef`), `isT1`,
and `isT2`, production `Wasm.assembleThreeTierOrder tier1 nDef isT1 isT2` satisfies:
(a) `Nodup` (no function duplicated);
(b) Exact coverage `∀ x, x ∈ order ↔ x < nDef` (no function dropped or out of bounds);
(c) Both Tier-2 (`(List.range nDef).filter isT1`) and Tier-3 (`(List.range nDef).filter isT2`)
    are strictly ascending (`Pairwise (· < ·)`), preserving exact `wasm-ld` link order! -/
theorem assembleThreeTierOrder_bijection_and_link_order
    (tier1 : List Nat) (nDef : Nat) (isT1 isT2 : Nat → Bool)
    (hNd1 : tier1.Nodup)
    (hBound1 : ∀ x ∈ tier1, x < nDef)
    (hDisj1 : ∀ x, x ∈ tier1 → isT1 x = false)
    (hDisj2 : ∀ x, x ∈ tier1 → isT2 x = false)
    (hDisj12 : ∀ x < nDef, isT1 x = true → isT2 x = false)
    (hCover : ∀ x < nDef, x ∈ tier1 ∨ isT1 x = true ∨ isT2 x = true) :
    (Wasm.assembleThreeTierOrder tier1 nDef isT1 isT2).Nodup ∧
    (∀ x, x ∈ Wasm.assembleThreeTierOrder tier1 nDef isT1 isT2 ↔ x < nDef) ∧
    ((List.range nDef).filter isT1).Pairwise (· < ·) ∧
    ((List.range nDef).filter isT2).Pairwise (· < ·) := by
  have hPw1 : ((List.range nDef).filter isT1).Pairwise (· < ·) :=
    list_pairwise_filter (list_range_pairwise_lt nDef)
  have hPw2 : ((List.range nDef).filter isT2).Pairwise (· < ·) :=
    list_pairwise_filter (list_range_pairwise_lt nDef)
  have hNdT1 : ((List.range nDef).filter isT1).Nodup := list_nodup_of_pairwise_lt hPw1
  have hNdT2 : ((List.range nDef).filter isT2).Nodup := list_nodup_of_pairwise_lt hPw2
  refine ⟨?_, ?_, hPw1, hPw2⟩
  · unfold Wasm.assembleThreeTierOrder
    rw [List.nodup_append]
    refine ⟨?_, hNdT2, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hNd1, hNdT1, ?_⟩
      intro a ha b hb heq
      subst heq
      have h1 : isT1 a = false := hDisj1 a ha
      have h2 : isT1 a = true := (List.mem_filter.mp hb).2
      rw [h1] at h2; cases h2
    · intro a ha b hb heq
      subst heq
      have hb2 : isT2 a = true := (List.mem_filter.mp hb).2
      have hbLt : a < nDef := List.mem_range.mp (List.mem_filter.mp hb).1
      rcases List.mem_append.mp ha with ha1 | ha2
      · have := hDisj2 a ha1; rw [this] at hb2; cases hb2
      · have := hDisj12 a hbLt (List.mem_filter.mp ha2).2; rw [this] at hb2; cases hb2
  · intro x
    unfold Wasm.assembleThreeTierOrder
    simp only [List.mem_append, List.mem_filter, List.mem_range]
    constructor
    · rintro ((hx1 | ⟨hxLt, _⟩) | ⟨hxLt, _⟩)
      · exact hBound1 x hx1
      · exact hxLt
      · exact hxLt
    · intro hxLt
      rcases hCover x hxLt with h0 | h1 | h2
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr ⟨hxLt, h1⟩)
      · exact Or.inr ⟨hxLt, h2⟩

private theorem inlineCheckStep_preserves_false (fIdx : Nat) (canUseCfg : Bool)
    (hasCfg : Bool) (depth : Nat) (ins : Wasm.Instr) :
    (Wasm.inlineCalleeCheckStep fIdx canUseCfg (false, hasCfg, depth) ins).1 = false := by
  rfl

private theorem inlineCheckFold_preserves_false (fIdx : Nat) (canUseCfg : Bool)
    (ops : List Wasm.Instr) (hasCfg : Bool) (depth : Nat) :
    (ops.foldl (Wasm.inlineCalleeCheckStep fIdx canUseCfg) (false, hasCfg, depth)).1 = false := by
  induction ops generalizing hasCfg depth with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    change (tl.foldl (Wasm.inlineCalleeCheckStep fIdx canUseCfg) (false, hasCfg, depth)).1 = false
    exact ih hasCfg depth

private theorem inlineCheckFold_false_of_mem (fIdx : Nat) (canUseCfg : Bool)
    (ops : List Wasm.Instr) (bad : Wasm.Instr) (hmem : bad ∈ ops)
    (hbad : ∀ st, (Wasm.inlineCalleeCheckStep fIdx canUseCfg st bad).1 = false)
    (st0 : Bool × Bool × Nat) :
    (ops.foldl (Wasm.inlineCalleeCheckStep fIdx canUseCfg) st0).1 = false := by
  induction ops generalizing st0 with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with heq | htl
    · subst heq
      have hstep := hbad st0
      cases hres : Wasm.inlineCalleeCheckStep fIdx canUseCfg st0 bad with
      | mk s1 r1 =>
        rcases r1 with ⟨hc1, d1⟩
        rw [hres] at hstep
        dsimp only at hstep
        subst hstep
        exact inlineCheckFold_preserves_false fIdx canUseCfg tl hc1 d1
    · exact ih htl _

/-- Predicate identifying instructions strictly forbidden inside any inlined callee (EH, tail calls,
typed indirect calls, or self-recursion). -/
def isForbiddenInlineInstr (fIdx : Nat) : Wasm.Instr → Bool
  | .tryLegacy _ | .tryTable _ _ | .catchLegacy _
  | .throw _ | .rethrow _ | .delegate _
  | .simple 0x19 | .simple 0x0a
  | .returnCall _ | .returnCallIndirect _ _ | .callRef _ | .returnCallRef _ => true
  | .call c => c == fIdx
  | _ => false

/-- **Theorem 125 (Issue #6 — Inliner Provably Rejects EH, Tail Calls & Self-Recursion)**:
For **every** `fIdx`, `canUseCfg`, and `bodyOps`, if ANY instruction in `bodyOps` satisfies
`isForbiddenInlineInstr fIdx` (any Wasm EH op, `return_call*`, `call_ref`, or self-call), then
production `Wasm.checkInlineCalleeBody fIdx canUseCfg bodyOps` MUST return `isSafe = false`. -/
theorem inline_check_rejects_forbidden (fIdx : Nat) (canUseCfg : Bool)
    (bodyOps : List Wasm.Instr) (bad : Wasm.Instr)
    (hmem : bad ∈ bodyOps) (hforb : isForbiddenInlineInstr fIdx bad = true) :
    (Wasm.checkInlineCalleeBody fIdx canUseCfg bodyOps).1 = false := by
  unfold Wasm.checkInlineCalleeBody
  have hfold : (bodyOps.foldl (Wasm.inlineCalleeCheckStep fIdx canUseCfg) (true, false, 0)).1 = false := by
    apply inlineCheckFold_false_of_mem fIdx canUseCfg bodyOps bad hmem
    intro ⟨s, hc, d⟩
    cases s
    · rfl
    · cases bad <;> simp [isForbiddenInlineInstr] at hforb
      all_goals try (simp [Wasm.inlineCalleeCheckStep]; done)
      case simple op =>
        by_cases h1 : op = 0x19
        · subst h1; simp [Wasm.inlineCalleeCheckStep]
        · by_cases h2 : op = 0x0a
          · subst h2; simp [Wasm.inlineCalleeCheckStep]
          · simp [h1, h2] at hforb
      case call c =>
        simp [Wasm.inlineCalleeCheckStep, hforb]
  cases hf : bodyOps.foldl (Wasm.inlineCalleeCheckStep fIdx canUseCfg) (true, false, 0) with
  | mk s r =>
    rcases r with ⟨hc, d⟩
    rw [hf] at hfold
    dsimp only at hfold
    subst hfold
    rfl

/-- **Theorem 126 (Issue #6 — Straight-Line Mode Rejects All CFG Instructions)**:
When `canUseCfg = false` (multi-caller ultra-tiny or Asyncify), ANY `block`, `loop`, `if`,
`else`, `end`, `br`, `br_if`, `br_table`, or `return` inside `bodyOps` causes
`Wasm.checkInlineCalleeBody fIdx false bodyOps` to return `isSafe = false`. -/
theorem inline_check_straightline_rejects_cfg (fIdx : Nat) (bodyOps : List Wasm.Instr)
    (bad : Wasm.Instr) (hmem : bad ∈ bodyOps)
    (hcfg : match bad with
      | .block _ | .loop _ | .«if» _ | .br _ | .brIf _ | .brTable _ _
      | .simple 0x05 | .simple 0x0b | .simple 0x0f => true
      | _ => false) :
    (Wasm.checkInlineCalleeBody fIdx false bodyOps).1 = false := by
  unfold Wasm.checkInlineCalleeBody
  have hfold : (bodyOps.foldl (Wasm.inlineCalleeCheckStep fIdx false) (true, false, 0)).1 = false := by
    apply inlineCheckFold_false_of_mem fIdx false bodyOps bad hmem
    intro ⟨s, hc, d⟩
    cases s
    · rfl
    · cases bad <;> simp at hcfg
      all_goals try (simp [Wasm.inlineCalleeCheckStep]; done)
      case simple op =>
        by_cases h1 : op = 0x05
        · subst h1; simp [Wasm.inlineCalleeCheckStep]
        · by_cases h2 : op = 0x0b
          · subst h2; simp [Wasm.inlineCalleeCheckStep]
          · by_cases h3 : op = 0x0f
            · subst h3; simp [Wasm.inlineCalleeCheckStep]
            · simp [h1, h2, h3] at hcfg
  cases hf : bodyOps.foldl (Wasm.inlineCalleeCheckStep fIdx false) (true, false, 0) with
  | mk s r =>
    rcases r with ⟨hc, d⟩
    rw [hf] at hfold
    dsimp only at hfold
    subst hfold
    rfl

private theorem rewriteInlineInstr_no_return (base depth : Nat) (ins : Wasm.Instr) :
    (Wasm.rewriteInlineInstr base depth ins).1 ≠ .simple 0x0f := by
  cases ins with
  | simple op =>
    by_cases h1 : op = 0x0b
    · subst h1; intro h; cases h
    · by_cases h2 : op = 0x0f
      · subst h2; intro h; simp [Wasm.rewriteInlineInstr] at h
      · simp [Wasm.rewriteInlineInstr, h1, h2]
  | _ => simp [Wasm.rewriteInlineInstr]

private theorem rewriteInlineInstr_locals_ge (base depth : Nat) (ins : Wasm.Instr) :
    match (Wasm.rewriteInlineInstr base depth ins).1 with
    | .localGet l | .localSet l | .localTee l => base ≤ l
    | _ => True := by
  cases ins with
  | localGet l => simp [Wasm.rewriteInlineInstr]
  | localSet l => simp [Wasm.rewriteInlineInstr]
  | localTee l => simp [Wasm.rewriteInlineInstr]
  | simple op =>
    by_cases h1 : op = 0x0b
    · subst h1; simp [Wasm.rewriteInlineInstr]
    · by_cases h2 : op = 0x0f
      · subst h2; simp [Wasm.rewriteInlineInstr]
      · simp [Wasm.rewriteInlineInstr, h1, h2]
  | _ => simp [Wasm.rewriteInlineInstr]

private theorem rewriteInlinedBodyOps_invariants (base : Nat) :
    ∀ (depth : Nat) (ops : List Wasm.Instr),
      (∀ x ∈ Wasm.rewriteInlinedBodyOps base depth ops, x ≠ .simple 0x0f) ∧
      (∀ x ∈ Wasm.rewriteInlinedBodyOps base depth ops,
        match x with
        | .localGet l | .localSet l | .localTee l => base ≤ l
        | _ => True)
  | _, [] => ⟨by simp [Wasm.rewriteInlinedBodyOps], by simp [Wasm.rewriteInlinedBodyOps]⟩
  | depth, ins :: rest => by
    have ih := rewriteInlinedBodyOps_invariants base (Wasm.rewriteInlineInstr base depth ins).2 rest
    have hnr := rewriteInlineInstr_no_return base depth ins
    have hloc := rewriteInlineInstr_locals_ge base depth ins
    constructor
    · intro x hx
      simp only [Wasm.rewriteInlinedBodyOps, List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact hnr
      · exact ih.1 x hrest
    · intro x hx
      simp only [Wasm.rewriteInlinedBodyOps, List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact hloc
      · exact ih.2 x hrest

/-- **Theorem 127 (Issue #6 — Inlined Body Rewriter Eliminates All `return`, Keeps Locals Disjoint,
and Wraps CFG Bodies)**:
For **every** `base`, `hasCfg`, `wrapperBt`, and `bodyOps`, production
`Wasm.wrapInlinedBodyOps base hasCfg wrapperBt bodyOps` satisfies:
(a) `.simple 0x0f` (`return`) NEVER appears anywhere in the inlined instructions;
(b) Every `local.get`/`local.set`/`local.tee` index `l` satisfies `base ≤ l` (strictly disjoint
    from all pre-existing caller locals `< base`);
(c) Whenever `hasCfg = true`, the output begins with `.block wrapperBt` and ends with `.simple 0x0b`. -/
theorem inline_rewrite_safety (base : Nat) (hasCfg : Bool) (wrapperBt : Wasm.BlockType)
    (bodyOps : List Wasm.Instr) :
    (.simple 0x0f ∉ Wasm.wrapInlinedBodyOps base hasCfg wrapperBt bodyOps) ∧
    (∀ x ∈ Wasm.wrapInlinedBodyOps base hasCfg wrapperBt bodyOps,
      match x with
      | .localGet l | .localSet l | .localTee l => base ≤ l
      | _ => True) ∧
    (hasCfg = true →
      Wasm.wrapInlinedBodyOps base true wrapperBt bodyOps =
        .block wrapperBt :: Wasm.rewriteInlinedBodyOps base 0 bodyOps ++ [.simple 0x0b]) := by
  have hinv := rewriteInlinedBodyOps_invariants base 0 bodyOps
  refine ⟨?_, ?_, ?_⟩
  · unfold Wasm.wrapInlinedBodyOps
    cases hasCfg
    · intro hmem; exact hinv.1 (.simple 0x0f) hmem rfl
    · simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((h1 | h2) | h3)
      · cases h1
      · exact hinv.1 (.simple 0x0f) h2 rfl
      · cases h3
  · intro x hx
    unfold Wasm.wrapInlinedBodyOps at hx
    cases hasCfg
    · exact hinv.2 x hx
    · simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | h2) | rfl
      · trivial
      · exact hinv.2 x h2
      · trivial
  · intro _
    rfl

-- ============================================================================
-- Issue #7: Emscripten Runtime Assets Version Check Policy
-- ============================================================================

/-- **Theorem 128 (Issue #7 — `checkAssetsVersionDecision` Exact Match, Fail-Closed & Override Soundness)**:
For **every** `emRoot`, `expected`, and `allowMismatch`:
(a) Exact version match (`some expected`) succeeds silently (`.ok none`);
(b) Missing `emscripten-version.txt` (`none`) fails closed when `allowMismatch = false`;
(c) Any mismatched version `found ≠ expected` fails closed when `allowMismatch = false`;
(d) Missing or mismatched version with `allowMismatch = true` succeeds with an explicit warning. -/
theorem assetsVersion_policy_sound (emRoot : System.FilePath) (expected : String) :
    (∀ allowMismatch : Bool,
      checkAssetsVersionDecision emRoot (some expected) expected allowMismatch = .ok none) ∧
    ((checkAssetsVersionDecision emRoot none expected false).isOk = false) ∧
    (∀ found : String, found ≠ expected →
      (checkAssetsVersionDecision emRoot (some found) expected false).isOk = false) ∧
    (∀ found : Option String, found ≠ some expected →
      ∃ warnMsg, checkAssetsVersionDecision emRoot found expected true = .ok (some warnMsg)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro allowMismatch
    simp [checkAssetsVersionDecision]
  · simp [checkAssetsVersionDecision, Except.isOk, Except.toBool]
  · intro found hne
    have hbeq : (found == expected) = false := beq_false_of_ne hne
    simp [checkAssetsVersionDecision, hbeq, Except.isOk, Except.toBool]
  · intro found hne
    cases found with
    | none =>
      simp [checkAssetsVersionDecision]
    | some ver =>
      have hne' : ver ≠ expected := fun h => hne (congrArg some h)
      have hbeq : (ver == expected) = false := beq_false_of_ne hne'
      simp [checkAssetsVersionDecision, hbeq]

-- ============================================================================
-- Bonus Fix (`Wasm2Js.lean`): `local.tee` Never Aliases Mutable Local `l{li}`
-- ============================================================================

/-- **Theorem 129 (Bonus — `Wasm2Js.emitLocalTeeStep` Never Pushes Mutable Local Name `l{li}`)**:
For **every** local index `li`, RHS expression `v`, and temporary counter `tmpCounter`:
`Wasm.emitLocalTeeStep li v tmpCounter` materializes `v` into `var t{tmpCounter} = {v};`,
assigns `l{li} = t{tmpCounter};`, increments `tmpCounter`, and pushes `t{tmpCounter}` — which
is provably distinct from mutable `l{li}`! -/
theorem wasm2js_localTee_no_mutable_alias (li : Nat) (v : String) (tmpCounter : Nat) :
    let res := Wasm.emitLocalTeeStep li v tmpCounter
    res.1 = #[s!"  var t{tmpCounter} = {v};", s!"  l{li} = t{tmpCounter};"] ∧
    res.2.1 = s!"t{tmpCounter}" ∧
    res.2.1 ≠ s!"l{li}" ∧
    res.2.2 = tmpCounter + 1 := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · unfold Wasm.emitLocalTeeStep
    simp only [Array.mk.injEq, List.cons.injEq, and_true]
    constructor
    · apply String.toList_injective
      change ("  var " ++ ("t" ++ toString tmpCounter) ++ " = " ++ v ++ ";").toList =
             ("  var t" ++ toString tmpCounter ++ " = " ++ v ++ ";").toList
      simp [String.toList_append]
    · apply String.toList_injective
      change ("  l" ++ toString li ++ " = " ++ ("t" ++ toString tmpCounter) ++ ";").toList =
             ("  l" ++ toString li ++ " = t" ++ toString tmpCounter ++ ";").toList
      simp [String.toList_append]
  · intro heq
    unfold Wasm.emitLocalTeeStep at heq
    dsimp only at heq
    have hlist := congrArg String.toList heq
    have ht : (s!"t{tmpCounter}").toList.head? = some 't' := by
      change ("t" ++ toString tmpCounter).toList.head? = some 't'
      simp [String.toList_append]
    have hl : (s!"l{li}").toList.head? = some 'l' := by
      change ("l" ++ toString li).toList.head? = some 'l'
      simp [String.toList_append]
    have hh := congrArg List.head? hlist
    rw [ht, hl] at hh
    cases hh

-- ============================================================================
-- Cold-Cache `libc-mt.a` Fix (`SystemLibs.lean`): `pthread_create.c` Mailbox Guard
-- ============================================================================

/-- **Theorem 130 (`patchPthreadCreate` Never Injects `new->mailbox` When Header Is Non-Pointer)**:
For **every** `pthread_create.c` source `rawTxt` and **every** `pthread_impl.h` header `hdr`,
whenever `pthreadMailboxIsPointer hdr = false` (e.g. Emscripten ≥ 7.0.2 where `mailbox` is an
embedded `em_thread_mailbox` value struct), `patchPthreadCreate rawTxt (some hdr)` behaves
identically to `patchPthreadCreate rawTxt none` and skips the `new->mailbox` rewrite branch. -/
theorem patchPthreadCreate_eq_none_of_not_pointer (rawTxt hdr : String)
    (h : pthreadMailboxIsPointer hdr = false) :
    patchPthreadCreate rawTxt (some hdr) = patchPthreadCreate rawTxt none := by
  simp [patchPthreadCreate, h]

/-- **Theorem 131 (`patchPthreadCreate` Exact No-Op & Zero Warnings on Emscripten ≥ 7.0.2)**:
For **every** `rawTxt : String` and `hdr : Option String`:
when `rawTxt` already guards `block` (`if (!block)` present, unchecked `blockAnchor` absent)
and `hdr` does not declare `mailbox` as a pointer, `patchPthreadCreate rawTxt hdr` returns
`(rawTxt, #[])` — leaving `pthread_create.c` byte-identical with zero warnings. -/
theorem patchPthreadCreate_no_op_when_upstream_fixed (rawTxt : String) (hdr : Option String)
    (hNoAnchor : strContainsSubstr rawTxt
      "  unsigned char* block = emscripten_builtin_malloc(size);\n  memset(block, 0, zero_size);" = false)
    (hHasGuard : strContainsSubstr rawTxt "if (!block)" = true)
    (hNotPtr : (match hdr with | some h => pthreadMailboxIsPointer h | none => false) = false) :
    patchPthreadCreate rawTxt hdr = (rawTxt, #[]) := by
  cases hdr with
  | none => simp [patchPthreadCreate, hNoAnchor, hHasGuard]
  | some h => simp [patchPthreadCreate, hNoAnchor, hHasGuard, hNotPtr]

/-- **Theorem 132 (`patchPthreadCreate` Leaves Source Untouched Without Anchor or Pointer Mailbox)**:
For **every** `rawTxt : String` and `hdr : Option String` where neither the unchecked 7.0.0
`blockAnchor` is present nor `hdr` declares a pointer `mailbox`, `(patchPthreadCreate rawTxt hdr).1 = rawTxt`
(even if `"if (!block)"` is absent, only a warning is recorded and no ill-typed C is injected). -/
theorem patchPthreadCreate_source_unchanged_without_anchor_or_ptr (rawTxt : String)
    (hdr : Option String)
    (hNoAnchor : strContainsSubstr rawTxt
      "  unsigned char* block = emscripten_builtin_malloc(size);\n  memset(block, 0, zero_size);" = false)
    (hNotPtr : (match hdr with | some h => pthreadMailboxIsPointer h | none => false) = false) :
    (patchPthreadCreate rawTxt hdr).1 = rawTxt := by
  unfold patchPthreadCreate
  cases hdr with
  | none =>
    simp only [hNoAnchor, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    split <;> rfl
  | some h =>
    simp only [hNoAnchor, hNotPtr, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    split <;> rfl

private theorem mem_strip_of_mem (cs : List Char) (c : Char)
    (h : c ∈ stripCCommentsAndTrimEnd.strip cs) : c ∈ cs := by
  induction cs with
  | nil => simp [stripCCommentsAndTrimEnd.strip] at h
  | cons a rest ih =>
    rw [stripCCommentsAndTrimEnd.strip.eq_def] at h
    split at h
    · simp at h
    · simp at h
    · next _ a' rest' _ _ heq =>
      cases heq
      simp only [List.mem_cons] at h ⊢
      rcases h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (ih h')
    · simp at h

private theorem mem_dropEndWs_of_mem (cs : List Char) (c : Char)
    (h : c ∈ stripCCommentsAndTrimEnd.dropEndWs cs) : c ∈ cs := by
  induction cs with
  | nil => simp [stripCCommentsAndTrimEnd.dropEndWs] at h
  | cons a rest ih =>
    unfold stripCCommentsAndTrimEnd.dropEndWs at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · exact h

/-- **Theorem 133 (`pthreadMailboxCharsIsPointer` Never Fires on Any Star-Free Line)**:
For **every** line `cs : List Char` containing no `'*'` (such as Emscripten ≥ 7.0.2's embedded
`em_thread_mailbox mailbox;` with arbitrary indentation or comments), `pthreadMailboxCharsIsPointer cs = false`. -/
theorem pthreadMailboxCharsIsPointer_false_of_no_star (cs : List Char) (hNoStar : '*' ∉ cs) :
    pthreadMailboxCharsIsPointer cs = false := by
  unfold pthreadMailboxCharsIsPointer
  dsimp only
  have hNotMem : '*' ∉ stripCCommentsAndTrimEnd cs := by
    intro hmem
    unfold stripCCommentsAndTrimEnd at hmem
    rw [List.mem_reverse] at hmem
    have h1 := mem_dropEndWs_of_mem _ '*' hmem
    rw [List.mem_reverse] at h1
    exact hNoStar (mem_strip_of_mem cs '*' h1)
  have hCont : (stripCCommentsAndTrimEnd cs).contains '*' = false := by
    cases hc : (stripCCommentsAndTrimEnd cs).contains '*' with
    | false => rfl
    | true => exact False.elim (hNotMem (List.mem_of_elem_eq_true hc))
  rw [hCont, Bool.and_false]

/-- **Theorem 134 (`pthreadMailboxLineIsPointer` & `pthreadMailboxIsPointer` Emscripten 7.0.0 vs 7.0.3 Specs)**:
Kernel-verified concrete classification of `pthread_impl.h` lines and full multi-line `struct pthread`
headers: returns `false` on Emscripten 7.0.3's embedded `em_thread_mailbox mailbox;` (even with
`/* * */` comments), `false` on commented pointer lines and unrelated `*_mailbox` pointers, and `true`
on Emscripten 7.0.0's pointer declarations (`em_task_queue* mailbox;`, `struct em_task_queue *mailbox;`). -/
theorem pthreadMailbox_emsdk_specs :
    pthreadMailboxLineIsPointer "\tem_thread_mailbox mailbox;" = false ∧
    pthreadMailboxLineIsPointer "  em_thread_mailbox mailbox; /* * */" = false ∧
    pthreadMailboxLineIsPointer "  // struct em_task_queue* mailbox;" = false ∧
    pthreadMailboxLineIsPointer "  /* struct em_task_queue* mailbox; */" = false ∧
    pthreadMailboxLineIsPointer "  int *my_mailbox;" = false ∧
    pthreadMailboxLineIsPointer "  em_task_queue* mailbox;" = true ∧
    pthreadMailboxLineIsPointer "\tstruct em_task_queue *mailbox;" = true ∧
    pthreadMailboxIsPointer "struct pthread {\n\tvoid* tls_base;\n\tem_thread_mailbox mailbox;\n};\n" = false ∧
    pthreadMailboxIsPointer "struct pthread {\n\tvoid* tls_base;\n\tem_task_queue* mailbox;\n};\n" = true := by
  decide

-- ============================================================================
-- Parallel System Library Compilation (`Process.lean`): Bounds & Determinism
-- ============================================================================

/-- **Theorem 135 (`parsePositiveNat?` Strictly Positive)**:
Whenever `parsePositiveNat? s = some n`, `n` is guaranteed to satisfy `1 ≤ n` (never zero). -/
theorem parsePositiveNat_pos (s : String) (n : Nat) (h : parsePositiveNat? s = some n) :
    1 ≤ n := by
  unfold parsePositiveNat? at h
  cases hm : s.trimAscii.toString.toNat? with
  | none => rw [hm] at h; cases h
  | some k =>
    rw [hm] at h
    by_cases hge : k ≥ 1
    · simp only [hge, ↓reduceIte, Option.some.injEq] at h
      omega
    · simp only [hge, ↓reduceIte] at h
      cases h

/-- **Theorem 136 (`parseEmccCores` Always Positive — Never Deadlocks with 0 Workers)**:
For **every** `EMCC_CORES` env value (unset, `"0"`, malformed, or valid) and **every**
`detectedCores : Nat` (even `0`), `1 ≤ parseEmccCores envVal detectedCores`. -/
theorem parseEmccCores_pos (envVal : Option String) (detected : Nat) :
    1 ≤ parseEmccCores envVal detected := by
  unfold parseEmccCores
  cases envVal with
  | none => exact Nat.le_max_left 1 detected
  | some s =>
    simp only [Option.bind_some]
    cases hp : parsePositiveNat? s with
    | none => exact Nat.le_max_left 1 detected
    | some n => exact parsePositiveNat_pos s n hp

/-- **Theorem 137 (`effectiveWorkerCount` Exact Concurrency Bounds)**:
For **every** `maxJobs` and `numCommands`:
(a) Never spawns more workers than commands (`≤ numCommands`);
(b) Respects any positive concurrency cap (`1 ≤ maxJobs → ≤ maxJobs`);
(c) Always spawns at least 1 worker when commands exist (`1 ≤ numCommands → 1 ≤ ...`);
(d) Spawns 0 workers when there are no commands (`numCommands = 0 → 0`). -/
theorem effectiveWorkerCount_bounds (maxJobs numCommands : Nat) :
    effectiveWorkerCount maxJobs numCommands ≤ numCommands ∧
    (1 ≤ maxJobs → effectiveWorkerCount maxJobs numCommands ≤ maxJobs) ∧
    (1 ≤ numCommands → 1 ≤ effectiveWorkerCount maxJobs numCommands) ∧
    effectiveWorkerCount maxJobs 0 = 0 := by
  unfold effectiveWorkerCount
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **Theorem 138 (`firstJobFailure?` Deterministic Lowest-Index Failure Selection)**:
For **every** array of concurrent worker failures `failures : Array (Nat × α)` in arbitrary
completion order:
(a) `firstJobFailure? failures = none ↔ failures.isEmpty = true`;
(b) Whenever `firstJobFailure? failures = some best`, `best` is an actual recorded failure in
    `failures` whose job index `best.1` is `≤ f.1` for every failure `f` in `failures`. -/
theorem firstJobFailure_spec {α : Type} (failures : Array (Nat × α)) :
    (firstJobFailure? failures = none ↔ failures.isEmpty = true) ∧
    (∀ best, firstJobFailure? failures = some best →
      best ∈ failures.toList ∧ ∀ f ∈ failures.toList, best.1 ≤ f.1) := by
  unfold firstJobFailure?
  rw [← Array.foldl_toList]
  have hgen : ∀ (xs : List (Nat × α)) (init : Option (Nat × α)),
      let res := xs.foldl (fun best cur => match best with | none => some cur | some b => if cur.1 < b.1 then some cur else some b) init
      (res = none ↔ init = none ∧ xs = []) ∧
      (∀ best, res = some best →
        (init = some best ∨ best ∈ xs) ∧
        (∀ b, init = some b → best.1 ≤ b.1) ∧
        (∀ f ∈ xs, best.1 ≤ f.1)) := by
    intro xs
    induction xs with
    | nil =>
      intro init
      refine ⟨by cases init <;> simp, ?_⟩
      intro best h
      simp only [List.foldl_nil] at h
      refine ⟨Or.inl h, fun b hb => by rw [hb] at h; cases h; exact Nat.le_refl _, fun _ hf => nomatch hf⟩
    | cons x rest ih =>
      intro init
      dsimp only [List.foldl_cons]
      have hrec := ih (match init with | none => some x | some b => if x.1 < b.1 then some x else some b)
      constructor
      · constructor
        · intro h
          have ⟨h1, _⟩ := hrec.1.mp h
          cases init with
          | none => cases h1
          | some b =>
            by_cases hlt : x.1 < b.1
            · simp only [hlt, ↓reduceIte] at h1; cases h1
            · simp only [hlt, ↓reduceIte] at h1; cases h1
        · intro ⟨_, hnil⟩; cases hnil
      · intro best hbest
        have ⟨hmem, hleInit, hleRest⟩ := hrec.2 best hbest
        cases init with
        | none =>
          have hleX : best.1 ≤ x.1 := hleInit x rfl
          refine ⟨?_, (fun _ hb => nomatch hb), ?_⟩
          · rcases hmem with h1 | h2
            · cases h1; exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem _ h2)
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hfr
            · exact hleX
            · exact hleRest f hfr
        | some b =>
          dsimp only at hmem hleInit
          by_cases hlt : x.1 < b.1
          · simp only [hlt, ↓reduceIte] at hmem hleInit
            have hleX : best.1 ≤ x.1 := hleInit x rfl
            refine ⟨?_, (fun b' hb' => by cases hb'; exact Nat.le_trans hleX (Nat.le_of_lt hlt)), ?_⟩
            · rcases hmem with h1 | h2
              · cases h1; exact Or.inr List.mem_cons_self
              · exact Or.inr (List.mem_cons_of_mem _ h2)
            · intro f hf
              rcases List.mem_cons.mp hf with rfl | hfr
              · exact hleX
              · exact hleRest f hfr
          · simp only [hlt, ↓reduceIte] at hmem hleInit
            have hleB : best.1 ≤ b.1 := hleInit b rfl
            refine ⟨?_, (fun b' hb' => by cases hb'; exact hleB), ?_⟩
            · rcases hmem with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (List.mem_cons_of_mem _ h2)
            · intro f hf
              rcases List.mem_cons.mp hf with rfl | hfr
              · exact Nat.le_trans hleB (Nat.le_of_not_lt hlt)
              · exact hleRest f hfr
  have h := hgen failures.toList none
  refine ⟨?_, ?_⟩
  · constructor
    · intro hnone
      have ⟨_, hnil⟩ := h.1.mp hnone
      cases failures with | mk l => simp [Array.isEmpty]; exact hnil
    · intro hempty
      apply h.1.mpr
      refine ⟨rfl, ?_⟩
      cases failures with | mk l => simpa [Array.isEmpty] using hempty
  · intro best hbest
    have ⟨hmem, _, hle⟩ := h.2 best hbest
    exact ⟨hmem.resolve_left (by simp), hle⟩

end LeanEmscripten.Proofs
