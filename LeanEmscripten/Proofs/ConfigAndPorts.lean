import LeanEmscripten.FeatureMatrix
import LeanEmscripten.Ports
import LeanEmscripten.SystemLibs

namespace LeanEmscripten.Proofs

open LeanEmscripten

/-!
# Direct Production Proofs for Feature Matrix, Official Ports Catalog DAG & System Library ABI

Every theorem in this module operates **directly on the production data and functions** in
`FeatureMatrix.lean`, `Ports.lean`, and `SystemLibs.lean`:
- Replaces upstream Python's runtime `assert` in `tools/feature_matrix.py:209` with a
  compile-time Lean kernel theorem.
- Kernel-verifies all 29 ports in `Ports.allOfficialPorts`: unique names, HTTPS URLs, valid
  128-hex-char SHA-512 checksums (this invariant caught 2 missing SHA-512 hashes for `icu`
  and `libmodplug`!), closed dependency resolution, and **strict DAG acyclicity** via an
  explicit topological rank function.
- Proves mutual exclusion and ABI flag integrity for `SystemLibs.{mt,eh,sjlj}SuffixAndFlags`.

Zero `sorry`, zero `Lean.ofReduceBool`, standard kernel axioms only.
-/

-- Lawful BEq & Hashable instances for `Feature` (flat 10-constructor enum)
private theorem feature_beq_iff_eq (a b : Feature) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq, instBEqFeature.beq, Feature.ctorIdx]

private instance : LawfulBEq Feature where
  eq_of_beq h := (feature_beq_iff_eq _ _).mp h
  rfl := by intro a; cases a <;> rfl

private instance : LawfulHashable Feature where
  hash_eq a b h := by rw [(feature_beq_iff_eq a b).mp h]

-- ============================================================================
-- Theorem 59: Production `FeatureMatrix` Override & `WASM2JS` Precedence Laws
-- ============================================================================

/-- **Theorem 59a (Disable Override Always Wins)**:
Calling `fm.disable f` guarantees `caniuse` returns `false` regardless of browser versions or
prior `enableOverrides` — safety overrides cannot be bypassed. -/
theorem featureMatrix_disable_wins (fm : FeatureMatrix) (s : SettingsManager) (f : Feature) :
    (fm.disable f).caniuse s f = false := by
  unfold FeatureMatrix.disable FeatureMatrix.caniuse
  simp

/-- **Theorem 59b (Enable Override Soundness)**:
When `f` is not explicitly disabled, `fm.enableOverride f` guarantees `caniuse` returns `true`. -/
theorem featureMatrix_enable_override (fm : FeatureMatrix) (s : SettingsManager) (f : Feature)
    (hnotDis : fm.disableOverrides.contains f = false) :
    (fm.enableOverride f).caniuse s f = true := by
  unfold FeatureMatrix.enableOverride FeatureMatrix.caniuse
  simp [hnotDis]

/-- **Theorem 59c (`WASM2JS` Disables `growableArrayBuffers`)**:
Unless explicitly overridden, enabling `WASM2JS=1` always disables `growableArrayBuffers`. -/
theorem featureMatrix_wasm2js_disables_growable (fm : FeatureMatrix) (s : SettingsManager)
    (hnotDis : fm.disableOverrides.contains .growableArrayBuffers = false)
    (hnotEn : fm.enableOverrides.contains .growableArrayBuffers = false)
    (hw2js : s.getBool "WASM2JS" = true) :
    fm.caniuse s .growableArrayBuffers = false := by
  unfold FeatureMatrix.caniuse
  simp [hnotDis, hnotEn, hw2js]

-- ============================================================================
-- Theorem 60: Production `FeatureMatrix` 4-Platform Version Monotonicity
-- ============================================================================

/-- **Theorem 60 (Production `FeatureMatrix.caniuse` Monotonicity)**:
Raising any combination of `MIN_CHROME_VERSION`, `MIN_FIREFOX_VERSION`, `MIN_SAFARI_VERSION`,
or `MIN_NODE_VERSION` (with `WASM2JS` unchanged) can NEVER disable a previously-supported feature! -/
theorem featureMatrix_version_monotonic (fm : FeatureMatrix) (s1 s2 : SettingsManager) (f : Feature)
    (hw : s2.getBool "WASM2JS" = s1.getBool "WASM2JS")
    (hc : s1.getInt "MIN_CHROME_VERSION" ≤ s2.getInt "MIN_CHROME_VERSION")
    (hf : s1.getInt "MIN_FIREFOX_VERSION" ≤ s2.getInt "MIN_FIREFOX_VERSION")
    (hs : s1.getInt "MIN_SAFARI_VERSION" ≤ s2.getInt "MIN_SAFARI_VERSION")
    (hn : s1.getInt "MIN_NODE_VERSION" ≤ s2.getInt "MIN_NODE_VERSION")
    (h1 : fm.caniuse s1 f = true) :
    fm.caniuse s2 f = true := by
  unfold FeatureMatrix.caniuse at h1 ⊢
  cases hdis : fm.disableOverrides.contains f
  · simp only [hdis, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases hen : fm.enableOverrides.contains f
    · simp only [hen, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      rw [hw]
      cases hg : ((f == .growableArrayBuffers) && s1.getBool "WASM2JS")
      · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
        omega
      · simp [hg] at h1
    · simp
  · simp [hdis] at h1

-- ============================================================================
-- Theorem 61: Compile-Time No-Dead-Feature Proof (Replaces Upstream `assert`)
-- ============================================================================

/-- **Theorem 61a (Zero Dead Features in `Feature.minVersions`)**:
Compile-time kernel proof replacing upstream Emscripten's runtime `assert not always_present`
(`tools/feature_matrix.py:204-209`): EVERY tracked `Feature` requires at least one browser/Node
version strictly newer than `oldestSupported*`! -/
theorem featureMatrix_no_dead_features (f : Feature) :
    ¬ (f.minVersions.chrome ≤ oldestSupportedChrome ∧
       f.minVersions.firefox ≤ oldestSupportedFirefox ∧
       f.minVersions.safari ≤ oldestSupportedSafari ∧
       f.minVersions.node ≤ oldestSupportedNode) := by
  cases f <;> decide

/-- **Theorem 61b (`autoEnableFeatures` Preserves Settings When Disabled)**: -/
theorem featureMatrix_autoEnable_noop (fm : FeatureMatrix) (s : SettingsManager)
    (h : fm.caniuse s .growableArrayBuffers = false) :
    fm.autoEnableFeatures s = s := by
  unfold FeatureMatrix.autoEnableFeatures
  simp [h]

-- ============================================================================
-- Theorem 62: Kernel-Verified Integrity of All 29 Official Ports
-- ============================================================================

/-- Lowercase hexadecimal ASCII character predicate (`[0-9a-f]`). -/
def isLowerHexChar : Char → Bool
  | '0' | '1' | '2' | '3' | '4' | '5' | '6' | '7' | '8' | '9'
  | 'a' | 'b' | 'c' | 'd' | 'e' | 'f' => true
  | _ => false

private theorem check_sha512_len_and_hex (s : String) (cs : List Char)
    (heq : s.toList = cs) (hlen : cs.length = 128) (hhex : cs.all isLowerHexChar = true) :
    s.length = 128 ∧ s.toList.all isLowerHexChar = true := by
  rw [← String.length_toList, heq]
  exact ⟨hlen, hhex⟩

private def listAllDistinct (xs : List String) : Bool :=
  match xs with
  | [] => true
  | x :: rest => !rest.contains x && listAllDistinct rest

private theorem listAllDistinct_implies_nodup :
    ∀ xs : List String, listAllDistinct xs = true → xs.Nodup := by
  intro xs
  induction xs with
  | nil => intro _; exact List.nodup_nil
  | cons x rest ih =>
    intro h
    simp only [listAllDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hnotmem, hrest⟩
    refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
    intro hmem
    have hcont : rest.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hnotmem] at hcont
    contradiction

/-- **Theorem 62a (Exact Port Catalog Size & Unique Names)**:
`Ports.allOfficialPorts` contains all 29 registered ports with pairwise distinct names. -/
theorem ports_count_and_unique_names :
    allOfficialPorts.size = 29 ∧
    (allOfficialPorts.toList.map PortSpec.name).Nodup := by
  constructor
  · rfl
  · exact listAllDistinct_implies_nodup _ (by decide)

private abbrev PortHttpsAndSha512 (p : PortSpec) : Prop :=
  !p.name.isEmpty ∧
  p.url.toList.take 8 = "https://".toList ∧
  p.sha512.length = 128 ∧
  p.sha512.toList.all isLowerHexChar = true

private theorem ports_valid_batch0 :
    ∀ p ∈ allOfficialPorts.toList.take 8, PortHttpsAndSha512 p := by
  intro p hp
  simp only [allOfficialPorts, List.take_succ_cons, List.take_zero,
             List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (dsimp only [PortHttpsAndSha512]
   refine ⟨by simp, by simp only [String.reduceToList, List.take_succ_cons, List.take_zero], ?_⟩
   apply check_sha512_len_and_hex
   · simp only [String.reduceToList]; rfl
   · simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
   · simp only [List.all_cons, isLowerHexChar, ↓Char.isValue, List.all_nil, Bool.and_self])

private theorem ports_valid_batch1 :
    ∀ p ∈ (allOfficialPorts.toList.drop 8).take 8, PortHttpsAndSha512 p := by
  intro p hp
  simp only [allOfficialPorts, List.drop_succ_cons, List.drop_zero,
             List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (dsimp only [PortHttpsAndSha512]
   refine ⟨by simp, by simp only [String.reduceToList, List.take_succ_cons, List.take_zero], ?_⟩
   apply check_sha512_len_and_hex
   · simp only [String.reduceToList]; rfl
   · simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
   · simp only [List.all_cons, isLowerHexChar, ↓Char.isValue, List.all_nil, Bool.and_self])

private theorem ports_valid_batch2 :
    ∀ p ∈ (allOfficialPorts.toList.drop 16).take 8, PortHttpsAndSha512 p := by
  intro p hp
  simp only [allOfficialPorts, List.drop_succ_cons, List.drop_zero,
             List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (dsimp only [PortHttpsAndSha512]
   refine ⟨by simp, by simp only [String.reduceToList, List.take_succ_cons, List.take_zero], ?_⟩
   apply check_sha512_len_and_hex
   · simp only [String.reduceToList]; rfl
   · simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
   · simp only [List.all_cons, isLowerHexChar, ↓Char.isValue, List.all_nil, Bool.and_self])

private theorem ports_valid_batch3 :
    ∀ p ∈ allOfficialPorts.toList.drop 24, PortHttpsAndSha512 p := by
  intro p hp
  simp only [allOfficialPorts, List.drop_succ_cons, List.drop_zero,
             List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
  (dsimp only [PortHttpsAndSha512]
   refine ⟨by simp, by simp only [String.reduceToList, List.take_succ_cons, List.take_zero], ?_⟩
   apply check_sha512_len_and_hex
   · simp only [String.reduceToList]; rfl
   · simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
   · simp only [List.all_cons, isLowerHexChar, ↓Char.isValue, List.all_nil, Bool.and_self])

/-- **Theorem 62b (Every Port Uses HTTPS & Valid 128-Hex-Char SHA-512 Checksum)**:
Compile-time kernel proof over ALL 29 production `PortSpec`s in `Ports.allOfficialPorts`.
(Writing this proof directly caught missing SHA-512 checksums on `icu` and `libmodplug`!) -/
theorem ports_all_valid_https_and_sha512 :
    ∀ p ∈ allOfficialPorts.toList,
      !p.name.isEmpty ∧
      p.url.toList.take 8 = "https://".toList ∧
      p.sha512.length = 128 ∧
      p.sha512.toList.all isLowerHexChar = true := by
  intro p hp
  have hsplit1 : allOfficialPorts.toList = allOfficialPorts.toList.take 8 ++ allOfficialPorts.toList.drop 8 :=
    (List.take_append_drop 8 _).symm
  rw [hsplit1, List.mem_append] at hp
  rcases hp with h0 | hp1
  · exact ports_valid_batch0 p h0
  · have hsplit2 : allOfficialPorts.toList.drop 8 =
        (allOfficialPorts.toList.drop 8).take 8 ++ allOfficialPorts.toList.drop 16 := by
      have := (List.take_append_drop 8 (allOfficialPorts.toList.drop 8)).symm
      simpa [List.drop_drop] using this
    rw [hsplit2, List.mem_append] at hp1
    rcases hp1 with h1 | hp2
    · exact ports_valid_batch1 p h1
    · have hsplit3 : allOfficialPorts.toList.drop 16 =
          (allOfficialPorts.toList.drop 16).take 8 ++ allOfficialPorts.toList.drop 24 := by
        have := (List.take_append_drop 8 (allOfficialPorts.toList.drop 16)).symm
        simpa [List.drop_drop] using this
      rw [hsplit3, List.mem_append] at hp2
      rcases hp2 with h2 | h3
      · exact ports_valid_batch2 p h2
      · exact ports_valid_batch3 p h3

-- ============================================================================
-- Theorem 63: Official Ports Dependency Closure
-- ============================================================================

private def officialPortNames : List String :=
  allOfficialPorts.toList.map PortSpec.name

private def allDepsRegistered : Bool :=
  allOfficialPorts.toList.all fun p =>
    p.deps.toList.all fun d => officialPortNames.contains d

/-- **Theorem 63 (All Port Dependencies Resolve to Registered Ports)**:
No port in `Ports.allOfficialPorts` can ever reference a misspelled or unregistered dependency! -/
theorem ports_deps_closed :
    ∀ p ∈ allOfficialPorts.toList, ∀ d ∈ p.deps.toList, d ∈ officialPortNames := by
  have hall : allDepsRegistered = true := by decide
  intro p hp d hd
  have hp' := List.all_eq_true.mp hall p hp
  have hd' := List.all_eq_true.mp hp' d hd
  exact List.contains_iff_mem.mp hd'

-- ============================================================================
-- Theorem 64: Strict Acyclicity (DAG) of Official Ports Dependency Graph
-- ============================================================================

/-- Explicit topological level assignment for the 29-port dependency DAG. -/
def portTopoRank (name : String) : Nat :=
  match name with
  | "libpng" | "vorbis" | "freetype" | "sdl2_net" | "sdl2_gfx" => 1
  | "harfbuzz" | "sdl2_image" | "sdl2_mixer" | "cocos2d" => 2
  | "sdl2_ttf" | "sdl3_ttf" => 3
  | _ => 0

private def allDepsStrictlyLowerRank : Bool :=
  allOfficialPorts.toList.all fun p =>
    p.deps.toList.all fun d => portTopoRank d < portTopoRank p.name

/-- **Theorem 64a (Strict Topological Ordering of `Ports.allOfficialPorts`)**:
Every dependency edge `p → d` strictly decreases `portTopoRank`: `portTopoRank d < portTopoRank p.name`.
This mathematically proves the port dependency graph is a **finite DAG** with ZERO cycles! -/
theorem ports_deps_strict_topo_order :
    ∀ p ∈ allOfficialPorts.toList, ∀ d ∈ p.deps.toList,
      portTopoRank d < portTopoRank p.name := by
  have hall : allDepsStrictlyLowerRank = true := by decide
  intro p hp d hd
  have hp' := List.all_eq_true.mp hall p hp
  have hd' := List.all_eq_true.mp hp' d hd
  exact of_decide_eq_true hd'

/-- Direct edge in the official ports dependency graph (`a` depends on `b`). -/
def PortDependsOn (a b : String) : Prop :=
  ∃ p ∈ allOfficialPorts.toList, p.name = a ∧ b ∈ p.deps.toList

/-- Transitive closure of port dependencies (`a` transitively depends on `b`). -/
inductive PortTransDep : String → String → Prop where
  | direct {a b : String} : PortDependsOn a b → PortTransDep a b
  | trans {a b c : String} : PortDependsOn a b → PortTransDep b c → PortTransDep a c

private theorem portTransDep_rank_lt {a b : String} (h : PortTransDep a b) :
    portTopoRank b < portTopoRank a := by
  induction h with
  | direct h1 =>
    rcases h1 with ⟨p, hp, rfl, hd⟩
    exact ports_deps_strict_topo_order p hp _ hd
  | trans h1 _ ih =>
    rcases h1 with ⟨p, hp, rfl, hd⟩
    have hlt := ports_deps_strict_topo_order p hp _ hd
    omega

/-- **Theorem 64b (Global Non-Existence of Any Dependency Cycle of Any Length)**:
No port `a` can ever transitively depend on itself (`¬ PortTransDep a a`).
Therefore topological port building ALWAYS terminates without cycles! -/
theorem ports_no_dependency_cycle (a : String) : ¬ PortTransDep a a := by
  intro hcyc
  have hlt := portTransDep_rank_lt hcyc
  omega

-- ============================================================================
-- Theorem 65: Production `SystemLibs` ABI Flag & Suffix Mutual Exclusion
-- ============================================================================

/-- **Theorem 65a (`mtSuffixAndFlags` ABI Mutual Exclusion)**:
Every `SettingsManager` maps to one of 3 disjoint threading ABIs (`"-mt"`, `"-ww"`, `""`):
- `PTHREADS=1` ⇒ suffix `"-mt"` and includes `"-pthread"` + `"-D__EMSCRIPTEN_SHARED_MEMORY__=1"`
- `PTHREADS=0, SHARED_MEMORY=1` ⇒ suffix `"-ww"` and includes `"-matomics"` + `"-D__EMSCRIPTEN_WASM_WORKERS__=1"`
- `PTHREADS=0, SHARED_MEMORY=0` ⇒ suffix `""` and includes `"-mthread-model"` + `"single"` -/
theorem syslibs_mt_abi_sound (s : SettingsManager) :
    (s.getBool "PTHREADS" = true →
      (mtSuffixAndFlags s).1 = "-mt" ∧
      "-pthread" ∈ (mtSuffixAndFlags s).2.toList ∧
      "-D__EMSCRIPTEN_SHARED_MEMORY__=1" ∈ (mtSuffixAndFlags s).2.toList) ∧
    (s.getBool "PTHREADS" = false → s.getBool "SHARED_MEMORY" = true →
      (mtSuffixAndFlags s).1 = "-ww" ∧
      "-matomics" ∈ (mtSuffixAndFlags s).2.toList ∧
      "-D__EMSCRIPTEN_WASM_WORKERS__=1" ∈ (mtSuffixAndFlags s).2.toList) ∧
    (s.getBool "PTHREADS" = false → s.getBool "SHARED_MEMORY" = false →
      (mtSuffixAndFlags s).1 = "" ∧
      "-mthread-model" ∈ (mtSuffixAndFlags s).2.toList ∧
      "single" ∈ (mtSuffixAndFlags s).2.toList) := by
  unfold mtSuffixAndFlags
  refine ⟨?_, ?_, ?_⟩
  · intro hp; simp [hp]
  · intro hp hs; simp [hp, hs]
  · intro hp hs; simp [hp, hs]

/-- **Theorem 65b (`ehSuffixAndFlags` Exception ABI Partition)**:
Every `SettingsManager` maps cleanly to one of 4 mutually exclusive EH modes, and Wasm EH
always emits `"-fwasm-exceptions"` while disabled EH always emits `"-fno-exceptions"`. -/
theorem syslibs_eh_abi_sound (s : SettingsManager) :
    (s.getBool "WASM_EXCEPTIONS" = true →
      "-fwasm-exceptions" ∈ (ehSuffixAndFlags s).2.toList ∧
      ((ehSuffixAndFlags s).1 = "-legacyexcept" ∨ (ehSuffixAndFlags s).1 = "-wasmexcept")) ∧
    (s.getBool "WASM_EXCEPTIONS" = false → s.getInt "DISABLE_EXCEPTION_CATCHING" = 1 →
      (ehSuffixAndFlags s).1 = "-noexcept" ∧ "-fno-exceptions" ∈ (ehSuffixAndFlags s).2.toList) ∧
    (s.getBool "WASM_EXCEPTIONS" = false → s.getInt "DISABLE_EXCEPTION_CATCHING" ≠ 1 →
      (ehSuffixAndFlags s).1 = "" ∧ "-femscripten-exceptions" ∈ (ehSuffixAndFlags s).2.toList) := by
  unfold ehSuffixAndFlags
  refine ⟨?_, ?_, ?_⟩
  · intro hw
    cases s.getBool "WASM_LEGACY_EXCEPTIONS" <;> simp [hw]
  · intro hw hd; simp [hw, hd]
  · intro hw hd
    have hne : (s.getInt "DISABLE_EXCEPTION_CATCHING" == 1) = false := beq_false_of_ne hd
    simp [hw, hne]

/-- **Theorem 65c (`sjljSuffixAndFlags` Longjmp ABI Partition)**:
Wasm SjLj always sets `"-D__WASM_SJLJ__"` and chooses `-legacysjlj` vs `-wasmsjlj` cleanly;
Emscripten SjLj always passes `"-enable-emscripten-sjlj"`. -/
theorem syslibs_sjlj_abi_sound (s : SettingsManager) :
    (s.getStr "SUPPORT_LONGJMP" = "wasm" →
      "-D__WASM_SJLJ__" ∈ (sjljSuffixAndFlags s).2.toList ∧
      ((sjljSuffixAndFlags s).1 = "-legacysjlj" ∨ (sjljSuffixAndFlags s).1 = "-wasmsjlj")) ∧
    (s.getStr "SUPPORT_LONGJMP" ≠ "wasm" →
      (sjljSuffixAndFlags s).1 = "" ∧ "-enable-emscripten-sjlj" ∈ (sjljSuffixAndFlags s).2.toList) := by
  unfold sjljSuffixAndFlags
  constructor
  · intro hw
    cases s.getBool "WASM_LEGACY_EXCEPTIONS" <;> simp [hw]
  · intro hne
    have hf : (s.getStr "SUPPORT_LONGJMP" == "wasm") = false := beq_false_of_ne hne
    simp [hf]

end LeanEmscripten.Proofs
