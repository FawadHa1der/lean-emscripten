import Std.Data.HashSet
import LeanEmscripten.Settings
import LeanEmscripten.Diagnostics

namespace LeanEmscripten

/-- Sentinel representing an unsupported browser/runtime version (`0x7FFFFFFF`). -/
def targetNotSupported : Int := 0x7FFFFFFF

def oldestSupportedChrome  : Int := 85
def oldestSupportedFirefox : Int := 79
def oldestSupportedSafari  : Int := 150000
def oldestSupportedNode    : Int := 180300

/-- WebAssembly / Web platform features tracked by Emscripten's browser feature matrix. -/
inductive Feature where
  | memory64
  | workerEs6Modules
  | offscreenCanvasSupport
  | wasmLegacyExceptions
  | wasmExceptions
  | webgl2
  | webgpu
  | growableArrayBuffers
  | extendedConst
  | jspi
  deriving BEq, Hashable, Repr, Inhabited

/-- Minimum supported versions per platform for each feature (exact upstream 7.0.3 matrix). -/
structure FeatureVersions where
  chrome  : Int
  firefox : Int
  safari  : Int
  node    : Int
  deriving Repr, Inhabited

def Feature.minVersions : Feature → FeatureVersions
  | .memory64               => { chrome := 133, firefox := 134, safari := targetNotSupported, node := 240000 }
  | .webgl2                 => { chrome := 56,  firefox := 51,  safari := 150000, node := targetNotSupported }
  | .webgpu                 => { chrome := 113, firefox := 141, safari := 260000, node := targetNotSupported }
  | .workerEs6Modules       => { chrome := 80,  firefox := 114, safari := 150000, node := 0 }
  | .offscreenCanvasSupport => { chrome := 69,  firefox := 105, safari := 170000, node := 0 }
  | .wasmLegacyExceptions   => { chrome := 95,  firefox := 100, safari := 150200, node := 170000 }
  | .wasmExceptions         => { chrome := 137, firefox := 131, safari := 180400, node := 241500 }
  | .growableArrayBuffers   => { chrome := 144, firefox := 145, safari := 260200, node := 260000 }
  | .extendedConst          => { chrome := 114, firefox := 112, safari := 170400, node := 210000 }
  | .jspi                   => { chrome := 137, firefox := 153, safari := 270000, node := 240000 }

/-- Feature matrix override state (mirrors `tools/feature_matrix.py`). -/
structure FeatureMatrix where
  disableOverrides : Std.HashSet Feature := {}
  enableOverrides  : Std.HashSet Feature := {}
  deriving Inhabited

def FeatureMatrix.disable (fm : FeatureMatrix) (f : Feature) : FeatureMatrix :=
  { fm with disableOverrides := fm.disableOverrides.insert f }

def FeatureMatrix.enableOverride (fm : FeatureMatrix) (f : Feature) : FeatureMatrix :=
  { fm with enableOverrides := fm.enableOverrides.insert f }

/-- Determine whether `feature` is supported across all targeted browser/Node versions. -/
def FeatureMatrix.caniuse (fm : FeatureMatrix) (s : SettingsManager) (f : Feature) : Bool :=
  if fm.disableOverrides.contains f then false
  else if fm.enableOverrides.contains f then true
  else if f == .growableArrayBuffers && s.getBool "WASM2JS" then false
  else
    let v := f.minVersions
    s.getInt "MIN_CHROME_VERSION" >= v.chrome &&
    s.getInt "MIN_FIREFOX_VERSION" >= v.firefox &&
    s.getInt "MIN_SAFARI_VERSION" >= v.safari &&
    s.getInt "MIN_NODE_VERSION" >= v.node

/-- Bump minimum browser versions to accommodate `feature`, warning if user requested older versions. -/
def FeatureMatrix.enableFeature (fm : FeatureMatrix) (s : SettingsManager) (diag : DiagnosticsState)
    (f : Feature) (reason : String) (override : Bool := false) : IO (FeatureMatrix × SettingsManager) := do
  let fm' := if override then fm.enableOverride f else fm
  let v := f.minVersions
  let checks : Array (String × Int) := #[
    ("MIN_CHROME_VERSION", v.chrome),
    ("MIN_FIREFOX_VERSION", v.firefox),
    ("MIN_SAFARI_VERSION", v.safari),
    ("MIN_NODE_VERSION", v.node)
  ]
  let mut st := s
  for (settingName, minVer) in checks do
    if st.getInt settingName < minVer then
      if let some userVal := st.userSettings.get? settingName then
        diag.warn "compatibility"
          s!"{settingName}={userVal} is not compatible with {reason} ({settingName}={minVer} or above required)"
      else
        st := st.setRaw settingName (.int minVer)
  return (fm', st)

/-- Update minimum browser version defaults based on enabled features (mirrors `apply_min_browser_versions`). -/
def FeatureMatrix.applyMinBrowserVersions (fm : FeatureMatrix) (s : SettingsManager) (diag : DiagnosticsState)
    : IO (FeatureMatrix × SettingsManager) := do
  let mut curFm := fm
  let mut st := s
  if st.getInt "MEMORY64" == 1 then
    (curFm, st) ← curFm.enableFeature st diag .memory64 "MEMORY64"
  if st.getInt "ASYNCIFY" == 2 then
    (curFm, st) ← curFm.enableFeature st diag .jspi "JSPI"
  if st.getBool "EXPORT_ES6" && st.getBool "PTHREADS" then
    (curFm, st) ← curFm.enableFeature st diag .workerEs6Modules "EXPORT_ES6 with -pthread"
  if st.getBool "EXPORT_ES6" && st.getBool "WASM_WORKERS" then
    (curFm, st) ← curFm.enableFeature st diag .workerEs6Modules "EXPORT_ES6 with -sWASM_WORKERS"
  if st.getBool "OFFSCREENCANVAS_SUPPORT" then
    (curFm, st) ← curFm.enableFeature st diag .offscreenCanvasSupport "OFFSCREENCANVAS_SUPPORT"
  if st.getBool "WASM_EXCEPTIONS" || st.getStr "SUPPORT_LONGJMP" == "wasm" then
    if st.getBool "WASM_LEGACY_EXCEPTIONS" then
      (curFm, st) ← curFm.enableFeature st diag .wasmLegacyExceptions
        "Wasm Legacy exceptions (-fwasm-exceptions with -sWASM_LEGACY_EXCEPTIONS=1)"
    else
      (curFm, st) ← curFm.enableFeature st diag .wasmExceptions
        "Wasm exceptions (-fwasm-exceptions with -sWASM_LEGACY_EXCEPTIONS=0)"
  if st.getInt "GROWABLE_ARRAYBUFFERS" == 2 then
    (curFm, st) ← curFm.enableFeature st diag .growableArrayBuffers "GrowableSharedArrayBuffer"
  return (curFm, st)

/-- Enable settings automatically based on browser feature availability (`auto_enable_features`). -/
def FeatureMatrix.autoEnableFeatures (fm : FeatureMatrix) (s : SettingsManager) : SettingsManager :=
  if fm.caniuse s .growableArrayBuffers then
    s.defaultSetting "GROWABLE_ARRAYBUFFERS" (.int 2)
  else
    s

end LeanEmscripten
