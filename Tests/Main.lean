import LeanEmscripten

open LeanEmscripten
open LeanEmscripten.Encoding

structure TestRunner where
  passed : IO.Ref Nat
  failed : IO.Ref Nat

def TestRunner.check (r : TestRunner) (name : String) (cond : Bool) (detail : String := "") : IO Unit := do
  if cond then
    r.passed.modify (· + 1)
  else
    r.failed.modify (· + 1)
    IO.eprintln (s!"FAIL: {name}" ++ (if detail.isEmpty then "" else s!" ({detail})"))

def TestRunner.checkEq [BEq α] [ToString α] (r : TestRunner) (name : String) (actual expected : α) : IO Unit :=
  r.check name (actual == expected) s!"expected={expected}, actual={actual}"

def testEncodings (r : TestRunner) : IO Unit := do
  -- Unsigned LEB128
  for n in [0, 1, 63, 64, 127, 128, 129, 255, 16383, 16384, 624485, 0xffffffff, 0x123456789abcdef] do
    let enc := encodeUleb n
    r.check s!"uleb roundtrip {n}" (decodeUleb enc 0 == some (n, enc.size))
    r.check s!"uleb list roundtrip {n}" (decodeUlebList (encodeUlebList n) == some (n, []))
  -- Known Wasm spec vector: 624485 -> [0xE5, 0x8E, 0x26]
  r.checkEq "uleb 624485 bytes" (toHex (encodeUleb 624485)) "e58e26"

  -- Signed LEB128
  for z in ([0, 1, -1, 63, 64, -64, -65, 127, 128, -128, -129, -123456, 123456, -2147483648, 2147483647] : List Int) do
    let enc := encodeSleb z
    r.check s!"sleb roundtrip {z}" (decodeSleb enc 0 == some (z, enc.size))
    r.check s!"sleb list roundtrip {z}" (decodeSlebList (encodeSlebList z) == some (z, []))
  -- Known Wasm spec vector: -123456 -> [0xC0, 0xBB, 0x78]
  r.checkEq "sleb -123456 bytes" (toHex (encodeSleb (-123456))) "c0bb78"

  -- Base64
  r.checkEq "base64 empty" (base64Encode ByteArray.empty) ""
  r.checkEq "base64 f" (base64Encode "f".toUTF8) "Zg=="
  r.checkEq "base64 fo" (base64Encode "fo".toUTF8) "Zm8="
  r.checkEq "base64 foo" (base64Encode "foo".toUTF8) "Zm9v"
  r.checkEq "base64 foobar" (base64Encode "foobar".toUTF8) "Zm9vYmFy"
  r.check "base64 decode roundtrip" (base64Decode "Zm9vYmFy" == some "foobar".toUTF8)

  -- Base64-VLQ
  for z in ([0, 1, -1, 15, -15, 16, -16, 1234, -1234, 1000000, -1000000] : List Int) do
    r.check s!"vlq roundtrip {z}" (decodeVlqInt (encodeVlqInt z) == some z)
  r.checkEq "vlq segment AAAA" (encodeVlqSegment [0, 0, 0, 0]) "AAAA"
  r.check "vlq decode SAAQ" (decodeVlqSegment "SAAQ" == some [9, 0, 0, 8])

  -- NIST FIPS 180-4 Hash test vectors
  r.checkEq "sha1 empty" (sha1String "") "da39a3ee5e6b4b0d3255bfef95601890afd80709"
  r.checkEq "sha1 abc" (sha1String "abc") "a9993e364706816aba3e25717850c26c9cd0d89d"
  r.checkEq "sha1 448-bit" (sha1String "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
    "84983e441c3bd26ebaae4aa1f95129e5e54670f1"

  r.checkEq "sha256 empty" (sha256String "") "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  r.checkEq "sha256 abc" (sha256String "abc") "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  r.checkEq "sha256 448-bit" (sha256String "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

  r.checkEq "sha512 empty" (sha512String "")
    "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
  r.checkEq "sha512 abc" (sha512String "abc")
    "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"

  -- LZ4 block & package compression
  let sample := (String.intercalate " " (List.replicate 80 "emscripten-lean-wasm-test-payload")).toUTF8
  let comp := lz4CompressBlock sample
  r.check "lz4 shrinks repetitive data" (comp.size < sample.size)
  r.check "lz4 decompress roundtrip" (lz4DecompressBlock comp == some sample)
  let pkg := lz4CompressPackage sample
  r.check "lz4 package has compressed chunks" (pkg.offsets.size >= 1 && pkg.cachedOffset < sample.size)

def testUtilsAndConfig (r : TestRunner) : IO Unit := do
  r.checkEq "alignMemory 0" (alignMemory 0 16) 0
  r.checkEq "alignMemory 1" (alignMemory 1 16) 16
  r.checkEq "alignMemory 16" (alignMemory 16 16) 16
  r.checkEq "alignMemory 17" (alignMemory 17 16) 32
  r.checkEq "expandByteSizeSuffixes 16MB" (expandByteSizeSuffixes "16MB") "16777216"
  r.checkEq "expandByteSizeSuffixes 64kb" (expandByteSizeSuffixes "64kb") "65536"
  r.checkEq "asmjsMangle main" (asmjsMangle "main") "_main"
  r.checkEq "asmjsMangle $FS" (asmjsMangle "$FS") "FS"
  r.check "globMatch" (globMatch "lib*-mt.a" "libc-mt.a" && !globMatch "lib*-mt.a" "libc.a")
  match shlexSplit "emcc -O2 \"hello world.c\" -s 'FOO=bar baz'" with
  | .ok toks => r.checkEq "shlexSplit count" toks.size 5
  | .error e => r.check "shlexSplit" false e

  -- Config load against installed emsdk
  let cfg ← Config.load
  r.check "config llvmRoot clang exists" (← isRegularFile (cfg.clangTool false))
  r.check "config binaryen wasm-opt exists" (← isRegularFile (cfg.binaryenTool "wasm-opt"))
  r.check "config emscriptenRoot src exists" (← (cfg.pathFromRoot "src").pathExists)

def testSettingsAndCmdline (r : TestRunner) : IO Unit := do
  let cfg ← Config.load
  let diag ← DiagnosticsState.init "emcc"
  let sm ← SettingsManager.load cfg.emscriptenRoot
  r.checkEq "public settings count" sm.publicKeys.size 227
  r.checkEq "internal settings count" sm.internalKeys.size 76
  r.checkEq "legacy settings count" sm.legacyKeys.size 85
  r.checkEq "STACK_SIZE default 64*1024" (sm.getInt "STACK_SIZE") 65536
  r.checkEq "MEMORY_GROWTH_GEOMETRIC_CAP default 96MB" (sm.getInt "MEMORY_GROWTH_GEOMETRIC_CAP") (96 * 1024 * 1024)
  r.check "WASM default truthy" (sm.getBool "WASM")
  r.checkEq "EXPORTED_FUNCTIONS default empty" (sm.getList "EXPORTED_FUNCTIONS").size 0
  r.check "INCOMING_MODULE_JS_API non-empty" ((sm.getList "INCOMING_MODULE_JS_API").size > 10)

  -- Cmdline parsing: -O3, -gsource-map, -s, -jsD, --oformat, -pthread, -fwasm-exceptions
  let rawArgs : Array String := #[
    "-O3", "-gsource-map", "-pthread", "-fwasm-exceptions",
    "-sINITIAL_MEMORY=32MB", "-sNO_EXIT_RUNTIME=0", "-sEXPORTED_FUNCTIONS=_main,_add",
    "-s", "MODULARIZE=1", "-jsDMY_CUSTOM=hello",
    "--preload-file", "assets@/data", "--oformat=mjs", "-o", "out.mjs", "main.cpp"
  ]
  let parsed ← parseArguments cfg diag {} sm rawArgs
  r.checkEq "OPT_LEVEL -O3" (parsed.settings.getInt "OPT_LEVEL") 3
  r.checkEq "GENERATE_SOURCE_MAP" (parsed.settings.getInt "GENERATE_SOURCE_MAP") 1
  r.check "PTHREADS set" (parsed.settings.getBool "PTHREADS")
  r.check "SHARED_MEMORY set" (parsed.settings.getBool "SHARED_MEMORY")
  r.check "WASM_EXCEPTIONS set" (parsed.settings.getBool "WASM_EXCEPTIONS")
  r.checkEq "INITIAL_MEMORY 32MB" (parsed.settings.getInt "INITIAL_MEMORY") (32 * 1024 * 1024)
  r.check "NO_EXIT_RUNTIME=0 flips EXIT_RUNTIME=1" (parsed.settings.getBool "EXIT_RUNTIME")
  r.checkEq "EXPORTED_FUNCTIONS parsed" (parsed.settings.getList "EXPORTED_FUNCTIONS").size 2
  r.check "MODULARIZE set" (parsed.settings.getBool "MODULARIZE")
  r.checkEq "jsD custom setting" (parsed.settings.getStr "MY_CUSTOM") "hello"
  r.check "oformat mjs" (parsed.options.oformat == some .mjs)
  r.check "outputFile out.mjs" (parsed.options.outputFile == some "out.mjs")
  r.checkEq "preloadFiles count" parsed.options.preloadFiles.size 1
  r.checkEq "inputFiles count" parsed.options.inputFiles.size 1

  -- FeatureMatrix checks
  let (fm', sm') ← parsed.fm.applyMinBrowserVersions parsed.settings parsed.diag
  r.check "feature matrix bumped chrome for wasm legacy exceptions" (sm'.getInt "MIN_CHROME_VERSION" >= 95)
  r.check "caniuse wasmLegacyExceptions" (fm'.caniuse sm' .wasmLegacyExceptions)

  -- Delta externalDict only contains changed keys
  let extJson := parsed.settings.externalDict
  match extJson.getObjVal? "INITIAL_MEMORY" with
  | .ok v => r.checkEq "externalDict INITIAL_MEMORY" v.compress (toString (32 * 1024 * 1024))
  | .error e => r.check "externalDict has INITIAL_MEMORY" false e

def main : IO UInt32 := do
  let r : TestRunner := { passed := ← IO.mkRef 0, failed := ← IO.mkRef 0 }
  testEncodings r
  testUtilsAndConfig r
  testSettingsAndCmdline r
  let p ← r.passed.get
  let f ← r.failed.get
  IO.println s!"LeanEmscripten tests: {p} passed, {f} failed"
  return if f == 0 then 0 else 1
