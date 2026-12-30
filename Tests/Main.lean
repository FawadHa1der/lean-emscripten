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

def validateWasmBytes (bytes : ByteArray) : IO Bool := do
  let tmp ← IO.FS.createTempDir
  try
    let p := tmp / "check.wasm"
    IO.FS.writeBinFile p bytes
    let out ← IO.Process.output { cmd := "wasm-validate", args := #[p.toString] }
    return out.exitCode == 0
  finally
    removeRecursive tmp

def testWasmEngine (r : TestRunner) : IO Unit := do
  -- 1. Build a rich hand-crafted Wasm module with i64 export, dead function, constant folding, ctor, and table
  let mod0 : Wasm.WasmModule := {
    types := #[
      { params := #[.i32, .i32], results := #[.i32] },  -- 0: (i32, i32) -> i32
      { params := #[.i64, .i64], results := #[.i64] },  -- 1: (i64, i64) -> i64
      { params := #[], results := #[] }                 -- 2: () -> ()
    ]
    funcTypes := #[0, 1, 2, 0]
    tables := #[{ elemType := .funcref, limits := { flags := 0, initial := 2 } }]
    memories := #[{ flags := 0, initial := 1 }]
    globals := #[
      { valType := .i32, mutable := true, init := #[.i32Const 1024, .simple 0x0b] },
      { valType := .i32, mutable := true, init := #[.i32Const 999, .simple 0x0b] } -- dead global
    ]
    exports := #[
      { name := "memory", kind := .memory, index := 0 },
      { name := "add32", kind := .func, index := 0 },
      { name := "add64", kind := .func, index := 1 },
      { name := "__wasm_call_ctors", kind := .func, index := 2 },
      { name := "dead_fn", kind := .func, index := 3 }
    ]
    elements := #[.activeFuncs #[.i32Const 1, .simple 0x0b] #[0, 1]]
    codes := #[
      -- 0: add32(a, b) = (a + b) + (3 + 4) + nop
      { locals := #[], instrs := #[.localGet 0, .localGet 1, .simple 0x6a, .simple 0x01, .i32Const 3, .i32Const 4, .simple 0x6a, .simple 0x6a, .simple 0x0b] },
      -- 1: add64(a, b) = a + b
      { locals := #[], instrs := #[.localGet 0, .localGet 1, .simple 0x7c, .simple 0x0b] },
      -- 2: __wasm_call_ctors: stores 42 at addr 16 and sets global 0 to 2048
      { locals := #[], instrs := #[.i32Const 16, .i32Const 42, .memOp 0x36 { align := 2, offset := 0 }, .i32Const 2048, .globalSet 0, .simple 0x0b] },
      -- 3: dead_fn
      { locals := #[], instrs := #[.globalGet 1, .simple 0x0b] }
    ]
    datas := #[{ flags := 0, memIdx := 0, offsetExpr := some #[.i32Const 0, .simple 0x0b], data := ByteArray.mk #[0, 0, 1, 2, 0, 0] }]
  }

  let enc0 := Wasm.encodeModule mod0
  r.check "wasm encode valid (wasm-validate)" (← validateWasmBytes enc0)

  -- Round-trip parse -> encode
  match Wasm.parseModule enc0 with
  | .error e => r.check "wasm parseModule roundtrip" false e
  | .ok parsed =>
    r.checkEq "parsed types count" parsed.types.size 3
    r.checkEq "parsed exports count" parsed.exports.size 5
    r.check "wasm re-encode valid" (← validateWasmBytes (Wasm.encodeModule parsed))

    -- 2. Test Finalize (i64 legalization + dynCalls + sourceMappingURL)
    let fin := Wasm.finalizeWasmModule parsed {
      bigint := false, dyncallsAll := true, sourceMapUrl := some "test.wasm.map"
    }
    r.check "wasm finalize valid" (← validateWasmBytes (Wasm.encodeModule fin))
    r.check "finalize added dynCall_jjj" ((fin.getExport? "dynCall_jjj").isSome)
    r.check "finalize attached sourceMappingURL" (Wasm.parseSourceMappingURL fin == some "test.wasm.map")
    match fin.getExport? "add64" with
    | some e =>
      match fin.getFunctionType? e.index with
      | some ft => r.checkEq "legalized add64 takes 4 i32s" ft.params.size 4
      | none => r.check "legalized add64 type" false
    | none => r.check "add64 export" false

    -- 3. Test MetaDCE (keep only add32, prune dead_fn and dead global)
    let dceGraph : Array Wasm.DceGraphNode := #[
      { name := "root_add32", root := true, reaches := #["exp_add32"] },
      { name := "exp_add32", «export» := some "add32" },
      { name := "exp_dead", «export» := some "dead_fn" }
    ]
    let dceRes := Wasm.runMetaDce parsed dceGraph
    r.check "metadce output valid" (← validateWasmBytes (Wasm.encodeModule dceRes.wasmModule))
    r.check "metadce reported exp_dead unused" (dceRes.unusedNodes.contains "exp_dead")
    r.check "metadce pruned dead_fn export" ((dceRes.wasmModule.getExport? "dead_fn").isNone)
    r.check "metadce reduced func count" (dceRes.wasmModule.codes.size < parsed.codes.size)

    -- 4. Test Optimize (constant fold 3+4 -> 7, zero-filled memory trim, minify imports/exports)
    let (optMod, minMap) := Wasm.optimizeWasmModule parsed {
      optLevel := 2, zeroFilledMemory := true, minifyExports := true
    }
    r.check "wasm-opt output valid" (← validateWasmBytes (Wasm.encodeModule optMod))
    r.check "wasm-opt folded 3+4=7" (optMod.codes[0]!.instrs.any fun ins => match ins with | .i32Const 7 => true | _ => false)
    r.checkEq "zero-filled-memory trimmed data len" optMod.datas[0]!.data.size 2
    r.checkEq "minifyExports renamed 5 exports" minMap.exports.size 5

    -- 5. Test Asyncify pass
    let (asyncMod, _) := Wasm.optimizeWasmModule parsed { asyncify := true }
    r.check "asyncify output valid" (← validateWasmBytes (Wasm.encodeModule asyncMod))
    r.check "asyncify exported start_unwind" ((asyncMod.getExport? "asyncify_start_unwind").isSome)

    -- 6. Test CtorEval pass
    let ctorRes := Wasm.evalCtors parsed #["__wasm_call_ctors"]
    r.check "ctor-eval output valid" (← validateWasmBytes (Wasm.encodeModule ctorRes.wasmModule))
    r.check "ctor-eval succeeded on __wasm_call_ctors" (ctorRes.succeededCtors.contains "__wasm_call_ctors")
    r.check "ctor-eval updated global 0 to 2048" (Wasm.evalConstExpr ctorRes.wasmModule.globals[0]!.init == some 2048)

    -- 7. Test Split --instrument
    let splitMod := Wasm.instrumentForSplit parsed
    r.check "wasm-split --instrument valid" (← validateWasmBytes (Wasm.encodeModule splitMod))
    r.check "wasm-split exported __write_profile" ((splitMod.getExport? "__write_profile").isSome)

    -- 8b. Stage A: i64 constant folding, algebraic identities, and unused local compaction
    let foldMod : Wasm.WasmModule := {
      types := #[{ params := #[.i32], results := #[.i64] }]
      funcTypes := #[0]
      exports := #[{ name := "f", kind := .func, index := 0 }]
      codes := #[{
        locals := #[{ count := 2, valType := .i32 }, { count := 1, valType := .i64 }] -- locals 1, 2 (i32) unused; local 3 (i64) used!
        instrs := #[
          .localGet 0, .i32Const 0, .simple 0x6a, .simple 0x1a,
          .i64Const 10, .i64Const 32, .simple 0x7c,
          .localSet 3, .localGet 3, .simple 0x0b
        ]
      }]
    }
    let (foldOpt, _) := Wasm.optimizeWasmModule foldMod { optLevel := 2 }
    r.check "i64 fold + unused locals passes wasm-validate" (← validateWasmBytes (Wasm.encodeModule foldOpt))
    r.check "i64 constant folded 10+32=42" (foldOpt.codes[0]!.instrs.any fun ins => match ins with | .i64Const 42 => true | _ => false)
    r.check "eliminated all redundant locals via simplifyLocals + dead-local pass" (foldOpt.codes[0]!.locals.isEmpty)

    -- 8b2. WasmGC rec/struct/array + typed-ref + 0xfb instruction round-trip + mergeDuplicateFunctions + no-inline-export
    let gcMod : Wasm.WasmModule := {
      types := #[{ params := #[.i32], results := #[.i32] }, { params := #[], results := #[] }]
      gcTypeGroups := #[
        { explicitRec := false, subtypes := #[{ isFinal := true, comp := .func { params := #[.i32], results := #[.i32] } }] },
        { explicitRec := false, subtypes := #[{ isFinal := true, comp := .«struct» #[{ storage := .val .i32, mutable := true }] }] }
      ]
      funcTypes := #[0, 0, 0, 0]
      exports := #[
        { name := "main_fn", kind := .func, index := 0 },
        { name := "kept_export", kind := .func, index := 3 }
      ]
      codes := #[
        -- fn 0 calls dup1 (1), dup2 (2), and exported kept_export (3)
        { locals := #[], instrs := #[.localGet 0, .call 1, .call 2, .call 3, .simple 0x0b] },
        -- fn 1 and fn 2 are identical non-exported helpers (should merge into 1!)
        { locals := #[], instrs := #[.localGet 0, .i32Const 7, .simple 0x6a, .i32Const 3, .simple 0x6c, .i32Const 1, .simple 0x6a, .i32Const 2, .simple 0x6b, .i32Const 5, .simple 0x73, .i32Const 11, .simple 0x6a, .i32Const 4, .simple 0x6c, .i32Const 9, .simple 0x6a, .i32Const 13, .simple 0x73, .i32Const 1, .simple 0x6a, .simple 0x0b] },
        { locals := #[], instrs := #[.localGet 0, .i32Const 7, .simple 0x6a, .i32Const 3, .simple 0x6c, .i32Const 1, .simple 0x6a, .i32Const 2, .simple 0x6b, .i32Const 5, .simple 0x73, .i32Const 11, .simple 0x6a, .i32Const 4, .simple 0x6c, .i32Const 9, .simple 0x6a, .i32Const 13, .simple 0x73, .i32Const 1, .simple 0x6a, .simple 0x0b] },
        -- fn 3 is tiny & exported: must NOT be inlined into fn 0!
        { locals := #[], instrs := #[.localGet 0, .i32Const 1, .simple 0x6a, .simple 0x0b] }
      ]
    }
    let gcBytes := Wasm.encodeModule gcMod
    match Wasm.parseModule gcBytes with
    | .ok gcParsed =>
      r.check "WasmGC struct/func type group round-trip" (gcParsed.gcTypeGroups.size == 2 && gcParsed.types.size == 2)
    | .error _ => r.check "WasmGC struct/func type group round-trip" false
    let mNoGc := { gcMod with gcTypeGroups := #[], types := #[{ params := #[.i32], results := #[.i32] }] }
    let (mergedOpt, _) := Wasm.optimizeWasmModule mNoGc { optLevel := 2 }
    r.check "mergeDuplicateFunctions merged identical helpers (4 -> 3 funcs)" (mergedOpt.codes.size == 3)
    r.check "inlineSmallFunctions preserved call to exported kept_export" (mergedOpt.codes[0]!.instrs.any fun ins => match ins with | .call _ => true | _ => false)
    r.check "merged module passes wasm-validate" (← validateWasmBytes (Wasm.encodeModule mergedOpt))

    -- 8c. Stage A: SAFE_HEAP loads + stores with non-zero offsets + alignfault
    let shMod : Wasm.WasmModule := {
      types := #[{ params := #[.i32, .i32], results := #[.i32] }]
      funcTypes := #[0]
      memories := #[{ flags := Wasm.limitsHasMax, initial := 1, maximum := some 1 }]
      exports := #[{ name := "rw", kind := .func, index := 0 }, { name := "memory", kind := .memory, index := 0 }]
      codes := #[{
        locals := #[]
        instrs := #[
          .localGet 0, .localGet 1, .memOp 0x36 { align := 2, offset := 4 },
          .localGet 0, .memOp 0x28 { align := 2, offset := 8 }, .simple 0x0b
        ]
      }]
    }
    let (shOpt, _) := Wasm.optimizeWasmModule shMod { safeHeap := true }
    r.check "SAFE_HEAP loads+stores with offsets passes wasm-validate" (← validateWasmBytes (Wasm.encodeModule shOpt))
    r.check "SAFE_HEAP imports segfault & alignfault" (shOpt.imports.any (·.field == "segfault") && shOpt.imports.any (·.field == "alignfault"))

    -- 8d. Stage A: fpcast-emu (EMULATE_FUNCTION_POINTER_CASTS)
    let fpMod : Wasm.WasmModule := {
      types := #[
        { params := #[.i32, .i32], results := #[.i32] },
        { params := #[.i32], results := #[.i32] }
      ]
      funcTypes := #[0, 1]
      tables := #[{ elemType := .funcref, limits := { flags := Wasm.limitsHasMax, initial := 2, maximum := some 2 } }]
      elements := #[.activeFuncs #[.i32Const 1, .simple 0x0b] #[0]]
      exports := #[{ name := "call1", kind := .func, index := 1 }]
      codes := #[
        { locals := #[], instrs := #[.localGet 0, .localGet 1, .simple 0x6a, .simple 0x0b] },
        { locals := #[], instrs := #[.localGet 0, .i32Const 1, .callIndirect 1 0, .simple 0x0b] }
      ]
    }
    let (fpOpt, _) := Wasm.optimizeWasmModule fpMod { fpcastEmu := true }
    r.check "fpcast-emu output passes wasm-validate" (← validateWasmBytes (Wasm.encodeModule fpOpt))
    r.check "fpcast-emu generated uniform thunk + adapter" (fpOpt.funcTypes.size > fpMod.funcTypes.size)

    -- 8e. Stage A: MEMORY64=2 lowering (wasm64 -> valid wasm32)
    let m64Mod : Wasm.WasmModule := {
      types := #[{ params := #[.i64, .i32], results := #[.i64] }]
      funcTypes := #[0]
      memories := #[{ flags := Wasm.limitsHasMax ||| Wasm.limitsIs64, initial := 1, maximum := some 4 }]
      exports := #[{ name := "memop", kind := .func, index := 0 }, { name := "memory", kind := .memory, index := 0 }]
      datas := #[{ flags := 0, memIdx := 0, offsetExpr := some #[.i64Const 16, .simple 0x0b], data := ByteArray.mk #[1, 2, 3, 4] }]
      codes := #[{
        locals := #[]
        instrs := #[
          .localGet 0, .localGet 1, .memOp 0x36 { align := 2, offset := 0 },
          .localGet 0, .memOp 0x28 { align := 2, offset := 0 }, .simple 0x1a,
          .memorySize 0, .simple 0x0b
        ]
      }]
    }
    let (m64Low, _) := Wasm.optimizeWasmModule m64Mod { memory64Lowering := true }
    r.check "MEMORY64=2 lowered module clears is64" (!m64Low.memories[0]!.is64)
    r.check "MEMORY64=2 lowered module passes wasm32 wasm-validate" (← validateWasmBytes (Wasm.encodeModule m64Low))

    -- 8f. Stage A: real multiSplitModule (primary trampolines + secondary table-patching module)
    let splitSrcMod : Wasm.WasmModule := {
      types := #[{ params := #[.i32], results := #[.i32] }]
      funcTypes := #[0, 0]
      memories := #[{ flags := Wasm.limitsHasMax, initial := 1, maximum := some 1 }]
      exports := #[
        { name := "entry", kind := .func, index := 0 },
        { name := "deferred_fn", kind := .func, index := 1 },
        { name := "memory", kind := .memory, index := 0 }
      ]
      codes := #[
        { locals := #[], instrs := #[.localGet 0, .call 1, .simple 0x0b] },
        { locals := #[], instrs := #[.localGet 0, .i32Const 7, .simple 0x6a, .simple 0x0b] }
      ]
    }
    let splitRes := Wasm.multiSplitModule splitSrcMod #[("deferred_chunk", #["deferred_fn"])]
    r.check "multiSplitModule primary passes wasm-validate" (← validateWasmBytes (Wasm.encodeModule splitRes.primary))
    r.checkEq "multiSplitModule produced 1 secondary" splitRes.secondaries.size 1
    if let some (_, secMod) := splitRes.secondaries[0]? then
      r.check "multiSplitModule secondary passes wasm-validate" (← validateWasmBytes (Wasm.encodeModule secMod))
      r.check "multiSplitModule secondary patches table via elem segment" (!secMod.elements.isEmpty)
    r.check "multiSplitModule primary exports __indirect_function_table" ((splitRes.primary.getExport? "__indirect_function_table").isSome)

  -- 9. Real LLVM-compiled Wasm binary decode -> encode -> wasm-validate + Metadata test!
  let cfg ← Config.load
  let tmp ← IO.FS.createTempDir
  try
    let cFile := tmp / "real.c"
    let oFile := tmp / "real.o"
    let wFile := tmp / "real.wasm"
    IO.FS.writeFile cFile "int sq(int x) { return x * x; }\nint main(int argc, char** argv) { return sq(argc + 5); }\n"
    let cOut ← IO.Process.output {
      cmd := cfg.clangTool false
      args := #["-target", "wasm32-unknown-emscripten", "-O2", "-c", cFile.toString, "-o", oFile.toString]
    }
    r.checkEq "clang compile real.c" cOut.exitCode 0
    let lOut ← IO.Process.output {
      cmd := cfg.llvmTool "wasm-ld"
      args := #["--no-entry", "--export=__main_argc_argv", "--export=sq", oFile.toString, "-o", wFile.toString]
    }
    r.checkEq "wasm-ld link real.wasm" lOut.exitCode 0
    if lOut.exitCode == 0 then
      let rawBytes ← IO.FS.readBinFile wFile
      match Wasm.parseModule rawBytes with
      | .error e => r.check "parse real LLVM wasm" false e
      | .ok realMod =>
        let reEnc := Wasm.encodeModule realMod
        r.check "re-encoded real LLVM wasm passes wasm-validate" (← validateWasmBytes reEnc)
        let md := Wasm.extractMetadata realMod
        r.check "real wasm metadata sees __main_argc_argv export" (md.functionExports.contains "__main_argc_argv")
        r.check "real wasm metadata sees sq export" (md.functionExports.contains "sq")
        r.check "real wasm mainReadsParams true" md.mainReadsParams
  finally
    removeRecursive tmp

def testJsCompilerAndOptimizer (r : TestRunner) : IO Unit := do
  -- 1. JS Lexer + Parser + Evaluator
  let env ← Js.JsScope.mkRoot
  Js.installStdJsBuiltins env
  let v1 ← Js.evalJsExprStr env "1 + 2 * 3 === 7 && ['a', 'b'].includes('b') && `hi ${40 + 2}` === 'hi 42'"
  r.check "js eval arithmetic + array + template" v1.isTruthy
  let _ ← Js.evalJsProgramStr env "var acc = 0; for (let x of [10, 20, 12]) { acc += x; } function mul(a, b) { return a * b; }"
  let v2 ← Js.evalJsExprStr env "mul(acc, 2)"
  r.checkEq "js eval loop + closure" (← env.toJsString v2) "84"
  let v3 ← Js.evalJsExprStr env "var s = new Set(['foo', 'bar']); s.has('foo') && !s.has('baz') && s.size === 2"
  r.check "js eval Set" v3.isTruthy

  -- 2. Preprocessor & parseTools macros
  let cfg ← Config.load
  let sm ← SettingsManager.load cfg.emscriptenRoot
  let sm64 := sm.setRaw "MEMORY64" (.int 1) |>.setRaw "ASSERTIONS" (.int 1)
  let pEnv ← Js.JsScope.mkRoot
  Js.installStdJsBuiltins pEnv
  let cts ← Js.CompileTimeState.init (cfg.pathFromRoot "src") sm64
  Js.hydrateSettingsIntoEnv pEnv sm64
  Js.loadStructInfoIntoEnv pEnv (cfg.pathFromRoot "src") true
  Js.installParseTools pEnv cts
  let preSrc := "#if MEMORY64\nvar x = {{{ to64('p') }}};\n#else\nvar x = p;\n#endif\nvar y = {{{ makeGetValue('ptr', '8', 'i32') }}};\n{{{ makeSetValue('pnum', 0, 'num', SIZE_TYPE) }}};\n"
  let pre1 ← Js.preprocessText pEnv (cfg.pathFromRoot "src") preSrc "<test>" (cfg.pathFromRoot "src")
  let pre2 ← Js.processMacros pEnv sm64 pre1 "<test>"
  r.check "preprocessor + to64 MEMORY64" (strContainsSubstr pre2 "BigInt(p)")
  r.check "preprocessor + makeGetValue MEMORY64 div" (strContainsSubstr pre2 "HEAP32[(((ptr)+(8))/4)]")
  r.check "preprocessor + makeSetValue SIZE_TYPE MEMORY64" (strContainsSubstr pre2 "HEAPU64[((pnum)/8)] = BigInt(num)")

  -- 3. Pure Lean Js.runJsSymbolsOnly on REAL upstream src/lib/*.js (zero Node.js!)
  let symInfo ← Js.runJsSymbolsOnly sm (cfg.pathFromRoot "src")
  r.check "pure Lean runJsSymbolsOnly loaded >1000 library symbols" (symInfo.deps.size > 1000)
  r.check "pure Lean runJsSymbolsOnly found fd_write" (symInfo.deps.contains "fd_write")
  r.check "pure Lean runJsSymbolsOnly found $stackSave" (symInfo.deps.contains "$stackSave")

  -- 4. Pure Lean Js.runJsify on REAL upstream src/shell.js + preamble.js + postamble.js (zero Node.js!)
  let smRun := sm.setRaw "WASM_EXPORTS" (.list #["main", "memory"])
    |>.setRaw "EXPORTED_FUNCTIONS" (.list #["_main"])
    |>.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" (.list #["$stackSave", "fd_write"])
  let (glue, fwd) ← Js.runJsify smRun (cfg.pathFromRoot "src")
  r.check "pure Lean runJsify emitted EMSCRIPTEN_END_FUNCS" (strContainsSubstr glue "// EMSCRIPTEN_END_FUNCS")
  r.check "pure Lean runJsify emitted JS library code" (strContainsSubstr glue "// Begin JS library code")
  r.check "pure Lean runJsify recorded >50 transitive librarySymbols" (fwd.librarySymbols.size > 50)
  let tmpJs ← IO.FS.createTempDir
  try
    let mut cleanGlue := glue
    for hook in #["ATMODULES", "ATPRERUNS", "ATINITS", "ATPOSTCTORS", "ATMAINS", "ATPOSTRUNS", "ATEXITS"] do
      cleanGlue := cleanGlue.replace s!"<<< {hook} >>>" ""
    let jsPath := tmpJs / "glue.js"
    IO.FS.writeFile jsPath cleanGlue
    let nodeExe := cfg.nodeJs[0]?.getD "node"
    let chk ← IO.Process.output { cmd := nodeExe, args := #["--check", jsPath.toString] }
    r.checkEq "pure Lean runJsify glue passes node --check" chk.exitCode 0
  finally
    removeRecursive tmpJs

  -- 5. Pure Lean JS Optimizer (JSDCE, heap transforms, minifyLocals, whitespace minify, import/export rename)
  let dceIn := "function deadHelper(x) { return x + 1; }\nfunction liveHelper(x) { return x * 2; }\nfunction run() { return liveHelper(21); }\n"
  let dceOut := Js.runJsDce dceIn true
  r.check "JSDCE removed deadHelper" (!strContainsSubstr dceOut "deadHelper")
  r.check "JSDCE kept liveHelper" (strContainsSubstr dceOut "liveHelper")
  let heapIn := "function f(p, v) { HEAP32[p] = v; return HEAP32[p]; }\nfunction establishStackSpace() { HEAP32[0] = 1; }\nfunction LE_HEAP_LOAD_I32(o) { return HEAP32[o]; }\nfunction useAtomics(p) { return Atomics.load(HEAP32, p); }\n"
  let unsOut := Js.runHeapTransform heapIn .unsignPointers
  r.check "unsignPointers rewrote HEAP32[p]" (strContainsSubstr unsOut ">>>")
  let growOut := Js.runHeapTransform heapIn .growableHeap
  r.check "growableHeap rewrote HEAP32[p] via growMemViews()" (strContainsSubstr growOut "growMemViews()")
  let shJsOut := Js.runHeapTransform heapIn .safeHeap
  r.check "safeHeap rewrote load & store with SAFE_HEAP_INDEX" (strContainsSubstr shJsOut "SAFE_HEAP_INDEX" && strContainsSubstr shJsOut "loading" && strContainsSubstr shJsOut "storing")
  let asanOut := Js.runHeapTransform heapIn .asanify
  r.check "asanify rewrote HEAP32 with _asan_js_check_index" (strContainsSubstr asanOut "_asan_js_check_index" && strContainsSubstr asanOut "___asan_loadN" && strContainsSubstr asanOut "___asan_storeN")
  r.check "asanify skipped establishStackSpace" (!strContainsSubstr (asanOut.splitOn "establishStackSpace" |>.getD 1 "" |>.splitOn "LE_HEAP_LOAD_I32" |>.getD 0 "") "_asan_js_check_index")
  let leOut := Js.runHeapTransform heapIn .littleEndianHeap
  r.check "littleEndianHeap rewrote load/store/Atomics" (strContainsSubstr leOut "LE_HEAP_LOAD_I32" && strContainsSubstr leOut "LE_HEAP_STORE_I32" && strContainsSubstr leOut "LE_ATOMICS_LOAD")
  let minOut := Js.minifyJsWhitespace "// comment\nfunction foo() {\n  /* block */\n  return 1;\n}\n"
  r.check "minifyJsWhitespace stripped comments" (!strContainsSubstr minOut "comment" && !strContainsSubstr minOut "block")

  -- 6. Stage B: minifyJsLocals (semantics-preserving AST alpha-renaming verified in Node!)
  let locIn := "var GLOBAL_K = 10;\nfunction computeSum(firstParam, secondParam) { var accumulator = firstParam + secondParam; let bonus = GLOBAL_K * 2; return accumulator + bonus; }\n"
  let locOut := Js.minifyJsLocals locIn
  r.check "minifyJsLocals renamed local identifiers" (!strContainsSubstr locOut "firstParam" && !strContainsSubstr locOut "accumulator")
  r.check "minifyJsLocals preserved GLOBAL_K" (strContainsSubstr locOut "GLOBAL_K")
  let nodeExe := cfg.nodeJs[0]?.getD "node"
  let locRun ← IO.Process.output { cmd := nodeExe, args := #["-e", locOut ++ "\nconsole.log(computeSum(12, 10));"] }
  r.checkEq "minifyJsLocals output executes identically in Node" (strTrim locRun.stdout) "42"

  -- 7. Stage B: applyImportAndExportNameChanges (quoted, unquoted, ES6 shorthand, info modules, wasmExports/origExports)
  let minMap : Wasm.MinifyMapping := {
    imports := #[("env", "fd_write", "a"), ("env", "emscripten_resize_heap", "b"), ("env", "proc_exit", "c")]
    exports := #[("main", "d"), ("malloc", "e")]
    modules := #[("env", "m")]
  }
  let glueSample := "var fd_write = () => 1, proc_exit = () => 2;\nvar wasmImports = { 'fd_write': fd_write, emscripten_resize_heap: () => 3, proc_exit };\nvar info = { 'env': wasmImports };\nfunction assign(wasmExports, origExports) { return [wasmExports['main'], wasmExports.malloc, origExports['main']]; }\n"
  let renamed := Js.applyImportAndExportNameChanges glueSample minMap
  r.check "applyImportAndExportNameChanges rewrote quoted & unquoted & shorthand imports"
    (strContainsSubstr renamed "'a': fd_write" && strContainsSubstr renamed "b: () => 3" && strContainsSubstr renamed "c: proc_exit")
  r.check "applyImportAndExportNameChanges rewrote info module & wasmExports/origExports"
    (strContainsSubstr renamed "'m': wasmImports" && strContainsSubstr renamed "wasmExports['d']" && strContainsSubstr renamed "wasmExports.e" && strContainsSubstr renamed "origExports['d']")
  let renCheck ← IO.Process.output { cmd := nodeExe, args := #["-e", renamed ++ "\nconsole.log(info.m.a(), info.m.b(), info.m.c(), assign({d:10,e:20},{d:30}).join(','));"] }
  r.checkEq "applyImportAndExportNameChanges output runs cleanly in Node" (strTrim renCheck.stdout) "1 3 2 10,20,30"

  -- 8. Stage B: Js.Modules & extra ParseTools helpers
  r.checkEq "Js.Modules splitDecorator" (Js.splitDecorator "foo__deps") ("foo", some "deps")
  let ptTest ← Js.evalJsExprStr pEnv "isNumber('42') && ensureDot(5) === '5.0' && castToBigInt('7') === '7n' && asmCoercion('x', 'float') === 'Math.fround(x)' && buildStringArray(['a','b']) === \"['a','b']\""
  r.check "new ParseTools helpers evaluate accurately" ptTest.isTruthy

def testSystemLibsPortsAndCompile (r : TestRunner) : IO Unit := do
  let cfg ← Config.load
  let sm ← SettingsManager.load cfg.emscriptenRoot

  -- 1. SystemLibs: all 39 concrete libraries and exact variant suffix ordering
  let libsDefault := getUsableSystemLibraries sm
  r.check "all 39 system libraries registered" (libsDefault.size == 39)
  r.checkEq "default libc filename" (libsDefault.get? "libc" |>.map (·.fileName)) (some "libc-debug.a")
  r.checkEq "default libc++ filename" (libsDefault.get? "libc++" |>.map (·.fileName)) (some "libc++-debug-noexcept.a")
  r.checkEq "default crt1 filename" (libsDefault.get? "crt1" |>.map (·.fileName)) (some "crt1.o")

  let smMtWasmEh := sm.setRaw "PTHREADS" (.int 1)
    |>.setRaw "SHARED_MEMORY" (.int 1)
    |>.setRaw "ASSERTIONS" (.int 0)
    |>.setRaw "WASM_EXCEPTIONS" (.int 1)
    |>.setRaw "WASM_LEGACY_EXCEPTIONS" (.int 0)
    |>.setRaw "SUPPORT_LONGJMP" (.str "wasm")
  let libsMt := getUsableSystemLibraries smMtWasmEh
  r.checkEq "mt libc filename" (libsMt.get? "libc" |>.map (·.fileName)) (some "libc-mt.a")
  r.checkEq "mt+wasmexcept libc++ filename" (libsMt.get? "libc++" |>.map (·.fileName)) (some "libc++-mt-wasmexcept.a")
  r.checkEq "mt+wasmsjlj libc++abi filename" (libsMt.get? "libc++abi" |>.map (·.fileName)) (some "libc++abi-mt-wasmexcept.a")

  let smLegacyEh := sm.setRaw "ASSERTIONS" (.int 1)
    |>.setRaw "WASM_EXCEPTIONS" (.int 1)
    |>.setRaw "WASM_LEGACY_EXCEPTIONS" (.int 1)
  let libsLeg := getUsableSystemLibraries smLegacyEh
  r.checkEq "legacyexcept libc++ filename" (libsLeg.get? "libc++" |>.map (·.fileName)) (some "libc++-debug-legacyexcept.a")

  let smAsan := sm.setRaw "USE_ASAN" (.int 1) |>.setRaw "ASSERTIONS" (.int 0)
  let libsAsan := getUsableSystemLibraries smAsan
  r.checkEq "asan libc filename" (libsAsan.get? "libc" |>.map (·.fileName)) (some "libc-asan.a")

  -- 2. Ports: all 29 official + contrib ports, option parsing, dynamic deps & variant lib names
  r.checkEq "29 official + contrib ports registered" allOfficialPorts.size 29
  let req := parsePortSpec "sdl2_image:formats=png,jpg"
  r.checkEq "parsePortSpec name" req.name "sdl2_image"
  r.checkEq "parsePortSpec options" (req.options.get? "formats") (some "png,jpg")
  let sdlImgSpec := (lookupPortSpec "sdl2_image").get!
  let smMt := sm.setRaw "PTHREADS" (.int 1)
  r.checkEq "portEffectiveLibName with formats + mt"
    (portEffectiveLibName smMt sdlImgSpec (some req)) "libSDL2_image-jpg-png-mt.a"
  let reqBmpOnly := parsePortSpec "sdl2_image:formats=bmp"
  let bmpDeps := effectivePortDeps (some sm) sdlImgSpec (some reqBmpOnly)
  r.check "sdl2_image:formats=bmp skips libpng & libjpeg deps"
    (bmpDeps.contains "sdl2" && !bmpDeps.contains "libpng" && !bmpDeps.contains "libjpeg")
  let imgFlags := portOptionFlags sm sdlImgSpec (some req)
  r.check "sdl2_image:formats=png,jpg emits -DLOAD_PNG and -DLOAD_JPG"
    (imgFlags.contains "-DLOAD_PNG" && imgFlags.contains "-DLOAD_JPG")
  let dawnSpec := (lookupPortSpec "emdawnwebgpu").get!
  r.checkEq "emdawnwebgpu:cpp_bindings=false lib variant"
    (portEffectiveLibName sm dawnSpec (some (parsePortSpec "emdawnwebgpu:cpp_bindings=false")))
    "libemdawnwebgpu-nocpp.a"

  let resolved := resolvePortOrder #[parsePortSpec "sdl2_ttf", parsePortSpec "sdl2_image"]
  let resolvedNames := resolved.map (·.name)
  r.check "resolvePortOrder pulls in sdl2" (resolvedNames.contains "sdl2")
  r.check "resolvePortOrder pulls in freetype" (resolvedNames.contains "freetype")
  r.check "resolvePortOrder pulls in zlib" (resolvedNames.contains "zlib")
  let idxOf (n : String) : Nat := (resolvedNames.findIdx? (· == n)).getD 999
  r.check "resolvePortOrder puts zlib before freetype" (idxOf "zlib" < idxOf "freetype")
  r.check "resolvePortOrder puts freetype before sdl2_ttf" (idxOf "freetype" < idxOf "sdl2_ttf")
  r.check "resolvePortOrder puts sdl2 before sdl2_image" (idxOf "sdl2" < idxOf "sdl2_image")

  -- 3. Compile target triple & cflags
  r.checkEq "wasm32 triple" (getTargetTriple sm) "wasm32-unknown-emscripten"
  let sm64 := sm.setRaw "MEMORY64" (.int 1)
  r.checkEq "wasm64 triple" (getTargetTriple sm64) "wasm64-unknown-emscripten"
  let cache ← Cache.create cfg
  let cflagsMt := getCflags cfg cache smMtWasmEh {} false #[]
  r.check "cflags includes -pthread" (cflagsMt.contains "-pthread")
  r.check "cflags includes -fwasm-exceptions" (cflagsMt.contains "-fwasm-exceptions")

def testCompanionTools (r : TestRunner) : IO Unit := do
  let cfg ← Config.load
  -- 1. FilePackager: parseSrcDstSpec (including @@ escape) & --preload + --lz4
  let (s1, d1) := Tools.parseSrcDstSpec "assets/hello.txt@/data/hello.txt"
  r.checkEq "parseSrcDstSpec src" s1 "assets/hello.txt"
  r.checkEq "parseSrcDstSpec dst" d1 "/data/hello.txt"
  let (s2, d2) := Tools.parseSrcDstSpec "dir@@1/file.txt"
  r.checkEq "parseSrcDstSpec @@ unescape" s2 "dir@1/file.txt"
  r.checkEq "parseSrcDstSpec default dst" d2 "/dir@1/file.txt"

  let tmp ← IO.FS.createTempDir
  try
    let dataSrc := tmp / "sample.txt"
    let repeated := String.intercalate " " (List.replicate 60 "lean-emscripten-virtual-fs-lz4-payload")
    IO.FS.writeFile dataSrc repeated
    let outData := tmp / "pkg.data"
    let outJs := tmp / "pkg.js"
    let jsOut ← Tools.runFilePackager cfg {
      dataTarget := outData.toString
      jsOutput := some outJs.toString
      preloadSpecs := #[s!"{dataSrc}@/vfs/sample.txt"]
      lz4 := true
    }
    r.check "file_packager created pkg.data" (← isRegularFile outData)
    r.check "file_packager created pkg.js" (← isRegularFile outJs)
    r.check "file_packager lz4 metadata present" (strContainsSubstr jsOut "['LZ4'].loadPackage" && strContainsSubstr jsOut "decompressLz4Package")
    r.check "file_packager mapped /vfs/sample.txt" (strContainsSubstr jsOut "/vfs/sample.txt")
  finally
    removeRecursive tmp

  -- 2. WasmSourceMap: unescapeDwarfOctal, buildSourceMapV3Json -> parseSourceMapJson -> lookup floor search
  r.checkEq "unescapeDwarfOctal space" (Tools.unescapeDwarfOctal "hello\\040world") "hello world"
  let entries : Array Tools.SourceMapEntry := #[
    { address := 0x100, file := "src/a.c", line := 10, column := 4 },
    { address := 0x120, file := "src/a.c", line := 15, column := 2 },
    { address := 0x200, file := "src/b.c", line := 3,  column := 1 }
  ]
  let smJson ← Tools.buildSourceMapV3Json #["src/a.c", "src/b.c"] entries false
  match Tools.parseSourceMapJson smJson with
  | .error e => r.check "parseSourceMapJson roundtrip" false e
  | .ok parsedSm =>
    r.checkEq "source map entries count" parsedSm.entries.size 3
    match parsedSm.lookup 0x110 with
    | some e =>
      r.checkEq "source map floor lookup 0x110 file" e.file "src/a.c"
      r.checkEq "source map floor lookup 0x110 line" e.line 10
    | none => r.check "source map floor lookup 0x110" false
    match parsedSm.lookup 0x200 with
    | some e =>
      r.checkEq "source map exact lookup 0x200 file" e.file "src/b.c"
      r.checkEq "source map exact lookup 0x200 line" e.line 3
    | none => r.check "source map exact lookup 0x200" false
    r.check "source map lookup before first returns none" (parsedSm.lookup 0x50 |>.isNone)

  -- 3. WebIdlBinder: parseWebIdl & generateWebIdlGlue
  let idlSrc := "
    enum Color { \"Color::RED\", \"Color::GREEN\" };
    interface Base {
      long getId();
    };
    interface Vec2 : Base {
      void Vec2(float x, float y);
      void Vec2();
      attribute float x;
      readonly attribute float y;
      float dot([Const, Ref] Vec2 other);
      [Operator=\"+=\"] void add([Const, Ref] Vec2 other);
    };
  "
  match Tools.parseWebIdl idlSrc with
  | .error e => r.check "parseWebIdl" false e
  | .ok decls =>
    r.checkEq "parseWebIdl decl count" decls.size 3
    let (cppGlue, jsGlue) := Tools.generateWebIdlGlue decls
    r.check "webidl cpp has emscripten_bind_Vec2_Vec2_2" (strContainsSubstr cppGlue "emscripten_bind_Vec2_Vec2_2")
    r.check "webidl cpp has emscripten_bind_Vec2_Vec2_0" (strContainsSubstr cppGlue "emscripten_bind_Vec2_Vec2_0")
    r.check "webidl cpp has operator +=" (strContainsSubstr cppGlue "+=")
    r.check "webidl cpp has Color enum" (strContainsSubstr cppGlue "Color::RED")
    r.check "webidl js defines Vec2 subclass of Base" (strContainsSubstr jsGlue "Vec2.prototype = Object.create(Base.prototype)")
    r.check "webidl js defines x getter/setter" (strContainsSubstr jsGlue "get_x" && strContainsSubstr jsGlue "set_x")
    r.check "webidl js defines readonly y without setter" (strContainsSubstr jsGlue "get_y" && !strContainsSubstr jsGlue "set_y")

  -- 4. Emrun: MIME types & out-of-order sequenced POST buffering
  r.checkEq "emrunMimeType wasm" (Tools.emrunMimeType "app.wasm") "application/wasm"
  r.checkEq "emrunMimeType html" (Tools.emrunMimeType "index.html") "text/html; charset=utf-8"
  r.checkEq "emrunMimeType js" (Tools.emrunMimeType "app.js") "application/javascript; charset=utf-8"
  let st : Tools.EmrunState := {
    serveRoot := "."
    pageLoaded := ← IO.mkRef false
    exitCode := ← IO.mkRef none
    nextOutSeq := ← IO.mkRef 0
    pendingOut := ← IO.mkRef {}
    serverRef := ← IO.mkRef none
  }
  Tools.handleEmrunPostMessage st "^pageload^"
  r.check "emrun ^pageload^ sets pageLoaded" (← st.pageLoaded.get)
  -- Out-of-order message seq=1 should stay buffered until seq=0 arrives
  Tools.handleEmrunPostMessage st "^out^1^second-line"
  r.checkEq "emrun buffers out-of-order seq=1" (← st.nextOutSeq.get) 0
  r.checkEq "emrun pendingOut has 1 entry" (← st.pendingOut.get).size 1
  Tools.handleEmrunPostMessage st "^out^0^first-line"
  r.checkEq "emrun flushed seq 0 and 1 in order" (← st.nextOutSeq.get) 2
  r.checkEq "emrun pendingOut now empty" (← st.pendingOut.get).size 0
  Tools.handleEmrunPostMessage st "^exit^42"
  r.checkEq "emrun ^exit^42 sets exitCode" (← st.exitCode.get) (some 42)

  -- 5. Stage C: gen_struct_info JSONC stripper + StructInfoPlan builder + custom EMCC_LOCAL_PORTS lookup
  let rawJsonc := "[\n  // comment\n  {\"file\": \"foo.h\", /* block */ \"defines\": [\"A\", [\"f\", \"B\"]], \"structs\": {\"Bar\": [\"x\", {\"sub\": [\"y\"]}]}}\n]"
  let cleanJson := Tools.stripJsonComments rawJsonc
  match Lean.Json.parse cleanJson with
  | .error e => r.check "stripJsonComments + Json.parse" false e
  | .ok j =>
    match Tools.buildStructInfoPlan j with
    | .error e => r.check "buildStructInfoPlan" false e
    | .ok plan =>
      r.checkEq "gen_struct_info plan headers" plan.headers #["foo.h"]
      r.checkEq "gen_struct_info plan intDefs" plan.intDefs.size 1
      r.checkEq "gen_struct_info plan floatDefs" plan.floatDefs.size 1
      r.check "gen_struct_info plan has sizeof/offsetof intExprs" (plan.intExprs.size >= 5)
  let lpMap : Std.HashMap String System.FilePath := ({} : Std.HashMap String System.FilePath).insert "custom_lib" "/tmp/custom"
  r.checkEq "lookupPortSpec custom local port" ((lookupPortSpec "custom_lib" lpMap).map (·.libName)) (some "libcustom_lib.a")

  -- 6. Stage D: Executable sanity check of formally-proved Base64 & LZ4 codecs from Proofs.lean
  let b64Trip := Proofs.encodeBase64Triple 0x4d 0x61 0x6e -- "Man" -> "TWFu"
  r.checkEq "Proofs.encodeBase64Triple Man" b64Trip ('T', 'W', 'F', 'u')
  r.checkEq "Proofs.decodeBase64Quad TWFu" (Proofs.decodeBase64Quad b64Trip) (some (0x4d, 0x61, 0x6e))
  let longLits : List UInt8 := (List.range 300).map fun i => UInt8.ofNat (i % 251)
  r.checkEq "Proofs LZ4 literal roundtrip 300 bytes"
    (Proofs.decodeLz4BlockList (Proofs.encodeLz4LiteralBlock longLits) []) (some longLits)
  let seqBytes := Proofs.encodeLz4Seq [0x41, 0x42, 0x43, 0x44] 4 8
  r.checkEq "Proofs LZ4 back-reference RLE sequence"
    (Proofs.decodeLz4BlockList seqBytes []) (some [0x41, 0x42, 0x43, 0x44, 0x41, 0x42, 0x43, 0x44, 0x41, 0x42, 0x43, 0x44])

  -- 7. Phase P1–P6 Production Parity Unit Tests (Asyncify CFG, CtorEval CFG, Wasm Opt, 26 Ports, JS Closure Opt, Proofs 16–20)
  -- 7a. Full-CFG Pure Lean Asyncify on nested block/loop/if-else + live operand stack across async import call
  let asyncMod : Wasm.WasmModule := {
    types := #[
      { params := #[.i32], results := #[.i32] },
      { params := #[], results := #[.i32] }
    ]
    imports := #[{ module := "env", field := "sleep_val", desc := .func 0 }]
    funcTypes := #[1]
    memories := #[{ flags := 0, initial := 2 }]
    exports := #[
      { name := "memory", kind := .memory, index := 0 },
      { name := "run", kind := .func, index := 1 }
    ]
    codes := #[{
      locals := #[{ count := 1, valType := .i32 }]
      instrs := #[
        .i32Const 10,
        .i32Const 5, .call 0, -- live `10` on stack across async call!
        .simple 0x6a,         -- i32.add
        .localSet 0,
        .localGet 0,
        .«if» (.valType .i32),
          .localGet 0, .call 0,
        .simple 0x05,
          .i32Const 0,
        .simple 0x0b,
        .simple 0x0b
      ]
    }]
  }
  let asyncOut := Wasm.applyFullAsyncifyPass asyncMod #["env.sleep_val"] #[] #[] #["run"] false false
  r.check "Asyncify exports asyncify_start_unwind" ((asyncOut.getExport? "asyncify_start_unwind").isSome)
  r.check "Asyncify exports asyncify_stop_unwind" ((asyncOut.getExport? "asyncify_stop_unwind").isSome)
  r.check "Asyncify exports asyncify_start_rewind" ((asyncOut.getExport? "asyncify_start_rewind").isSome)
  r.check "Asyncify exports asyncify_stop_rewind" ((asyncOut.getExport? "asyncify_stop_rewind").isSome)
  r.check "Asyncify exports asyncify_get_state" ((asyncOut.getExport? "asyncify_get_state").isSome)
  let asyncBytes := Wasm.encodeModule asyncOut
  match Wasm.parseModule asyncBytes with
  | .ok reparsed =>
    r.check "Asyncify encoded module round-trips cleanly" (reparsed.codes.size == asyncOut.codes.size)
  | .error e => r.check "Asyncify module round-trip" false e

  -- 7b. Full-CFG CtorEval with loop + memory store
  let ctorMod : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[] }]
    funcTypes := #[0]
    memories := #[{ flags := 0, initial := 1 }]
    exports := #[{ name := "__wasm_call_ctors", kind := .func, index := 0 }]
    codes := #[{
      locals := #[{ count := 2, valType := .i32 }] -- local 0 = i, local 1 = sum
      instrs := #[
        .i32Const 1, .localSet 0,
        .i32Const 0, .localSet 1,
        .loop .empty,
          .localGet 1, .localGet 0, .simple 0x6a, .localSet 1,
          .localGet 0, .i32Const 1, .simple 0x6a, .localTee 0,
          .i32Const 5, .simple 0x4c, -- i32.le_s
          .brIf 0,
        .simple 0x0b,
        .i32Const 1024, .localGet 1, .memOp 0x36 { align := 2, offset := 0 }, -- i32.store (1+2+3+4+5 = 15)
        .simple 0x0b
      ]
    }]
  }
  let ctorRes := Wasm.evalCtors ctorMod #["__wasm_call_ctors"]
  r.check "CtorEval evaluates loop ctor completely" (ctorRes.succeededCtors.size >= 1)
  r.check "CtorEval materializes loop result (15) in data segment"
    (ctorRes.wasmModule.datas.any fun d => d.data.data.toList.contains (15 : UInt8))

  -- 7c. Deep Wasm Optimizer: inliner + GC + stack-check `__set_stack_limits` + MEMORY64=2 SIMD lowering
  let optMod : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    funcTypes := #[0, 0, 0]
    globals := #[{ valType := .i32, mutable := true, init := #[.i32Const 65536, .simple 0x0b] }]
    exports := #[{ name := "main", kind := .func, index := 0 }]
    codes := #[
      -- func 0 (exported main): calls tiny leaf func 1
      { locals := #[], instrs := #[.localGet 0, .call 1, .simple 0x0b] },
      -- func 1 (small leaf helper): x + 7
      { locals := #[], instrs := #[.localGet 0, .i32Const 7, .simple 0x6a, .simple 0x0b] },
      -- func 2 (dead unreachable function)
      { locals := #[], instrs := #[.i32Const 999, .simple 0x0b] }
    ]
  }
  let (afterOpt, _) := Wasm.optimizeWasmModule optMod { optLevel := 3, shrinkLevel := 1 }
  r.check "Wasm optimizer GCs unreachable functions" (afterOpt.codes.size < optMod.codes.size)
  let afterStackChk := Wasm.injectStackOverflowCheck optMod
  r.check "injectStackOverflowCheck exports __set_stack_limits"
    ((afterStackChk.getExport? "__set_stack_limits").isSome)
  r.check "injectStackOverflowCheck adds stack_max and stack_min globals"
    (afterStackChk.globals.size == optMod.globals.size + 2)

  -- 7d. Asyncify Wasm EH (try_table + exnref + tryLegacy) unit test
  let asyncEhMod : Wasm.WasmModule := {
    types := #[
      { params := #[], results := #[] },
      { params := #[.i32], results := #[] },
      { params := #[], results := #[.i32] }
    ]
    imports := #[{ module := "env", field := "sleep", desc := .func 0 }]
    memories := #[{ flags := 0, initial := 1 }]
    tags := #[{ attr := 0, typeIdx := 1 }]
    funcTypes := #[2]
    codes := #[{
      locals := #[]
      instrs := #[
        .block (.valType .i32),
          .tryTable .empty #[.catch 0 0],
            .call 0,
            .i32Const 42, .throw 0,
          .simple 0x0b,
          .i32Const 0,
        .simple 0x0b,
        .simple 0x0b
      ]
    }]
    exports := #[{ name := "run", kind := .func, index := 1 }]
  }
  let asyncEhOut := Wasm.applyFullAsyncifyPass asyncEhMod #["env.sleep"] #[] #[] #[] true
  r.check "Asyncify Wasm EH exports asyncify_start_unwind" ((asyncEhOut.getExport? "asyncify_start_unwind").isSome)
  let asyncEhBody := asyncEhOut.codes[0]!.instrs
  r.check "Asyncify preserves try_table inside async function"
    (asyncEhBody.any fun ins => match ins with | .tryTable .. => true | _ => false)
  r.check "Asyncify instruments async call inside try_table"
    (asyncEhBody.size > asyncEhMod.codes[0]!.instrs.size)

  -- 7e. All 29 official + contrib Emscripten port recipes & reverse-topo dependency ordering
  r.checkEq "allOfficialPorts count is 29" allOfficialPorts.size 29
  r.check "allOfficialPorts all have valid libName (or headerOnly) and descriptions"
    (allOfficialPorts.all fun p => !p.name.isEmpty && !p.description.isEmpty && (p.headerOnly || !p.libName.isEmpty))
  r.check "all 29 official + contrib ports have archive URLs"
    ((allOfficialPorts.filter fun p => !p.url.isEmpty).size == 29)
  r.check "contrib.lua, contrib.libwebp, contrib.glfw3 registered"
    ((lookupPortSpec "contrib.lua").isSome && (lookupPortSpec "contrib.libwebp").isSome && (lookupPortSpec "contrib.glfw3").isSome)
  let vorbisSpec := lookupPortSpec "vorbis"
  r.check "vorbis port depends on ogg"
    ((vorbisSpec.map (·.deps.contains "ogg")).getD false)
  let sdl2MixerSpec := lookupPortSpec "sdl2_mixer"
  r.check "sdl2_mixer port depends on sdl2"
    ((sdl2MixerSpec.map (·.deps.contains "sdl2")).getD false)

  -- 7f. Pure Lean JS AST Optimizer, capture-avoiding local minifier, template-literal DCE, and --closure pipeline
  let jsSimpIn := "function f(x) { if (false) { deadCall(); } if (true) { var kept = 2 + 3; return kept; unreachableCall(); var hoisted = 1; } }"
  let jsSimpOut := Js.simplifyJsAst jsSimpIn false
  r.check "simplifyJsAst folds 2+3 -> 5" (strContainsSubstr jsSimpOut "5")
  r.check "simplifyJsAst eliminates dead if(false) branch" (!strContainsSubstr jsSimpOut "deadCall")
  r.check "simplifyJsAst prunes unreachable call after return" (!strContainsSubstr jsSimpOut "unreachableCall")
  r.check "simplifyJsAst preserves hoisted var after return" (strContainsSubstr jsSimpOut "hoisted")

  let jsDceIn := "var keepTpl = 77; var deadPure = 123; var keptSide = sideFx(); function deadFn() { return 1; } function run() { console.log(`val=${keepTpl}`); }"
  let jsDceOut := Js.runJsDce jsDceIn true
  r.check "runJsDce keeps var referenced inside template ${...}" (strContainsSubstr jsDceOut "keepTpl")
  r.check "runJsDce keeps side-effectful initializer" (strContainsSubstr jsDceOut "keptSide")
  r.check "runJsDce eliminates unreferenced pure var" (!strContainsSubstr jsDceOut "deadPure")
  r.check "runJsDce eliminates unreferenced helper func" (!strContainsSubstr jsDceOut "deadFn")

  let jsMinIn := "function deadHelper(a, b) { return a + b; }\nfunction computeScore(firstParam, secondParam) { var intermediateSum = firstParam + secondParam; if (false) { deadHelper(1, 2); } return intermediateSum * 2; }\nModule['computeScore'] = computeScore;"
  let jsDceMin := match Js.runJsDceChecked jsMinIn true with
    | .ok d => (Js.minifyJsAstChecked d).toOption.getD ""
    | .error _ => ""
  r.check "verified JSDCE + minifyJsAstChecked shrinks JS significantly" (jsDceMin.length > 0 && jsDceMin.length < jsMinIn.length)
  r.check "verified JSDCE + minifyJsAstChecked removes deadHelper" (!strContainsSubstr jsDceMin "deadHelper")
  r.check "verified JSDCE + minifyJsAstChecked output parses cleanly" ((Js.parseJsProgram jsDceMin).isOk)

  let dceTopJs := "function initMemory() { return 1; } var init_Reg = () => {}; function unusedDead() { return 2; } init_Reg(); { initMemory(); }"
  let dceGraph := Js.emitDceGraph dceTopJs #[] #[] {}
  let dceRes := Wasm.runMetaDce {} dceGraph
  let dceStripped := Js.applyDceGraphRemovals dceTopJs dceRes.unusedNodes
  r.check "emitDceGraph keeps function called inside top-level block" (strContainsSubstr dceStripped "initMemory")
  r.check "emitDceGraph keeps var arrow called from top-level exprStmt" (strContainsSubstr dceStripped "init_Reg")
  r.check "emitDceGraph still eliminates unreachable dead function" (!strContainsSubstr dceStripped "unusedDead")

  -- 7g. Multi-layer EM_ASM outer paren/brace/quote stripping (`test_em_asm_2` parity)
  r.checkEq "trimAsmConstBody strips nested parens" (trimAsmConstBody "((((out(1); return 2;))))") "out(1); return 2;"
  r.checkEq "trimAsmConstBody strips outer quotes + braces" (trimAsmConstBody "\"{ console.log(\\\"hi\\\"); }\"") "console.log(\"hi\");"
  r.checkEq "trimAsmConstBody preserves non-wrapping parens" (trimAsmConstBody "(a) + (b)") "(a) + (b)"

  -- 7h. Executable sanity checks for formal Theorems 16–20 from Proofs.lean
  let segBytes : List UInt8 := [0, 0, 0, 7, 8, 9, 0, 0]
  let (tOff, tBytes) := Proofs.trimZeroData 100 segBytes
  r.checkEq "Proofs.trimZeroData offset" tOff 103
  r.checkEq "Proofs.trimZeroData bytes" tBytes [7, 8, 9]
  r.checkEq "Proofs.readSegMem equivalence at 103"
    (Proofs.readSegMem tOff tBytes 103) (Proofs.readSegMem 100 segBytes 103)
  r.checkEq "Proofs.readSegMem equivalence at trimmed zero 101"
    (Proofs.readSegMem tOff tBytes 101) (Proofs.readSegMem 100 segBytes 101)
  r.checkEq "Proofs.evalI32BinOp add" (Proofs.evalI32BinOp .add 10 32) 42
  r.checkEq "Js.shortIdent 0" (Js.shortIdent 0) "a"
  r.check "Js.shortIdent 54 is 2-char valid ident" ((Js.shortIdent 54).length == 2)

  -- 7i. Phase G6: EMSCRIPTEN_VERSION & EMSCRIPTEN_KEEPALIVE unexpected_exports parity
  let emRoot := (← Config.load).emscriptenRoot
  let g6Settings ← SettingsManager.load emRoot
  r.checkEq "G6 EMSCRIPTEN_VERSION initialized to emscriptenVersion"
    (g6Settings.getStr "EMSCRIPTEN_VERSION") emscriptenVersion
  let keepaliveMd : Wasm.Metadata := {
    allExports := #["main", "memory", "foobar", "emscripten_stack_get_current", "__wasm_call_ctors"]
  }
  let g6Updated := updateSettingsGlue g6Settings keepaliveMd {} {}
  let g6Exps := g6Updated.getList "EXPORTED_FUNCTIONS"
  r.check "G6 updateSettingsGlue promotes EMSCRIPTEN_KEEPALIVE _foobar to EXPORTED_FUNCTIONS"
    (g6Exps.contains "_foobar")
  r.check "G6 updateSettingsGlue does not promote runtime-internal emscripten_stack_get_current"
    (!g6Exps.contains "_emscripten_stack_get_current")
  r.check "G6 updateSettingsGlue does not promote internal memory export"
    (!g6Exps.contains "_memory" && !g6Exps.contains "memory")

  -- 7j. Phase G7: Executable checks for formal Theorems 21–30 & cross-platform helpers
  r.check "Proofs Thm 21 SecType roundtrip" (Wasm.SecType.fromByte? Wasm.SecType.tag.toByte == some .tag)
  r.check "Proofs Thm 22 ExternKind roundtrip" (Wasm.ExternKind.fromByte? Wasm.ExternKind.memory.toByte == some .memory)
  r.check "Proofs Thm 22 ValType roundtrip" (Wasm.ValType.fromByte Wasm.ValType.v128.toByte == .v128)
  r.check "Proofs Thm 23 Asyncify full cycle"
    (Proofs.runAsyncifyOps .normal [.startUnwind, .stopUnwind, .startRewind, .stopRewind] == some .normal)
  r.check "Proofs Thm 23 Asyncify invalid double-unwind rejected"
    (Proofs.stepAsyncifyState .unwinding .startUnwind == none)
  let sampleFrames : List (UInt32 × List UInt32) := [(1, [10, 20]), (2, [30, 40, 50])]
  let unwound := Proofs.asyncifyUnwindStack sampleFrames [99]
  r.check "Proofs Thm 24 Asyncify N-frame unwind/rewind restoration"
    (Proofs.asyncifyRewindStack [3, 2] unwound == some ([(2, [30, 40, 50]), (1, [10, 20])], [99]))
  let sampleEnv : String → Proofs.MiniJsVal := fun k => if k == "x" then .num 7 else .num 0
  let sampleExpr : Proofs.MiniJsExpr := .ternary (.land (.litBool true) (.litBool false)) (.var "x") (.add (.litInt 20) (.litInt 22))
  r.check "Proofs Thm 28 foldMiniJsExpr folds ternary/&&/+" (Proofs.foldMiniJsExpr sampleExpr == .litInt 42)
  r.check "Proofs Thm 28 evalMiniJsExpr equivalence"
    (Proofs.evalMiniJsExpr sampleEnv (Proofs.foldMiniJsExpr sampleExpr) == Proofs.evalMiniJsExpr sampleEnv sampleExpr)
  let sampleStmt : Proofs.MiniJsStmt := .seq (.ifElse (.litBool false) (.assign "x" (.litInt 99)) (.ret (.add (.litInt 2) (.litInt 3)))) (.assign "dead" (.litInt 1))
  r.check "Proofs Thm 29 optMiniJsStmt eliminates dead branch & post-return"
    (Proofs.optMiniJsStmt sampleStmt == .ret (.litInt 5))
  let dceR := Proofs.metaDceReach [(1, 2), (2, 3), (9, 10)] [1] 2
  r.check "Proofs Thm 30 metaDceReach preserves root 1 and reaches 3 but not 10"
    (dceR.contains 1 && dceR.contains 2 && dceR.contains 3 && !dceR.contains 10)
  r.check "G7 exeSuffix & wrapperSuffix match host platform"
    (exeSuffix == "" && wrapperSuffix == "")

def testWasmSizePasses (r : TestRunner) : IO Unit := do
  -- 8a. Exact ULEB128 & SLEB128 byte-length boundary checks (including negative SLEB128 edges)
  r.checkEq "ulebByteLen 0" (Wasm.ulebByteLen 0) 1
  r.checkEq "ulebByteLen 127" (Wasm.ulebByteLen 127) 1
  r.checkEq "ulebByteLen 128" (Wasm.ulebByteLen 128) 2
  r.checkEq "ulebByteLen 16383" (Wasm.ulebByteLen 16383) 2
  r.checkEq "ulebByteLen 16384" (Wasm.ulebByteLen 16384) 3
  r.checkEq "slebByteLen 0" (Wasm.slebByteLen 0) 1
  r.checkEq "slebByteLen 63" (Wasm.slebByteLen 63) 1
  r.checkEq "slebByteLen 64" (Wasm.slebByteLen 64) 2
  r.checkEq "slebByteLen -1" (Wasm.slebByteLen (-1)) 1
  r.checkEq "slebByteLen -64" (Wasm.slebByteLen (-64)) 1
  r.checkEq "slebByteLen -65" (Wasm.slebByteLen (-65)) 2
  r.checkEq "slebByteLen -8192" (Wasm.slebByteLen (-8192)) 2
  r.checkEq "slebByteLen -8193" (Wasm.slebByteLen (-8193)) 3

  -- 8b. dedupTypes: merges identical FuncTypes, drops unused types with gcUnused=true, skips GC modules
  let dupTypeMod : Wasm.WasmModule := {
    types := #[
      { params := #[.i32], results := #[.i32] },
      { params := #[.i32], results := #[.i32] }, -- duplicate of 0
      { params := #[.i64], results := #[.i64] }  -- unused
    ]
    funcTypes := #[0, 1]
    codes := #[
      { locals := #[], instrs := #[.localGet 0, .call 1, .simple 0x0b] },
      { locals := #[], instrs := #[.localGet 0, .i32Const 1, .simple 0x6a, .simple 0x0b] }
    ]
    exports := #[{ name := "f", kind := .func, index := 0 }]
  }
  let dd1 := Wasm.dedupTypes dupTypeMod false
  r.checkEq "dedupTypes(gcUnused=false) merges duplicate types (3 -> 2)" dd1.types.size 2
  r.checkEq "dedupTypes remaps funcTypes[1] to 0" dd1.funcTypes[1]! 0
  let dd2 := Wasm.dedupTypes dupTypeMod true
  r.checkEq "dedupTypes(gcUnused=true) also drops unused type (3 -> 1)" dd2.types.size 1
  r.check "dedupTypes output passes wasm-validate" (← validateWasmBytes (Wasm.encodeModule dd2))

  -- 8c. foldImmutableGlobalsAndGc: folds __memory_base=0 & small GOT consts, preserves mutable, GCs dead globals
  let globMod : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    funcTypes := #[0]
    globals := #[
      { valType := .i32, mutable := false, init := #[.i32Const 0, .simple 0x0b] },   -- g0 = 0 (fold + GC)
      { valType := .i32, mutable := true,  init := #[.i32Const 1024, .simple 0x0b] },-- g1 = mutable (keep!)
      { valType := .i32, mutable := false, init := #[.i32Const 42, .simple 0x0b] }   -- g2 = 42 (fold + GC)
    ]
    codes := #[{
      locals := #[]
      instrs := #[
        .globalGet 0, .localGet 0, .simple 0x6a, -- 0 + arg0
        .globalGet 1, .simple 0x6a,
        .globalGet 2, .simple 0x6a,
        .simple 0x0b
      ]
    }]
    exports := #[{ name := "run", kind := .func, index := 0 }]
  }
  let foldedG := Wasm.foldImmutableGlobalsAndGc globMod
  r.checkEq "foldImmutableGlobalsAndGc keeps only mutable global (3 -> 1)" foldedG.globals.size 1
  r.check "foldImmutableGlobalsAndGc remaps mutable globalGet 1 -> 0"
    (foldedG.codes[0]!.instrs.any fun ins => match ins with | .globalGet 0 => true | _ => false)
  r.check "foldImmutableGlobalsAndGc replaces immutable g2 with i32.const 42"
    (foldedG.codes[0]!.instrs.any fun ins => match ins with | .i32Const 42 => true | _ => false)
  r.check "foldImmutableGlobalsAndGc passes wasm-validate" (← validateWasmBytes (Wasm.encodeModule foldedG))

  -- 8d. convertBlocksToIf: Pattern 1 (int cmp flip + eqz drop), Pattern 2 (if/else), IEEE-754 float NaN safety
  let blkAr : Wasm.ModuleArities := { funcArity := #[(1, 0), (2, 1), (2, 1)], typeArity := #[(1, 0), (2, 1)] }
  -- Pattern 1: block .empty; local.get 0; i32.const 10; i32.lt_s; br_if 0; local.get 0; i32.const 1; i32.add; local.set 0; end
  let bPat1 : Wasm.FuncBody := {
    locals := #[]
    instrs := #[
      .block .empty,
        .localGet 0, .i32Const 10, .simple 0x48, .brIf 0,
        .localGet 0, .i32Const 1, .simple 0x6a, .localSet 0,
      .simple 0x0b,
      .localGet 0, .simple 0x0b
    ]
  }
  let bPat1Out := Wasm.convertBlocksToIf blkAr bPat1
  r.check "convertBlocksToIf Pattern 1 converts block+br_if to if"
    (bPat1Out.instrs.any fun ins => match ins with | .«if» .empty => true | _ => false)
  r.check "convertBlocksToIf Pattern 1 flips i32.lt_s (0x48) -> i32.ge_s (0x4e)"
    (bPat1Out.instrs.any fun ins => match ins with | .simple 0x4e => true | _ => false)
  r.check "convertBlocksToIf Pattern 1 removes br_if 0"
    (!bPat1Out.instrs.any fun ins => match ins with | .brIf 0 => true | _ => false)

  -- Pattern 1 IEEE-754 float NaN guard: f64.lt (0x63) MUST NOT flip to f64.ge (0x66); must append i32.eqz (0x45)!
  let bFloatGuard : Wasm.FuncBody := {
    locals := #[]
    instrs := #[
      .block .empty,
        .localGet 0, .localGet 1, .simple 0x63, .brIf 0,
        .i32Const 1, .localSet 2,
      .simple 0x0b,
      .localGet 2, .simple 0x0b
    ]
  }
  let bFloatOut := Wasm.convertBlocksToIf blkAr bFloatGuard
  r.check "convertBlocksToIf NEVER flips f64.lt (0x63) to f64.ge (0x66)"
    ((bFloatOut.instrs.any fun ins => match ins with | .simple 0x63 => true | _ => false) &&
     !(bFloatOut.instrs.any fun ins => match ins with | .simple 0x66 => true | _ => false))
  r.check "convertBlocksToIf emits i32.eqz (0x45) after f64.lt to preserve NaN semantics"
    ((bFloatOut.instrs.any fun ins => match ins with | .simple 0x45 => true | _ => false) &&
     (bFloatOut.instrs.any fun ins => match ins with | .«if» .empty => true | _ => false))

  -- Pattern 2: nested block if/else conversion + wasm-validate
  let ifElseMod : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    funcTypes := #[0]
    codes := #[{
      locals := #[{ count := 1, valType := .i32 }]
      instrs := #[
        .block .empty,
          .block .empty,
            .localGet 0, .simple 0x45, .brIf 0,
            .i32Const 10, .localSet 1,
            .br 1,
          .simple 0x0b,
          .i32Const 20, .localSet 1,
        .simple 0x0b,
        .localGet 1, .simple 0x0b
      ]
    }]
    exports := #[{ name := "choose", kind := .func, index := 0 }]
  }
  let ifElseBody := Wasm.convertBlocksToIf (Wasm.buildModuleArities ifElseMod) ifElseMod.codes[0]!
  r.check "convertBlocksToIf Pattern 2 produces if + else and drops double i32.eqz"
    ((ifElseBody.instrs.any fun ins => match ins with | .«if» .empty => true | _ => false) &&
     (ifElseBody.instrs.any fun ins => match ins with | .simple 0x05 => true | _ => false) &&
     !(ifElseBody.instrs.any fun ins => match ins with | .simple 0x45 => true | _ => false))
  let ifElseModOpt := { ifElseMod with codes := #[ifElseBody] }
  r.check "convertBlocksToIf Pattern 2 passes wasm-validate" (← validateWasmBytes (Wasm.encodeModule ifElseModOpt))

  -- 8e. stackForwardSingleUseLocals: valid neutral forwarding vs non-zero stack rejection
  let sfFt : Wasm.FuncType := { params := #[.i32], results := #[.i32] }
  let sfAr : Wasm.ModuleArities := { funcArity := #[(1, 1)], typeArity := #[(1, 1)] }
  let sfGood : Wasm.FuncBody := {
    locals := #[{ count := 2, valType := .i32 }]
    instrs := #[
      .localGet 0, .localSet 1,               -- set local 1
      .i32Const 7, .localSet 2,               -- stack-neutral 0->0
      .localGet 1, .localGet 2, .simple 0x6a, -- get local 1 at stk==0!
      .simple 0x0b
    ]
  }
  let sfGoodOut := Wasm.stackForwardSingleUseLocals sfAr sfFt sfGood
  r.check "stackForwardSingleUseLocals removes single-use set/get across neutral ops"
    (!(sfGoodOut.instrs.any fun ins => match ins with | .localSet 1 => true | _ => false) &&
     !(sfGoodOut.instrs.any fun ins => match ins with | .localGet 1 => true | _ => false))
  let sfBadOrder : Wasm.FuncBody := {
    locals := #[{ count := 1, valType := .i32 }]
    instrs := #[
      .localGet 0, .localSet 1,
      .i32Const 99,               -- pushes 1 value: stk == 1 right before local.get 1!
      .localGet 1, .simple 0x6b,  -- i32.sub (99 - arg0): MUST NOT swap to (arg0 - 99)!
      .simple 0x0b
    ]
  }
  let sfBadOut := Wasm.stackForwardSingleUseLocals sfAr sfFt sfBadOrder
  r.check "stackForwardSingleUseLocals refuses forwarding when stack depth != 0 (preserves operand order)"
    ((sfBadOut.instrs.any fun ins => match ins with | .localSet 1 => true | _ => false) &&
     (sfBadOut.instrs.any fun ins => match ins with | .localGet 1 => true | _ => false))

  -- 8f. packAndReorderLocals: drops unused locals, merges ValType runs, orders hottest first
  let packBody : Wasm.FuncBody := {
    locals := #[{ count := 1, valType := .i32 }, { count := 1, valType := .i64 }, { count := 1, valType := .i32 }]
    instrs := #[
      .i32Const 1, .localSet 2, .localGet 2, .localGet 2, .simple 0x6a, .localSet 2,
      .localGet 2, .simple 0x0b
    ]
  }
  let packFt : Wasm.FuncType := { params := #[], results := #[.i32] }
  let packOut := Wasm.packAndReorderLocals packFt packBody
  r.checkEq "packAndReorderLocals drops unused locals & compresses decls (3 -> 1)" packOut.locals.size 1
  r.check "packAndReorderLocals remaps hottest local 2 -> 0"
    ((packOut.instrs.any fun ins => match ins with | .localGet 0 => true | _ => false) &&
     !(packOut.instrs.any fun ins => match ins with | .localGet 2 => true | _ => false))

  -- 8g. mergeDuplicateFunctions with elem table slots + fixed-point cascading merge
  let elemMergeMod : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    tables := #[{ elemType := .funcref, limits := { flags := 1, initial := 2, maximum := some 2 } }]
    funcTypes := #[0, 0, 0, 0, 0]
    elements := #[.activeFuncs #[.i32Const 0, .simple 0x0b] #[1, 2]] -- TWO distinct slots for identical funcs!
    codes := #[
      -- fn 0 (exported): calls fn 3 and fn 4
      { locals := #[], instrs := #[.localGet 0, .call 3, .call 4, .simple 0x0b] },
      -- fn 1 and fn 2: identical funcs in elem table (should merge into 1, preserving 2 elem slots!)
      { locals := #[], instrs := #[.localGet 0, .i32Const 5, .simple 0x6a, .simple 0x0b] },
      { locals := #[], instrs := #[.localGet 0, .i32Const 5, .simple 0x6a, .simple 0x0b] },
      -- fn 3 calls fn 1; fn 4 calls fn 2 (become identical in round 2 and cascade-merge!)
      { locals := #[], instrs := #[.localGet 0, .call 1, .i32Const 2, .simple 0x6c, .simple 0x0b] },
      { locals := #[], instrs := #[.localGet 0, .call 2, .i32Const 2, .simple 0x6c, .simple 0x0b] }
    ]
    exports := #[{ name := "entry", kind := .func, index := 0 }]
  }
  let mergedElem := Wasm.mergeDuplicateFunctions elemMergeMod
  r.checkEq "mergeDuplicateFunctions merges elem duplicates + cascades callers (5 -> 3 funcs)"
    mergedElem.codes.size 3
  let elemSlotCount := match mergedElem.elements[0]! with
    | .activeFuncs _ fidxs => fidxs.size
    | _ => 0
  r.checkEq "mergeDuplicateFunctions preserves distinct elem table slot count (2 slots)" elemSlotCount 2
  r.check "mergeDuplicateFunctions elem-merged module passes wasm-validate"
    (← validateWasmBytes (Wasm.encodeModule mergedElem))

  -- 8h. lowMemoryUnused offset folding (i32 & i64) + safeHeap guard + zero-local & seenRead guard
  let lowMemIn : Array Wasm.Instr := #[
    .localGet 0, .i64Const 16, .simple 0x7c, .memOp 0x29 { align := 3, offset := 8 }, .simple 0x0b
  ]
  let lowMemFolded := Wasm.optimizeInstrs lowMemIn true true
  let lowMemOk := match lowMemFolded.toList with
    | [.localGet 0, .memOp 0x29 ma, .simple 0x0b] => ma.offset == 24 && ma.align == 3
    | _ => false
  r.check "optimizeInstrs(lowMemoryUnused=true, isMemory64=true) folds +16 into offset 8 -> 24" lowMemOk
  let lowMemOff := Wasm.optimizeInstrs lowMemIn false true
  r.check "optimizeInstrs(lowMemoryUnused=false) leaves +16 unfolded"
    (lowMemOff.size == 5)
  let zeroLocBody : Wasm.FuncBody := {
    locals := #[{ count := 1, valType := .i64 }]
    instrs := #[
      .block .empty, .i64Const 0, .localSet 1, .simple 0x0b,
      .localGet 1, .localGet 0, .simple 0x7c, .simple 0x0b
    ]
  }
  let zeroLocOut := Wasm.simplifyLocalsAndCoalesce { params := #[.i64], results := #[.i64] } zeroLocBody
  r.check "simplifyLocalsAndCoalesce folds zero-only non-param local across blocks"
    (!(zeroLocOut.instrs.any fun ins => match ins with | .localGet 1 => true | _ => false) &&
     (zeroLocOut.instrs.any fun ins => match ins with | .i64Const 0 => true | _ => false))
  let readBeforeWriteBody : Wasm.FuncBody := {
    locals := #[{ count := 1, valType := .i32 }]
    instrs := #[
      .localGet 1, .i32Const 5, .localSet 1, .localGet 1, .simple 0x6a, .simple 0x0b
    ]
  }
  let rbwOut := Wasm.simplifyLocalsAndCoalesce { params := #[], results := #[.i32] } readBeforeWriteBody
  r.check "simplifyLocalsAndCoalesce seenRead guard preserves pre-init read of default-zero local"
    (match rbwOut.instrs[0]! with | .localGet 1 => true | _ => false)

  -- 8i. reorderFunctionsByFrequency places hottest callee at lowest defined index & remaps name section
  let mut rfTypes : Array Nat := #[]
  let mut rfCodes : Array Wasm.FuncBody := #[]
  let mut entryCalls : Array Wasm.Instr := #[]
  -- 130 defined functions: fn 129 is called 10 times; all others 0 times
  for _ in [:10] do entryCalls := entryCalls.push (.call 129)
  entryCalls := entryCalls.push (.simple 0x0b)
  rfTypes := rfTypes.push 0
  rfCodes := rfCodes.push { locals := #[], instrs := entryCalls }
  for _ in [1:130] do
    rfTypes := rfTypes.push 0
    rfCodes := rfCodes.push { locals := #[], instrs := #[.simple 0x0b] }
  let rfMod : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[] }]
    funcTypes := rfTypes
    codes := rfCodes
    exports := #[{ name := "main", kind := .func, index := 0 }]
  }
  let rfOpt := Wasm.reorderFunctionsByFrequency rfMod
  let mainNewIdx := (rfOpt.getExport? "main").map (·.index) |>.getD 999
  r.check "reorderFunctionsByFrequency moves hottest callee (fn 129 -> idx 0) & remaps calls"
    (match rfOpt.codes[mainNewIdx]!.instrs[0]! with | .call 0 => true | _ => false)
  r.check "reorderFunctionsByFrequency passes wasm-validate"
    (← validateWasmBytes (Wasm.encodeModule rfOpt))

/-- Section 9: Formalization-driven hardening & upstream Emscripten 7.0.3 bug regression suite. -/
def testFormalizationHardening (r : TestRunner) : IO Unit := do
  -- 9a. RFC 4648 §3.2 base64Decode mid-stream & misplaced padding rejection
  r.check "base64Decode rejects mid-stream padding 'AA==AA=='"
    (Encoding.base64Decode "AA==AA==" |>.isNone)
  r.check "base64Decode rejects misplaced padding 'A=AA'"
    (Encoding.base64Decode "A=AA" |>.isNone)
  r.check "base64Decode rejects leading padding '=AAA'"
    (Encoding.base64Decode "=AAA" |>.isNone)
  r.check "base64Decode rejects non-terminal 'AA=A'"
    (Encoding.base64Decode "AA=A" |>.isNone)
  r.check "base64Decode accepts valid terminal padding 'AA=='"
    ((Encoding.base64Decode "AA==").map (·.toList) == some [0])
  r.check "base64Decode accepts valid terminal padding 'AAA='"
    ((Encoding.base64Decode "AAA=").map (·.toList) == some [0, 0])

  -- 9b. All 4 upstream tools/response_file.py round-trip failure cases
  let rspEdgeCases : Array String := #[
    "", "foo 'bar'", "a\tb", "hello\nworld", "a\\b\"c 'd'\te\nf"
  ]
  for tc in rspEdgeCases do
    let esc := escapeResponseArg tc
    let parsedOk := match shlexSplit esc with
      | .ok toks => toks == #[tc]
      | .error _ => false
    r.check s!"response file round-trip preserves {repr tc}" parsedOk

  -- 9c. Non-ASCII sourceMappingURL uses UTF-8 byte length (14) not char count (13) (upstream wasm-sourcemap.py:163 bug)
  let nonAsciiUrl := "café.wasm.map"
  r.checkEq "non-ASCII URL char length is 13" nonAsciiUrl.length 13
  r.checkEq "non-ASCII URL UTF-8 byte size is 14" nonAsciiUrl.toUTF8.size 14
  let smSec := Wasm.encodeSourceMappingURLSection nonAsciiUrl
  -- Wrap in valid empty Wasm module and parse back via Wasm.parseModule
  let smModBytes := Wasm.wasmMagic ++ Wasm.wasmVersion ++ smSec
  match Wasm.parseModule smModBytes with
  | .ok m =>
    let found := m.customSections.find? (·.name == "sourceMappingURL")
    let decodedUrl := found.bind fun cs =>
      match Wasm.readString.run (Wasm.BinReader.ofBytes cs.payload) with
      | .ok (u, _) => some u
      | .error _ => none
    r.checkEq "encodeSourceMappingURLSection round-trips non-ASCII UTF-8 URL" decodedUrl (some nonAsciiUrl)
  | .error e =>
    r.check s!"encodeSourceMappingURLSection parses cleanly (got error: {e})" false

  -- 9d. Js.shortIdent & Wasm.shortIdent bucket transitions + reserved words (upstream acorn-optimizer.mjs:1434 bug)
  r.checkEq "Js.shortIdent 0 = a" (Js.shortIdent 0) "a"
  r.checkEq "Js.shortIdent 53 = $" (Js.shortIdent 53) "$"
  r.checkEq "Js.shortIdent 54 = aa" (Js.shortIdent 54) "aa"
  r.checkEq "Js.shortIdent (54 + 54*64) = aaa" (Js.shortIdent (54 + 54 * 64)) "aaa"
  r.checkEq "Wasm.shortIdent 0 = a" (Wasm.shortIdent 0) "a"
  r.checkEq "Wasm.shortIdent 53 = _" (Wasm.shortIdent 53) "_"
  r.checkEq "Wasm.shortIdent 54 = ab" (Wasm.shortIdent 54) "ab"
  r.check "Js.jsReservedNames guards 'null', 'true', 'false', 'class', 'const', 'eval'"
    (Js.jsReservedNames.contains "null" && Js.jsReservedNames.contains "true" &&
     Js.jsReservedNames.contains "false" && Js.jsReservedNames.contains "class" &&
     Js.jsReservedNames.contains "const" && Js.jsReservedNames.contains "eval")

  -- 9e. Official ports SHA-512 checksums present on icu & libmodplug
  let icuOk := (allOfficialPorts.find? (·.name == "icu")).map (·.sha512.length == 128) |>.getD false
  let modplugOk := (allOfficialPorts.find? (·.name == "libmodplug")).map (·.sha512.length == 128) |>.getD false
  r.check "Ports icu has 128-char SHA-512 checksum" icuOk
  r.check "Ports libmodplug has 128-char SHA-512 checksum" modplugOk

/-- Section 10: Regression tests for GitHub Issues #1 through #7. -/
def testIssues1To7Regression (r : TestRunner) : IO Unit := do
  let cfg ← Config.load
  let cache ← Cache.create cfg
  let baseSm ← SettingsManager.load cfg.emscriptenRoot

  -- Issue #1: `-lnodefs.js` must NOT pull in `libnodepath.js` unless `NODERAWFS=1`
  let sNodeFs := baseSm
    |>.setRaw "JS_LIBRARIES" (.list #["libnodefs.js"])
    |>.setRaw "NODERAWFS" (.int 0)
  let libsNodeFs := (Js.calculateLibraries sNodeFs (cfg.pathFromRoot "src")).map (fun p => pathBasename p.toString)
  r.check "Issue #1: -lnodefs.js links libnodefs.js without libnodepath.js"
    (libsNodeFs.contains "libnodefs.js" && !libsNodeFs.contains "libnodepath.js")
  let sNodeRaw := baseSm |>.setRaw "NODERAWFS" (.int 1)
  let libsNodeRaw := (Js.calculateLibraries sNodeRaw (cfg.pathFromRoot "src")).map (fun p => pathBasename p.toString)
  r.check "Issue #1: NODERAWFS=1 still links libnodepath.js"
    (libsNodeRaw.contains "libnodepath.js")

  -- Issue #3: JS numeric literals (`0o`, `0b`, `0x`, `.5`, `5.`, invalid numbers fail closed)
  r.checkEq "Issue #3: parseIntAuto 0o022 = 18" (parseIntAuto "0o022") (some 18)
  r.checkEq "Issue #3: parseIntAuto 0b101 = 5" (parseIntAuto "0b101") (some 5)
  r.checkEq "Issue #3: parseIntAuto 0o89 = none" (parseIntAuto "0o89") none
  r.checkEq "Issue #3: parseIntAuto 0b12 = none" (parseIntAuto "0b12") none
  r.checkEq "Issue #3: parseJsNumber? 0o022 = 18.0" (parseJsNumber? "0o022") (some 18.0)
  r.checkEq "Issue #3: parseJsNumber? 0b101 = 5.0" (parseJsNumber? "0b101") (some 5.0)
  r.checkEq "Issue #3: parseJsNumber? .5 = 0.5" (parseJsNumber? ".5") (some 0.5)
  r.checkEq "Issue #3: parseJsNumber? 5. = 5.0" (parseJsNumber? "5.") (some 5.0)
  r.checkEq "Issue #3: parseJsNumber? 5.e2 = 500.0" (parseJsNumber? "5.e2") (some 500.0)
  r.checkEq "Issue #3: parseJsNumber? 0o89 = none" (parseJsNumber? "0o89") none
  r.checkEq "Issue #3: parseFloat? '.' = none" (parseFloat? ".") none
  r.checkEq "Issue #3: parseFloat? '.e2' = none" (parseFloat? ".e2") none
  let badParse := match Js.parseJsProgram "var x = 0o89;" with
    | .error _ => true | .ok _ => false
  r.check "Issue #3: parseJsProgram rejects malformed numeric literal 0o89" badParse
  let evalNumOk ← do
    let env ← Js.JsScope.mkRoot
    Js.installStdJsBuiltins env
    let v ← Js.evalJsExprStr env "(0o022 === 18) && ((0o666 & ~0o022) === 420) && (0b101 === 5) && (.5 + 5. === 5.5)"
    pure v.isTruthy
  r.check "Issue #3: JS evaluator evaluates 0o022, 0o666 & ~0o022, 0b101, .5 + 5. accurately" evalNumOk

  -- Issue #4: Fail-closed JS AST optimizer passes reject malformed JS instead of returning input unchanged
  let badJs := "function broken( { return 1;"
  r.check "Issue #4: simplifyJsAstChecked fails closed on parse error"
    (match Js.simplifyJsAstChecked badJs with | .error _ => true | .ok _ => false)
  r.check "Issue #4: runJsDceChecked fails closed on parse error"
    (match Js.runJsDceChecked badJs with | .error _ => true | .ok _ => false)
  r.check "Issue #4: runHeapTransformChecked fails closed on parse error"
    (match Js.runHeapTransformChecked badJs .growableHeap with | .error _ => true | .ok _ => false)
  r.check "Issue #4: minifyJsAstChecked fails closed on parse error"
    (match Js.minifyJsAstChecked badJs with | .error _ => true | .ok _ => false)

  -- Issue #5: Compile flag parity (-mllvm -disable-lsr unconditional, -fignore-exceptions, no -mthread-model single)
  let sComp := baseSm |>.setRaw "DISABLE_EXCEPTION_CATCHING" (.int 1)
  let optsO0 : EmccOptions := {}
  let llvmO0 := getLlvmBackendFlags sComp
  r.check "Issue #5: getLlvmBackendFlags passes -mllvm -disable-lsr at -O0"
    (llvmO0.contains "-mllvm" && llvmO0.contains "-disable-lsr")
  let cflagsC := getCflags cfg cache sComp optsO0 false #[]
  r.check "Issue #5: getCflags includes -mllvm -disable-lsr and omits -mthread-model"
    (cflagsC.contains "-disable-lsr" && !cflagsC.contains "-mthread-model")
  r.check "Issue #5: getCflags omits -fvisibility=default for non-PIC builds"
    (!cflagsC.contains "-fvisibility=default")
  let cflagsCxx := getCflags cfg cache sComp optsO0 true #[]
  r.check "Issue #5: getCflags includes -fignore-exceptions for C++ without exceptions"
    (cflagsCxx.contains "-fignore-exceptions")

  -- Issue #6: Single-caller structured-CFG inlining (if/else/return -> block/br) + 3-tier locality-preserving reorder
  let cfgCallee : Wasm.FuncBody := {
    locals := #[{ count := 1, valType := .i32 }]
    instrs := #[
      .localGet 0,
      .«if» .empty,
        .localGet 0, .i32Const 10, .simple 0x6a, .localSet 1,
        .localGet 1, .simple 0x0f, -- early return inside `if`!
      .simple 0x0b,
      .i32Const 7,
      .simple 0x0b
    ]
  }
  let cfgCaller : Wasm.FuncBody := {
    locals := #[]
    instrs := #[.localGet 0, .call 1, .i32Const 1, .simple 0x6a, .simple 0x0b]
  }
  let cfgMod : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    funcTypes := #[0, 0]
    codes := #[cfgCaller, cfgCallee]
    exports := #[{ name := "entry", kind := .func, index := 0 }]
  }
  let (cfgInl, cfgModSet) := Wasm.inlineSmallFunctionsTracked cfgMod 200 true
  let cfgGc := Wasm.gcDeadFunctions cfgInl
  r.check "Issue #6: single-caller structured-CFG callee is inlined and GC'd (2 -> 1 func)"
    (cfgModSet.contains 0 && cfgGc.codes.size == 1 &&
     !(cfgGc.codes[0]!.instrs.any fun ins => match ins with | .call _ => true | _ => false))
  r.check "Issue #6: single-caller structured-CFG inlined module passes wasm-validate"
    (← validateWasmBytes (Wasm.encodeModule cfgGc))

  -- Tier-2 locality preservation in reorderFunctionsByFrequency:
  -- 140 funcs: fn 139 called 10x (Tier 1), others 0x.
  -- Among Tier 2 funcs (indices >= 128), relative order must be ascending original index!
  let mut t2Types : Array Nat := #[]
  let mut t2Codes : Array Wasm.FuncBody := #[]
  let mut t2Entry : Array Wasm.Instr := #[]
  for _ in [:10] do t2Entry := t2Entry.push (.call 139)
  t2Entry := t2Entry.push (.simple 0x0b)
  t2Types := t2Types.push 0
  t2Codes := t2Codes.push { locals := #[], instrs := t2Entry }
  for k in [1:140] do
    t2Types := t2Types.push 0
    t2Codes := t2Codes.push { locals := #[], instrs := #[.i32Const (Int.ofNat k), .simple 0x1a, .simple 0x0b] }
  let t2Mod : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[] }]
    funcTypes := t2Types
    codes := t2Codes
    exports := #[{ name := "main", kind := .func, index := 0 }]
  }
  let t2Opt := Wasm.reorderFunctionsByFrequency t2Mod
  let t2Preserved := Id.run do
    let mut prev : Int := -1
    for ci in [128:140] do
      let ins0 : Option Wasm.Instr := t2Opt.codes[ci]!.instrs[0]?
      match ins0 with
      | some (.i32Const v) =>
        if v <= prev then return false
        prev := v
      | _ => return false
    return true
  r.check "Issue #6: reorderFunctionsByFrequency preserves wasm-ld link order in Tier 2" t2Preserved
  r.check "Issue #6: 3-tier reorderFunctionsByFrequency passes wasm-validate"
    (← validateWasmBytes (Wasm.encodeModule t2Opt))

  -- Issue #7: readEmscriptenAssetsVersion parses quoted emscripten-version.txt & detects absence
  let vDir ← IO.FS.createTempDir
  try
    r.checkEq "Issue #7: missing emscripten-version.txt returns none"
      (← readEmscriptenAssetsVersion vDir) none
    IO.FS.writeFile (vDir / "emscripten-version.txt") "\"7.0.3\"\n"
    r.checkEq "Issue #7: quoted emscripten-version.txt reads 7.0.3"
      (← readEmscriptenAssetsVersion vDir) (some "7.0.3")
  finally
    removeRecursive vDir

  -- Cold-cache libc-mt.a regression: Emscripten >= 7.0.2 embeds `em_thread_mailbox mailbox;` by value
  r.checkEq "Cold-cache libc-mt: embedded struct mailbox is not a pointer"
    (pthreadMailboxLineIsPointer "\tem_thread_mailbox mailbox;") false
  r.checkEq "Cold-cache libc-mt: embedded struct mailbox with /* * */ comment is not a pointer"
    (pthreadMailboxLineIsPointer "  em_thread_mailbox mailbox; /* * */") false
  r.checkEq "Cold-cache libc-mt: commented-out pointer mailbox is ignored"
    (pthreadMailboxLineIsPointer "  // struct em_task_queue* mailbox;") false
  r.checkEq "Cold-cache libc-mt: unrelated *_mailbox pointer is ignored"
    (pthreadMailboxLineIsPointer "  int *my_mailbox;") false
  r.checkEq "Cold-cache libc-mt: Emscripten 7.0.0 pointer mailbox detected (type* name)"
    (pthreadMailboxLineIsPointer "  em_task_queue* mailbox;") true
  r.checkEq "Cold-cache libc-mt: Emscripten 7.0.0 pointer mailbox detected (type *name)"
    (pthreadMailboxLineIsPointer "\tstruct em_task_queue *mailbox;") true
  let src703 :=
    "  unsigned char* block = emscripten_builtin_malloc(size);\n  if (!block) {\n    return EAGAIN;\n  }\n  memset(block, 0, zero_size);\n  _emscripten_thread_mailbox_init(new);\n"
  let hdr703 := "struct pthread {\n\tem_thread_mailbox mailbox;\n};\n"
  let (out703, warn703) := patchPthreadCreate src703 (some hdr703)
  r.checkEq "Cold-cache libc-mt: Emscripten 7.0.3 pthread_create.c left untouched" out703 src703
  r.checkEq "Cold-cache libc-mt: Emscripten 7.0.3 emits zero warnings" warn703 #[]
  let (outNone, warnNone) := patchPthreadCreate src703 none
  r.checkEq "Cold-cache libc-mt: missing pthread_impl.h fails safe (no !new->mailbox)" outNone src703
  r.checkEq "Cold-cache libc-mt: missing pthread_impl.h on 7.0.3 emits zero warnings" warnNone #[]
  let src700 :=
    "  unsigned char* block = emscripten_builtin_malloc(size);\n  memset(block, 0, zero_size);\n  _emscripten_thread_mailbox_init(new);\n"
  let hdr700 := "struct pthread {\n\tem_task_queue* mailbox;\n};\n"
  let (out700, warn700) := patchPthreadCreate src700 (some hdr700)
  r.check "Cold-cache libc-mt: Emscripten 7.0.0 injects if (!block)" (strContainsSubstr out700 "if (!block)")
  r.check "Cold-cache libc-mt: Emscripten 7.0.0 injects if (!new->mailbox)" (strContainsSubstr out700 "if (!new->mailbox)")
  r.checkEq "Cold-cache libc-mt: Emscripten 7.0.0 emits zero warnings" warn700 #[]

  -- Parallel system library compilation (`Process.lean`): bounds, EMCC_CORES, determinism, live pool
  r.checkEq "Parallel: parseEmccCores none falls back to detected cores" (parseEmccCores none 8) 8
  r.checkEq "Parallel: parseEmccCores none with 0 detected clamps to 1" (parseEmccCores none 0) 1
  r.checkEq "Parallel: parseEmccCores respects valid EMCC_CORES" (parseEmccCores (some " 4\n") 16) 4
  r.checkEq "Parallel: parseEmccCores ignores EMCC_CORES=0" (parseEmccCores (some "0") 6) 6
  r.checkEq "Parallel: parseEmccCores ignores invalid EMCC_CORES" (parseEmccCores (some "abc") 6) 6
  r.checkEq "Parallel: effectiveWorkerCount caps at numCommands" (effectiveWorkerCount 16 3) 3
  r.checkEq "Parallel: effectiveWorkerCount caps at maxJobs" (effectiveWorkerCount 4 100) 4
  r.checkEq "Parallel: effectiveWorkerCount handles 0 commands" (effectiveWorkerCount 4 0) 0
  r.checkEq "Parallel: effectiveWorkerCount clamps 0 maxJobs to 1" (effectiveWorkerCount 0 5) 1
  r.checkEq "Parallel: firstJobFailure? picks lowest index regardless of order"
    (firstJobFailure? #[(7, "late"), (2, "earliest"), (5, "mid")]) (some (2, "earliest"))
  r.checkEq "Parallel: firstJobFailure? empty returns none"
    (firstJobFailure? (#[] : Array (Nat × String))) none
  -- Live runCommandsParallel: empty, multi-job success creating unique files, and fail-fast error
  let parCfg ← Config.load
  let parDir ← IO.FS.createTempDir
  try
    runCommandsParallel parCfg #[] 4
    let mut parJobs : Array SubprocJob := #[]
    for i in [:8] do
      let outFile := parDir / s!"out_{i}.txt"
      parJobs := parJobs.push {
        cmd := "/bin/sh"
        args := #["-c", s!"printf 'ok_{i}' > '{outFile}'"]
      }
    runCommandsParallel parCfg parJobs 4
    let mut allCreated := true
    for i in [:8] do
      let txt ← IO.FS.readFile (parDir / s!"out_{i}.txt")
      if txt != s!"ok_{i}" then allCreated := false
    r.check "Parallel: runCommandsParallel executes all 8 concurrent jobs cleanly" allCreated
    -- Error path: one job fails, runCommandsParallel throws cleanly without dangling children
    let errJobs : Array SubprocJob := #[
      { cmd := "/bin/sh", args := #["-c", "true"] },
      { cmd := "/bin/sh", args := #["-c", "exit 7"] },
      { cmd := "/bin/sh", args := #["-c", "true"] }
    ]
    let mut caughtErr := false
    try
      runCommandsParallel parCfg errJobs 3
    catch e =>
      caughtErr := strContainsSubstr e.toString "returned 7"
    r.check "Parallel: runCommandsParallel reports failing exit code cleanly" caughtErr
  finally
    removeRecursive parDir

def validateWasmBytesWith (bytes : ByteArray) (extraArgs : Array String) : IO Bool := do
  let tmp ← IO.FS.createTempDir
  try
    let p := tmp / "check.wasm"
    IO.FS.writeBinFile p bytes
    let out ← IO.Process.output { cmd := "wasm-validate", args := extraArgs.push p.toString }
    return out.exitCode == 0
  finally
    removeRecursive tmp

def testLocalColoringTailCallAndElasticStack (r : TestRunner) : IO Unit := do
  -- 1. Pillar 1: LocalColoring coalesces disjoint-branch locals & protects zero-initialized reads
  let disjointFt : Wasm.FuncType := { params := #[.i32], results := #[.i32] }
  -- 8 non-param i32 locals (indices 1..8) used in 4 disjoint branches of an if-else chain + 1 live result local (index 9)
  let disjointBody : Wasm.FuncBody := {
    locals := #[{ count := 9, valType := .i32 }]
    instrs := #[
      .localGet 0, .i32Const 0, .simple 0x46, .«if» .empty,
        .localGet 0, .i32Const 10, .simple 0x6a, .localSet 1,
        .localGet 1, .i32Const 2, .simple 0x6c, .localSet 2,
        .localGet 2, .localSet 9,
      .simple 0x05,
        .localGet 0, .i32Const 1, .simple 0x46, .«if» .empty,
          .localGet 0, .i32Const 20, .simple 0x6a, .localSet 3,
          .localGet 3, .i32Const 3, .simple 0x6c, .localSet 4,
          .localGet 4, .localSet 9,
        .simple 0x05,
          .localGet 0, .i32Const 30, .simple 0x6a, .localSet 5,
          .localGet 5, .i32Const 4, .simple 0x6c, .localSet 6,
          .localGet 6, .localSet 7,
          .localGet 7, .localSet 8,
          .localGet 8, .localSet 9,
        .simple 0x0b,
      .simple 0x0b,
      .localGet 9, .simple 0x0b
    ]
  }
  let coloredBody := Wasm.colorFunctionLocals disjointFt disjointBody 2
  let newLocCount := (Wasm.unpackNonParamLocals coloredBody).size
  r.check s!"LocalColoring: shrank 9 disjoint locals to {newLocCount} (<= 3)" (newLocCount <= 3)
  let lcMod : Wasm.WasmModule := {
    types := #[disjointFt]
    funcTypes := #[0]
    exports := #[{ name := "f", kind := .func, index := 0 }]
    codes := #[coloredBody]
  }
  r.check "LocalColoring: disjoint-branch output passes wasm-validate"
    (← validateWasmBytes (Wasm.encodeModule lcMod))

  -- Zero-initialized local protection: local 1 written (42), local 2 NEVER written before read!
  -- local 1 & local 2 MUST NOT share a color, otherwise reading local 2 returns 42 instead of 0!
  let zeroInitBody : Wasm.FuncBody := {
    locals := #[{ count := 5, valType := .i32 }] -- locals 1..5
    instrs := #[
      .i32Const 42, .localSet 1,
      .localGet 1, .localSet 3,
      .localGet 3, .localSet 4,
      .localGet 4, .localSet 5,
      .localGet 2, -- MUST still read implicit 0!
      .localGet 5, .simple 0x6a,
      .simple 0x0b
    ]
  }
  let zColored := Wasm.colorFunctionLocals { params := #[.i32], results := #[.i32] } zeroInitBody 2
  let zMod : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    funcTypes := #[0]
    exports := #[{ name := "z", kind := .func, index := 0 }]
    codes := #[zColored]
  }
  r.check "LocalColoring: zero-init protected output passes wasm-validate"
    (← validateWasmBytes (Wasm.encodeModule zMod))
  -- Execute z(0) in Node to verify it returns 42 (0 + 42), NOT 84 (42 + 42)!
  let tmpZ ← IO.FS.createTempDir
  try
    let zp := tmpZ / "z.wasm"
    IO.FS.writeBinFile zp (Wasm.encodeModule zMod)
    let out ← IO.Process.output {
      cmd := "node"
      args := #["-e", s!"const fs=require('fs');const m=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync('{zp}')));console.log(m.exports.z(0));"]
    }
    r.checkEq "LocalColoring: zero-init local still evaluates to 0 (42 + 0 = 42)" (strTrim out.stdout) "42"
  finally
    removeRecursive tmpZ

  -- Bug B1 regression: `instrs[0]` is a `.block .empty` opener (previously collided with function frame key `0` in `endOf`)!
  -- If `br_if 0` inside `instrs[0]` wrongly gets CFG edge to func end instead of block end, locals 1..4 get falsely coalesced!
  let b1Body : Wasm.FuncBody := {
    locals := #[{ count := 4, valType := .i32 }] -- locals 1..4
    instrs := #[
      .block .empty,
        .i32Const 111, .localSet 1,
        .i32Const 222, .localSet 2,
        .localGet 0, .brIf 0,
        .i32Const 333, .localSet 1,
        .i32Const 444, .localSet 2,
      .simple 0x0b,
      .localGet 2, .localSet 3,
      .localGet 1, .localSet 4,
      .localGet 4,
      .simple 0x0b
    ]
  }
  let b1Colored := Wasm.colorFunctionLocals { params := #[.i32], results := #[.i32] } b1Body 1
  let b1OrigMod : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    funcTypes := #[0]
    exports := #[{ name := "f", kind := .func, index := 0 }]
    codes := #[b1Body]
  }
  let b1ColMod : Wasm.WasmModule := { b1OrigMod with codes := #[b1Colored] }
  r.check "LocalColoring (B1): block-at-index-0 colored module passes wasm-validate"
    (← validateWasmBytes (Wasm.encodeModule b1ColMod))
  let tmpB1 ← IO.FS.createTempDir
  try
    let pOrig := tmpB1 / "orig.wasm"
    let pCol := tmpB1 / "col.wasm"
    IO.FS.writeBinFile pOrig (Wasm.encodeModule b1OrigMod)
    IO.FS.writeBinFile pCol (Wasm.encodeModule b1ColMod)
    let out ← IO.Process.output {
      cmd := "node"
      args := #["-e", s!"const fs=require('fs');const o=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync('{pOrig}'))).exports.f;const c=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync('{pCol}'))).exports.f;console.log([o(0),o(1),c(0),c(1)].join(','));"]
    }
    r.checkEq "LocalColoring (B1): block-at-index-0 preserves exact outputs (333,111)"
      (strTrim out.stdout) "333,111,333,111"
  finally
    removeRecursive tmpB1

  -- 2. Pillar 2: TailCallOpt direct, indirect, verified __stack_pointer hoist, escaping rejection, B2 non-SP rejection, B3 intervening call rejection, and try-body rejection
  let tcFt : Wasm.FuncType := { params := #[.i32], results := #[.i32] }
  -- Function 0: direct tail call `call 1; return`
  -- Function 1: shadow-SP non-escaping frame with tail call `call 0; local.set 2; sp += 16; local.get 2; return`
  -- Function 2: escaping shadow-SP frame (`local.get 1` passed as arg to `call 0`) -> MUST NOT hoist!
  -- Function 3: `try { call 0; return } catch_all { ... }` -> MUST NOT promote!
  -- Function 4 (B3): intervening non-tail call (`call 0`) before tail call -> MUST NOT hoist!
  let tcMod0 : Wasm.WasmModule := {
    types := #[tcFt]
    funcTypes := #[0, 0, 0, 0, 0]
    globals := #[{ valType := .i32, mutable := true, init := #[.i32Const 4096, .simple 0x0b] }]
    memories := #[{ flags := 0, initial := 1 }]
    exports := #[
      { name := "__stack_pointer", kind := .global, index := 0 },
      { name := "f0", kind := .func, index := 0 },
      { name := "f1", kind := .func, index := 1 },
      { name := "f2", kind := .func, index := 2 },
      { name := "f4", kind := .func, index := 4 }
    ]
    codes := #[
      -- f0: direct tail call to f1
      { locals := #[], instrs := #[.localGet 0, .call 1, .simple 0x0f, .simple 0x0b] },
      -- f1: non-escaping shadow-SP frame of 16 bytes + tail call to f0
      { locals := #[{ count := 2, valType := .i32 }]
        instrs := #[
          .globalGet 0, .i32Const 16, .simple 0x6b, .localTee 1, .globalSet 0,
          .localGet 1, .i32Const 7, .memOp 0x36 { align := 2, offset := 0 },
          .localGet 1, .memOp 0x28 { align := 2, offset := 0 },
          .call 0, .localSet 2,
          .localGet 1, .i32Const 16, .simple 0x6a, .globalSet 0,
          .localGet 2, .simple 0x0f, .simple 0x0b
        ] },
      -- f2: escaping shadow-SP (passes `local.get 1` directly into `call 0`!)
      { locals := #[{ count := 2, valType := .i32 }]
        instrs := #[
          .globalGet 0, .i32Const 16, .simple 0x6b, .localTee 1, .globalSet 0,
          .localGet 1, .call 0, .localSet 2,
          .localGet 1, .i32Const 16, .simple 0x6a, .globalSet 0,
          .localGet 2, .simple 0x0f, .simple 0x0b
        ] },
      -- f3: call inside tryLegacy body -> must NOT promote
      { locals := #[], instrs := #[
          .tryLegacy .empty, .localGet 0, .call 0, .simple 0x0f,
          .simple 0x19, .i32Const 0, .simple 0x0f, .simple 0x0b,
          .i32Const 0, .simple 0x0b
        ] },
      -- f4 (B3): intervening non-tail call (e.g. emscripten_stack_get_current) before tail call -> MUST NOT hoist!
      { locals := #[{ count := 2, valType := .i32 }]
        instrs := #[
          .globalGet 0, .i32Const 16, .simple 0x6b, .localTee 1, .globalSet 0,
          .i32Const 0, .call 0,
          .call 0, .localSet 2,
          .localGet 1, .i32Const 16, .simple 0x6a, .globalSet 0,
          .localGet 2, .simple 0x0f, .simple 0x0b
        ] }
    ]
  }
  let tcMod1 := Wasm.applyTailCallOptPass tcMod0 true
  r.check "TailCallOpt: direct call promoted to return_call"
    (tcMod1.codes[0]!.instrs.any fun i => match i with | .returnCall 1 => true | _ => false)
  r.check "TailCallOpt: verified __stack_pointer non-escaping epilogue hoisted + promoted to return_call"
    (tcMod1.codes[1]!.instrs.any fun i => match i with | .returnCall 0 => true | _ => false)
  r.check "TailCallOpt: escaping shadow-SP NOT unsafely hoisted"
    (!(tcMod1.codes[2]!.instrs.any fun i => match i with | .returnCall _ => true | _ => false))
  r.check "TailCallOpt: call inside tryLegacy body NOT promoted"
    (!(tcMod1.codes[3]!.instrs.any fun i => match i with | .returnCall _ => true | _ => false))
  r.check "TailCallOpt (B3): intervening non-tail call rejects SP hoisting"
    (!(tcMod1.codes[4]!.instrs.any fun i => match i with | .returnCall _ => true | _ => false))
  -- Bug B2 regression: same module WITHOUT `"__stack_pointer"` export/name MUST NOT hoist global 0!
  let tcModNoSpName : Wasm.WasmModule := { tcMod0 with exports := tcMod0.exports.filter (·.name != "__stack_pointer") }
  let tcModNoSpOut := Wasm.applyTailCallOptPass tcModNoSpName true
  r.check "TailCallOpt (B2): unverified mutable global 0 is NEVER hoisted"
    (!(tcModNoSpOut.codes[1]!.instrs.any fun i => match i with | .returnCall _ => true | _ => false))
  r.check "TailCallOpt: output passes wasm-validate --enable-tail-call --enable-exceptions"
    (← validateWasmBytesWith (Wasm.encodeModule tcMod1) #["--enable-tail-call", "--enable-exceptions"])

  -- 3. Pillar 3: ElasticStack Tarjan SCC surgical targeting + runtime validation + execution at depth 5000 (D=8!)
  -- Module with:
  --   func 0 (entry, acyclic caller): calls func 1
  --   func 1 (rec_a, cyclic SCC): if n <= 0 return leaf(0); else return n + rec_b(n - 1)
  --   func 2 (rec_b, cyclic SCC): if n <= 0 return leaf(0); else return n + rec_a(n - 1)
  --   func 3 (leaf, acyclic leaf): returns x + 0
  let esMod0 : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    funcTypes := #[0, 0, 0, 0]
    memories := #[{ flags := 0, initial := 1 }]
    exports := #[
      { name := "memory", kind := .memory, index := 0 },
      { name := "entry", kind := .func, index := 0 },
      { name := "rec_a", kind := .func, index := 1 },
      { name := "leaf", kind := .func, index := 3 }
    ]
    codes := #[
      -- 0: entry(n) = rec_a(n)
      { locals := #[], instrs := #[.localGet 0, .call 1, .simple 0x0b] },
      -- 1: rec_a(n) = if n <= 0 then leaf(0) else n + rec_b(n - 1)
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» (.valType .i32),
            .i32Const 0, .call 3,
          .simple 0x05,
            .localGet 0, .localGet 0, .i32Const 1, .simple 0x6b, .call 2, .simple 0x6a,
          .simple 0x0b, .simple 0x0b
        ] },
      -- 2: rec_b(n) = if n <= 0 then leaf(0) else n + rec_a(n - 1)
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» (.valType .i32),
            .i32Const 0, .call 3,
          .simple 0x05,
            .localGet 0, .localGet 0, .i32Const 1, .simple 0x6b, .call 1, .simple 0x6a,
          .simple 0x0b, .simple 0x0b
        ] },
      -- 3: leaf(x) = x
      { locals := #[], instrs := #[.localGet 0, .simple 0x0b] }
    ]
  }
  let esCfg : Wasm.ElasticStackConfig := { segmentDepth := 8, slabBytes := 65536, maxBytes := 4194304, validate := true }
  let esRes := Wasm.applyElasticStackPass esMod0 esCfg
  r.checkEq "ElasticStack: Tarjan SCC instruments ONLY cyclic {rec_a, rec_b} (count=2)" esRes.instrumentedCount 2
  r.check "ElasticStack: entry (acyclic caller) NOT in targetSet" (!esRes.targetSet.contains 0)
  r.check "ElasticStack: rec_a in targetSet" (esRes.targetSet.contains 1)
  r.check "ElasticStack: rec_b in targetSet" (esRes.targetSet.contains 2)
  r.check "ElasticStack: leaf (acyclic leaf) NOT in targetSet" (!esRes.targetSet.contains 3)
  r.check "ElasticStack: verified translation validator passed" esRes.validated
  r.check "ElasticStack: appended private memory 1" (esRes.wasmModule.memories.size == 2)
  let esBytes := Wasm.encodeModule esRes.wasmModule
  r.check "ElasticStack: output passes wasm-validate --enable-multi-memory"
    (← validateWasmBytesWith esBytes #["--enable-multi-memory"])

  -- Execute depth 5000 (625 spilled segments at D=8!) in Node with tight stack!
  let tmpE ← IO.FS.createTempDir
  try
    let ep := tmpE / "es.wasm"
    IO.FS.writeBinFile ep esBytes
    let out ← IO.Process.output {
      cmd := "node"
      args := #["--stack-size=384", "-e",
        s!"const fs=require('fs');const m=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync('{ep}')));console.log(m.exports.entry(5000)+','+m.exports.rec_a(5000)+','+m.exports.leaf(99));"]
    }
    r.checkEq "ElasticStack: depth 5000 (625 spills) via entry & direct export returns exact sum"
      (strTrim out.stdout) "12502500,12502500,99"
  finally
    removeRecursive tmpE

  -- Bug B6 regression: multi-value `(i32, i32)` recursive callee must NOT clobber shared scratch local!
  let mvMod0 : Wasm.WasmModule := {
    types := #[
      { params := #[.i32], results := #[.i32] },
      { params := #[.i32], results := #[.i32, .i32] },
      { params := #[], results := #[.i32, .i32] }
    ]
    funcTypes := #[0, 1]
    memories := #[{ flags := 0, initial := 1 }]
    exports := #[{ name := "entry", kind := .func, index := 0 }]
    codes := #[
      -- 0: entry(n) -> let (a, b) = pair_rec(n); return a * 1000 + b
      { locals := #[{ count := 2, valType := .i32 }]
        instrs := #[
          .localGet 0, .call 1, .localSet 2, .localSet 1,
          .localGet 1, .i32Const 1000, .simple 0x6c, .localGet 2, .simple 0x6a, .simple 0x0b
        ] },
      -- 1: pair_rec(n) -> if n <= 0 return (100, 200) else let (a,b) = pair_rec(n-1); return (a+10, b+10)
      { locals := #[{ count := 2, valType := .i32 }]
        instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» (.typeIdx 2),
            .i32Const 100, .i32Const 200,
          .simple 0x05,
            .localGet 0, .i32Const 1, .simple 0x6b, .call 1, .localSet 2, .localSet 1,
            .localGet 1, .i32Const 10, .simple 0x6a,
            .localGet 2, .i32Const 10, .simple 0x6a,
          .simple 0x0b, .simple 0x0b
        ] }
    ]
  }
  let mvRes := Wasm.applyElasticStackPass mvMod0 { segmentDepth := 4, slabBytes := 65536, maxBytes := 4194304, validate := true }
  r.check s!"ElasticStack (B6): multi-value (i32,i32) validated (err={mvRes.error?})" (mvRes.validated && mvRes.error?.isNone)
  let tmpB6 ← IO.FS.createTempDir
  try
    let pOrig := tmpB6 / "orig.wasm"
    let pEs := tmpB6 / "es.wasm"
    IO.FS.writeBinFile pOrig (Wasm.encodeModule mvMod0)
    IO.FS.writeBinFile pEs (Wasm.encodeModule mvRes.wasmModule)
    let out ← IO.Process.output {
      cmd := "node"
      args := #["-e", s!"const fs=require('fs');const o=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync('{pOrig}'))).exports.entry;const e=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync('{pEs}'))).exports.entry;console.log([o(2),o(10),e(2),e(10)].join(','));"]
    }
    r.checkEq "ElasticStack (B6): multi-value (i32,i32) matches uninstrumented (120220,200300)"
      (strTrim out.stdout) "120220,200300,120220,200300"
  finally
    removeRecursive tmpB6

  -- Bug B8 regression: `buildEnsureHelperBody` traps cleanly via `unreachable` (NOT OOB!) when
  -- `0 < availPages < pagesNeeded` or `gSp + needed` overflows u32!
  let ensureBody := Wasm.buildEnsureHelperBody 0 0 1 1 2 -- slab=1 page, max=2 pages
  let b8Mod : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[] }]
    funcTypes := #[0]
    memories := #[{ flags := 0, initial := 0 }]
    globals := #[
      { valType := .i32, mutable := true, init := #[.i32Const 65536, .simple 0x0b] }, -- gSp = 64KiB
      { valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] }      -- gLimit = 0
    ]
    exports := #[{ name := "ensure", kind := .func, index := 0 }]
    codes := #[ensureBody]
  }
  let tmpB8 ← IO.FS.createTempDir
  try
    let pB8 := tmpB8 / "b8.wasm"
    IO.FS.writeBinFile pB8 (Wasm.encodeModule b8Mod)
    let out ← IO.Process.output {
      cmd := "node"
      args := #["-e", s!"const fs=require('fs');const e=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync('{pB8}'))).exports.ensure;let r1='ok',r2='ok';try\{e(131072);}catch(err)\{r1=err.message;}try\{e(-1);}catch(err)\{r2=err.message;}console.log(r1+'|'+r2);"]
    }
    r.checkEq "ElasticStack (B8): ensureHelper traps via unreachable on capacity & u32 overflow"
      (strTrim out.stdout) "unreachable|unreachable"
  finally
    removeRecursive tmpB8

  -- Bug B11 regression: fail closed on `.callRef` and non-`activeFuncs` element segments
  let b11CallRefMod : Wasm.WasmModule := {
    esMod0 with
    codes := esMod0.codes.push { locals := #[], instrs := #[.refNull (-16), .callRef 0, .simple 0x0b] }
    funcTypes := esMod0.funcTypes.push 0
  }
  let b11CallRefRes := Wasm.applyElasticStackPass b11CallRefMod esCfg
  r.check "ElasticStack (B11): call_ref fails closed with error?" b11CallRefRes.error?.isSome
  let b11ElemMod : Wasm.WasmModule := {
    esMod0 with
    elements := #[.passiveFuncs 0x00 #[0]]
  }
  let b11ElemRes := Wasm.applyElasticStackPass b11ElemMod esCfg
  r.check "ElasticStack (Phase1 #29): structured passiveFuncs element segment succeeds & validates"
    (b11ElemRes.error?.isNone && b11ElemRes.validated)

  -- Bug R2-5 regression: throw-only Legacy-EH module (imported tag + `.throw 0`, NO `tryLegacy`)
  -- MUST NOT emit `exnref` globals or `try_table` and MUST pass Legacy-EH `wasm-validate`!
  let r25Mod : Wasm.WasmModule := {
    types := #[
      { params := #[.i32], results := #[] },
      { params := #[.i32], results := #[.i32] }
    ]
    imports := #[{ module := "env", field := "__cpp_exception", desc := .tag { attr := 0, typeIdx := 0 } }]
    funcTypes := #[1]
    memories := #[{ flags := 0, initial := 1 }]
    exports := #[{ name := "rec_throw", kind := .func, index := 0 }]
    codes := #[{
      locals := #[]
      instrs := #[
        .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty,
          .i32Const 99, .throw 0,
        .simple 0x0b,
        .localGet 0, .i32Const 1, .simple 0x6b, .call 0, .i32Const 1, .simple 0x6a, .simple 0x0b
      ]
    }]
  }
  let r25Res := Wasm.applyElasticStackPass r25Mod { segmentDepth := 8, validate := true, useLegacyExceptions := some true }
  r.check "ElasticStack (R2-5): throw-only Legacy EH validated" (r25Res.validated && r25Res.error?.isNone)
  r.check "ElasticStack (R2-5): throw-only Legacy EH emits ZERO exnref globals"
    (!(r25Res.wasmModule.globals.any fun g => g.valType == .exnref))
  r.check "ElasticStack (R2-5): throw-only Legacy EH emits ZERO try_table instructions"
    (!(r25Res.wasmModule.codes.any fun c => c.instrs.any fun i => match i with | .tryTable _ _ => true | _ => false))
  r.check "ElasticStack (R2-5): throw-only Legacy EH passes wasm-validate --enable-multi-memory --enable-exceptions"
    (← validateWasmBytesWith (Wasm.encodeModule r25Res.wasmModule) #["--enable-multi-memory", "--enable-exceptions"])

  -- Bug R2-6.2 regression: TailCallOpt MUST reject non-returning `if (cond) { call 0; spRestore; }` falling through to a later tail call!
  let r262Instrs : Array Wasm.Instr := #[
    .globalGet 0, .i32Const 16, .simple 0x6b, .localTee 1, .globalSet 0,
    .localGet 0, .«if» .empty,
      .i32Const 0, .call 0, .localSet 2,
      .localGet 1, .i32Const 16, .simple 0x6a, .globalSet 0,
      .localGet 2, .simple 0x1a, -- drop; falls through to later tail call!
    .simple 0x0b,
    .localGet 0, .call 0, .localSet 2,
    .localGet 1, .i32Const 16, .simple 0x6a, .globalSet 0,
    .localGet 2, .simple 0x0f, .simple 0x0b
  ]
  r.check "TailCallOpt (R2-6.2): non-returning if-guarded call+spRestore rejected by detectNonEscapingShadowSp"
    ((Wasm.detectNonEscapingShadowSp r262Instrs 0).isNone)

  -- Maintainability #2 regression: import calls in uninstrumented callers (`main`) are NOT wrapped!
  let impMod : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    imports := #[{ module := "env", field := "host_fn", desc := .func 0 }]
    funcTypes := #[0, 0]
    memories := #[{ flags := 0, initial := 1 }]
    exports := #[{ name := "main_uninst", kind := .func, index := 1 }]
    codes := #[
      -- func 1 (uninstrumented): calls import 0 directly AND calls rec func 2
      { locals := #[], instrs := #[.localGet 0, .call 0, .call 2, .simple 0x0b] },
      -- func 2 (cyclic target): calls import 0 AND recurses
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» (.valType .i32),
            .localGet 0, .call 0,
          .simple 0x05,
            .localGet 0, .i32Const 1, .simple 0x6b, .call 2, .i32Const 1, .simple 0x6a,
          .simple 0x0b, .simple 0x0b
        ] }
    ]
  }
  let impRes := Wasm.applyElasticStackPass impMod esCfg
  r.check "ElasticStack (Maint #2): uninstrumented caller keeps direct import call 0 unwrapped"
    (impRes.wasmModule.codes[0]!.instrs.any fun i => match i with | .call 0 => true | _ => false)
  r.check "ElasticStack (Maint #2): cyclic target redirects import call 0 to depthIsoWrap"
    (!(impRes.wasmModule.codes[1]!.instrs.any fun i => match i with | .call 0 => true | _ => false))

  -- R3-1 regression: Legacy EH `try { throw 0 } catch_all { local.get 0; br_if 0; i32.const 0; call_indirect 0 0; rethrow 0 } end`
  -- With `d ≥ relDepth` fixed, `br_if 0` restores `gDepth := entryDepthLocal + 1` so rec(50000) spills cleanly under 384 KiB!
  let r31Mod : Wasm.WasmModule := {
    types := #[
      { params := #[.i32], results := #[.i32] }, -- type 0: (i32) -> (i32)
      { params := #[], results := #[] }         -- type 1: () -> () (tag)
    ]
    funcTypes := #[0, 0] -- func 0 = rec, func 1 = dummy indirect callee
    tables := #[{ elemType := .funcref, limits := { flags := 0, initial := 1 } }]
    memories := #[{ flags := 0, initial := 1 }]
    tags := #[{ attr := 0, typeIdx := 1 }]
    elements := #[.activeFuncs #[.i32Const 0, .simple 0x0b] #[1]]
    exports := #[{ name := "rec", kind := .func, index := 0 }]
    codes := #[
      -- func 0: if n <= 0 return 0; try { throw 0 } catch_all { if (n != 0) br 0; call_indirect 0 0; drop; rethrow 0 } end; return rec(n - 1) + 1
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» (.valType .i32),
            .i32Const 0, .simple 0x0f,
          .simple 0x0b,
          .tryLegacy .empty,
            .throw 0,
          .simple 0x19,
            .localGet 0, .brIf 0,
            .i32Const 0, .i32Const 0, .callIndirect 0 0, .simple 0x1a,
            .rethrow 0,
          .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 0, .i32Const 1, .simple 0x6a,
          .simple 0x0b
        ] },
      -- func 1: identity
      { locals := #[], instrs := #[.localGet 0, .simple 0x0b] }
    ]
  }
  let r31Res := Wasm.applyElasticStackPass r31Mod { segmentDepth := 8, slabBytes := 65536, maxBytes := 8388608, useLegacyExceptions := some true }
  r.check "ElasticStack (R3-1): Legacy EH catch_all br_if 0 + call_indirect validated" r31Res.validated
  let tmpR31 ← IO.FS.createTempDir
  try
    let p31 := tmpR31 / "r31.wasm"
    IO.FS.writeBinFile p31 (Wasm.encodeModule r31Res.wasmModule)
    let out ← IO.Process.output {
      cmd := "node"
      args := #["--stack-size=384", "-e", s!"const fs=require('fs');const m=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync('{p31}')));console.log(m.exports.rec(50000));"]
    }
    r.checkEq "ElasticStack (R3-1): catch_all br_if 0 survives rec(50000) under 384 KiB stack"
      (strTrim out.stdout) "50000"
  finally
    removeRecursive tmpR31

  -- R3-1 companion unit check: nested `try ... delegate 0` decrements `relDepth`, and mixed `br_table` re-zeroes after `.loop`
  let r31Ctx : Wasm.ElasticEmitCtx := {
    spillMemIdx := 1, gState := 1, gDepth := 0, gIsLeaf := 5,
    callIdxLocal := 0, isLeafLocal := 1, entryDepthLocal := 2, unwindFid := 99,
    retTmpFor := fun _ _ => 0, blockTypeFor := fun _ => .empty,
    exnMode := .legacy #[(0, #[])] 7, exportWrapOf := {}
  }
  let delArm : Array Wasm.Instr := #[
    .tryLegacy .empty, .simple 0x01, .delegate 0,
    .br 0, -- at relDepth == 0 after delegate, MUST restore gDepth before br 0!
    .i32Const 0, .callIndirect 0 0, .rethrow 0
  ]
  let delOut := Wasm.isolateCallsForRethrow r31Ctx delArm
  let brPos? := delOut.findIdx? fun i => match i with | .br 0 => true | _ => false
  r.check "ElasticStack (R3-1): .delegate decrements relDepth so subsequent br 0 restores gDepth"
    (match brPos? with | some idx => idx >= 1 && (match delOut[idx - 1]! with | .globalSet 0 => true | _ => false) | none => false)

  let mixLoopArm : Array Wasm.Instr := #[
    .loop .empty,
      .i32Const 0, .callIndirect 0 0, .simple 0x1a,
      .i32Const 0, .brTable #[0, 1] 0, -- 0=inner loop (< 1), 1=exiting tryLegacy (>= 1)
    .simple 0x0b,
    .rethrow 0
  ]
  let mixOut := Wasm.isolateCallsForRethrow r31Ctx mixLoopArm
  let loopPos? := mixOut.findIdx? fun i => match i with | .loop _ => true | _ => false
  r.check "ElasticStack (R3-1): mixed br_table re-zeroes gDepth right after inner .loop header"
    (match loopPos? with
     | some idx => idx + 2 < mixOut.size &&
       (match mixOut[idx + 1]!, mixOut[idx + 2]! with | .i32Const 0, .globalSet 0 => true | _, _ => false)
     | none => false)

  -- R3-2 regression: validateElasticStructural MUST reject in-bounds export with mismatched FuncType!
  let r32Orig : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }, { params := #[], results := #[] }]
    funcTypes := #[0, 1]
    memories := #[{ flags := 0, initial := 1 }]
    exports := #[{ name := "rec", kind := .func, index := 0 }]
    codes := #[
      { locals := #[], instrs := #[.localGet 0, .i32Const 0, .simple 0x4c, .«if» (.valType .i32), .i32Const 0, .simple 0x05, .localGet 0, .i32Const 1, .simple 0x6b, .call 0, .simple 0x0b, .simple 0x0b] },
      { locals := #[], instrs := #[.simple 0x0b] }
    ]
  }
  let r32Res := Wasm.applyElasticStackPass r32Orig esCfg
  r.check "ElasticStack (R3-2): valid transformed module passes validateElasticStructural"
    (Wasm.validateElasticStructural r32Orig r32Res.wasmModule)
  let r32Corrupt : Wasm.WasmModule := {
    r32Res.wasmModule with
    exports := #[{ name := "rec", kind := .func, index := 1 }] -- in-bounds index 1, but wrong FuncType () -> ()!
  }
  r.check "ElasticStack (R3-2): validateElasticStructural rejects in-bounds export with mismatched FuncType"
    (!(Wasm.validateElasticStructural r32Orig r32Corrupt))

  -- 4. CLI & Settings parsing for opt-in defaults and explicit configurable flags
  let cfg ← Config.load
  let diag ← DiagnosticsState.init "emcc"
  let sm ← SettingsManager.load cfg.emscriptenRoot
  -- Default `-O2 -mtail-call` MUST leave all 3 new passes OFF (zero silent behavior changes!)
  let parsedDefault ← parseArguments cfg diag {} sm #["-O2", "-mtail-call", "test.c"]
  r.checkEq "Settings: WASM_LOCAL_COLORING defaults to 0 (opt-in)" (parsedDefault.settings.getInt "WASM_LOCAL_COLORING") 0
  r.check "Settings: -mtail-call alone does NOT activate WASM_TAIL_CALL" (!(parsedDefault.settings.getBool "WASM_TAIL_CALL"))
  r.check "Settings: WASM_TAIL_CALL_HOIST_SP defaults to false" (!(parsedDefault.settings.getBool "WASM_TAIL_CALL_HOIST_SP"))
  r.check "Settings: ELASTIC_STACK defaults to false" (!(parsedDefault.settings.getBool "ELASTIC_STACK"))
  r.check "Settings: ELASTIC_STACK_STATS defaults to false" (!(parsedDefault.settings.getBool "ELASTIC_STACK_STATS"))
  -- Explicit opt-in flags parse cleanly
  let rawArgs : Array String := #[
    "-O2", "-mtail-call",
    "-sWASM_LOCAL_COLORING=1",
    "-sWASM_TAIL_CALL=1", "-sWASM_TAIL_CALL_HOIST_SP=1",
    "-sELASTIC_STACK=1", "-sELASTIC_STACK_SEGMENT_DEPTH=64",
    "-sELASTIC_STACK_SLAB_BYTES=2MB", "-sELASTIC_STACK_MAX_BYTES=32MB",
    "-sELASTIC_STACK_ONLY=foo,bar", "-sELASTIC_STACK_STATS=1",
    "test.c"
  ]
  let parsed ← parseArguments cfg diag {} sm rawArgs
  r.check "Settings: -sELASTIC_STACK=1 parsed" (parsed.settings.getBool "ELASTIC_STACK")
  r.checkEq "Settings: -sELASTIC_STACK_SEGMENT_DEPTH=64" (parsed.settings.getNat "ELASTIC_STACK_SEGMENT_DEPTH") 64
  r.checkEq "Settings: -sELASTIC_STACK_SLAB_BYTES=2MB" (parsed.settings.getNat "ELASTIC_STACK_SLAB_BYTES") (2 * 1024 * 1024)
  r.checkEq "Settings: -sELASTIC_STACK_MAX_BYTES=32MB" (parsed.settings.getNat "ELASTIC_STACK_MAX_BYTES") (32 * 1024 * 1024)
  r.checkEq "Settings: -sELASTIC_STACK_ONLY=foo,bar" (parsed.settings.getList "ELASTIC_STACK_ONLY").size 2
  r.checkEq "Settings: -sWASM_LOCAL_COLORING=1" (parsed.settings.getInt "WASM_LOCAL_COLORING") 1
  r.check "Settings: -sWASM_TAIL_CALL=1 parsed" (parsed.settings.getBool "WASM_TAIL_CALL")
  r.check "Settings: -sWASM_TAIL_CALL_HOIST_SP=1 parsed" (parsed.settings.getBool "WASM_TAIL_CALL_HOIST_SP")
  r.check "Settings: -sELASTIC_STACK_STATS=1 parsed" (parsed.settings.getBool "ELASTIC_STACK_STATS")

def testTier1GenericFeatures (r : TestRunner) : IO Unit := do
  -- 1. ERROR_ON_SIGNATURE_MISMATCH detector
  let cleanMod : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[.i32] }]
    funcTypes := #[0]
    exports := #[{ name := "foo", kind := .func, index := 0 }]
    codes := #[{ locals := #[], instrs := #[.i32Const 1, .simple 0x0b] }]
  }
  r.checkEq "SignatureMismatch: clean module returns 0 stubs" (Wasm.findSignatureMismatchStubs cleanMod).size 0
  let badMod : Wasm.WasmModule := {
    cleanMod with
    exports := #[{ name := "signature_mismatch:bar", kind := .func, index := 0 }]
  }
  let badStubs := Wasm.findSignatureMismatchStubs badMod
  r.checkEq "SignatureMismatch: detects signature_mismatch:bar" badStubs #["signature_mismatch:bar"]

  -- 2. WASM_NO_INLINE_FUNCS keeps named single-caller helper out of line
  let noInlMod : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    funcTypes := #[0, 0]
    exports := #[{ name := "caller", kind := .func, index := 0 }]
    customSections := #[{
      name := "name"
      payload :=
        let sub := Wasm.pushUleb (Wasm.pushUleb ByteArray.empty 2) 0
          |> fun b => Wasm.pushString b "caller"
          |> fun b => Wasm.pushUleb b 1
          |> fun b => Wasm.pushString b "keep_me_ool"
        let p := ByteArray.empty.push 1
        Wasm.pushUleb p sub.size ++ sub
    }]
    codes := #[
      { locals := #[], instrs := #[.localGet 0, .call 1, .simple 0x0b] },
      { locals := #[], instrs := #[.localGet 0, .i32Const 7, .simple 0x6a, .simple 0x0b] }
    ]
  }
  let (_, modNormal) := Wasm.inlineSmallFunctionsTracked noInlMod 28 true 24 8000 128 {}
  r.check "WASM_NO_INLINE_FUNCS: helper normally inlined without opt-out" (!modNormal.isEmpty)
  let noInlSet := Wasm.resolveFuncIndicesByNames noInlMod #["_keep_me_ool"]
  r.check "WASM_NO_INLINE_FUNCS: resolves leading-underscore pattern" (noInlSet.contains 1)
  let (_, modProtected) := Wasm.inlineSmallFunctionsTracked noInlMod 28 true 24 8000 128 noInlSet
  r.check "WASM_NO_INLINE_FUNCS: helper kept out of line when listed" modProtected.isEmpty
  r.check "WASM_NO_INLINE_FUNCS: lone underscore pattern never matches empty or real names"
    (!Wasm.matchesFuncNamePattern "_" "" && !Wasm.matchesFuncNamePattern "_" "foo")

  -- 3. Elastic Stack introspection intrinsics rewritten in place (cyclic, acyclic, large-param argBufSize > 256, and >= 2 GiB)
  let intrMod : Wasm.WasmModule := {
    types := #[
      { params := #[.i32], results := #[.i32] },
      { params := #[], results := #[.i32] }
    ]
    funcTypes := #[0, 1, 1, 1]
    exports := #[
      { name := "rec", kind := .func, index := 0 },
      { name := "__lean_emscripten_elastic_stack_bytes", kind := .func, index := 1 },
      { name := "__lean_emscripten_elastic_stack_limit", kind := .func, index := 2 },
      { name := "__lean_emscripten_elastic_stack_depth", kind := .func, index := 3 }
    ]
    codes := #[
      -- rec(n): if n <= 0 then __lean_emscripten_elastic_stack_bytes() else rec(n - 1) + 1
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c,
          .«if» (.valType .i32),
            .call 1,
          .simple 0x05,
            .localGet 0, .i32Const 1, .simple 0x6b, .call 0, .i32Const 1, .simple 0x6a,
          .simple 0x0b, .simple 0x0b
        ] },
      { locals := #[], instrs := #[.i32Const 0, .simple 0x0b] },
      { locals := #[], instrs := #[.i32Const 0, .simple 0x0b] },
      { locals := #[], instrs := #[.i32Const 0, .simple 0x0b] }
    ]
  }
  let intrRes := Wasm.applyElasticStackPass intrMod { segmentDepth := 8, slabBytes := 65536, maxBytes := 262144 }
  r.check "ElasticIntrinsics: pass validated" intrRes.validated
  r.check "ElasticIntrinsics: bytes body reads global" (intrRes.wasmModule.codes[1]!.instrs.any fun i => match i with | .globalGet _ => true | _ => false)
  let limitIs262144 := match intrRes.wasmModule.codes[2]!.instrs.toList with
    | [.i32Const 262144, .simple 0x0b] => true
    | _ => false
  r.check "ElasticIntrinsics: limit body returns 262144" limitIs262144
  r.check "ElasticIntrinsics: depth body reads global" (intrRes.wasmModule.codes[3]!.instrs.any fun i => match i with | .globalGet _ => true | _ => false)

  -- PR #20 Issue #2 regression: instrumented function with >240 bytes of params (argBufSize > 256)
  -- must still report `__lean_emscripten_elastic_stack_bytes() == 0` when idle!
  let bigParams : Array Wasm.ValType := Array.replicate 36 .i64 -- 288 bytes > 240 -> argBufSize = 304 > 256
  let bigParamMod : Wasm.WasmModule := {
    types := #[
      { params := bigParams, results := #[.i32] },
      { params := #[], results := #[.i32] }
    ]
    funcTypes := #[0, 1]
    exports := #[
      { name := "big_rec", kind := .func, index := 0 },
      { name := "__lean_emscripten_elastic_stack_bytes", kind := .func, index := 1 }
    ]
    codes := #[
      { locals := #[], instrs := #[
          .localGet 0, .i64Const 0, .simple 0x54, .«if» (.valType .i32),
            .call 1,
          .simple 0x05,
            .localGet 0, .i64Const 1, .simple 0x7d
          ] ++ (Array.replicate 35 (.i64Const 0)) ++ #[.call 0, .simple 0x0b, .simple 0x0b] },
      { locals := #[], instrs := #[.i32Const 0, .simple 0x0b] }
    ]
  }
  let bigRes := Wasm.applyElasticStackPass bigParamMod { segmentDepth := 8, slabBytes := 65536, maxBytes := 262144 }
  r.check "ElasticIntrinsics (PR20-#2): big-param (>240B) module validated" bigRes.validated
  let tmpBig ← IO.FS.createTempDir
  try
    let bp := tmpBig / "big.wasm"
    IO.FS.writeBinFile bp (Wasm.encodeModule bigRes.wasmModule)
    let out ← IO.Process.output {
      cmd := "node"
      args := #["-e", s!"const fs=require('fs');const m=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync('{bp}')));console.log(m.exports.__lean_emscripten_elastic_stack_bytes() >>> 0);"]
    }
    r.checkEq "ElasticIntrinsics (PR20-#2): bytes() returns 0 when idle even with argBufSize > 256"
      (strTrim out.stdout) "0"
  finally
    removeRecursive tmpBig

  -- PR #20 Issue #3a & #3b regression: acyclic module with maxBytes = 2 GiB (2147483648)
  -- rewrites limit() to valid signed-i32 SLEB128 that validates and returns 2147483648 (>>> 0) in Node!
  let acyclicMod : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[.i32] }]
    funcTypes := #[0]
    exports := #[{ name := "__lean_emscripten_elastic_stack_limit", kind := .func, index := 0 }]
    codes := #[{ locals := #[], instrs := #[.i32Const 0, .simple 0x0b] }]
  }
  let acRes := Wasm.applyElasticStackPass acyclicMod { segmentDepth := 8, slabBytes := 65536, maxBytes := 2147483648 }
  r.check "ElasticIntrinsics (PR20-#3): acyclic 2 GiB module validated" acRes.validated
  let tmp2G ← IO.FS.createTempDir
  try
    let p2g := tmp2G / "lim2g.wasm"
    IO.FS.writeBinFile p2g (Wasm.encodeModule acRes.wasmModule)
    let out ← IO.Process.output {
      cmd := "node"
      args := #["-e", s!"const fs=require('fs');const b=fs.readFileSync('{p2g}');const ok=WebAssembly.validate(b);const m=new WebAssembly.Instance(new WebAssembly.Module(b));console.log(ok+','+(m.exports.__lean_emscripten_elastic_stack_limit() >>> 0));"]
    }
    r.checkEq "ElasticIntrinsics (PR20-#3): acyclic 2 GiB limit passes WebAssembly.validate & returns 2147483648"
      (strTrim out.stdout) "true,2147483648"
  finally
    removeRecursive tmp2G

  -- 4. patchMimallocAllocOverride against real installed upstream alloc-override.c & fail-closed missing anchor
  let cfg ← Config.load
  let ovPath := cfg.pathFromRoot "system/lib/mimalloc/src/alloc/alloc-override.c"
  if ← isRegularFile ovPath then
    let rawOv ← IO.FS.readFile ovPath
    match patchMimallocAllocOverride rawOv with
    | .ok patchedOv =>
      r.check "MIMALLOC_NEW_THROWS: marker inserted in patched alloc-override.c" (strContainsSubstr patchedOv "/* MIMALLOC_NEW_THROWS:")
      r.check "MIMALLOC_NEW_THROWS: idempotent on second application"
        (match patchMimallocAllocOverride patchedOv with | .ok p2 => p2 == patchedOv | .error _ => false)
    | .error err =>
      r.check s!"MIMALLOC_NEW_THROWS: expected .ok on upstream alloc-override.c (got error: {err})" false
  let missingRes := patchMimallocAllocOverride "/* completely unrelated file without anchor */"
  r.check "MIMALLOC_NEW_THROWS (PR20-#4): fails closed with .error when anchor is missing"
    (match missingRes with | .error _ => true | .ok _ => false)

  -- 5. CLI parsing for all 4 new opt-in flags (all default false / empty)
  let diag ← DiagnosticsState.init "emcc"
  let sm ← SettingsManager.load cfg.emscriptenRoot
  r.check "Settings: ELASTIC_STACK_INTRINSICS defaults to false" (!(sm.getBool "ELASTIC_STACK_INTRINSICS"))
  let parsed ← parseArguments cfg diag {} sm #[
    "-O2",
    "-sERROR_ON_SIGNATURE_MISMATCH=1",
    "-sWASM_NO_INLINE_FUNCS=lean_apply_16,lean_apply_m",
    "-sMIMALLOC_NEW_THROWS=1",
    "-sELASTIC_STACK_INTRINSICS=1",
    "test.c"
  ]
  r.check "Settings: -sERROR_ON_SIGNATURE_MISMATCH=1" (parsed.settings.getBool "ERROR_ON_SIGNATURE_MISMATCH")
  r.checkEq "Settings: -sWASM_NO_INLINE_FUNCS parsed" (parsed.settings.getList "WASM_NO_INLINE_FUNCS") #["lean_apply_16", "lean_apply_m"]
  r.check "Settings: -sMIMALLOC_NEW_THROWS=1" (parsed.settings.getBool "MIMALLOC_NEW_THROWS")
  r.check "Settings: -sELASTIC_STACK_INTRINSICS=1" (parsed.settings.getBool "ELASTIC_STACK_INTRINSICS")

def testElasticScalingAndParityFixes (r : TestRunner) : IO Unit := do
  -- 1. Fix 1a: Per-signature call_indirect depth isolation + zero elements table bloat + re-entrancy pruning + Node spill/EH
  -- Func 0: rec(n):
  --   if n == 0 return 0
  --   if n == -1 throw 0
  --   if n == 5000: return pure_leaf(rec(n - 1) + call_indirect(3000, idx=0))  -- mid-spill re-entry into rec(3000) via uninstrumented cb!
  --   if n == -2:   return call_indirect(-1, idx=0)                             -- throws through depthIsoIndirect!
  --   return pure_leaf(rec(n - 1))
  -- Func 1: cb(n): return rec(n)   (table slot 0; uninstrumented, re-enters rec!)
  -- Func 2: leaf_tbl1(x): x + 1    (table slot 1; non-reentrant, must NOT be wrapped!)
  -- Func 3: leaf_tbl2(x): x + 2    (table slot 2; non-reentrant, must NOT be wrapped!)
  -- Func 4: pure_leaf(x): x + 1    (direct pure callee of rec; must NOT be wrapped!)
  -- Func 5: catch_test(n): try { rec(n) } catch 0 { 777 } end
  let isoMod : Wasm.WasmModule := {
    types := #[
      { params := #[.i32], results := #[.i32] }, -- type 0: (i32) -> (i32)
      { params := #[], results := #[] }         -- type 1: () -> () (tag)
    ]
    funcTypes := #[0, 0, 0, 0, 0, 0]
    tables := #[{ elemType := .funcref, limits := { flags := 0, initial := 3 } }]
    memories := #[{ flags := 0, initial := 1 }]
    tags := #[{ attr := 0, typeIdx := 1 }]
    elements := #[.activeFuncs #[.i32Const 0, .simple 0x0b] #[1, 2, 3]]
    exports := #[
      { name := "rec", kind := .func, index := 0 },
      { name := "catch_test", kind := .func, index := 5 }
    ]
    codes := #[
      -- func 0: rec(n)
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x46, .«if» .empty,
            .i32Const 0, .simple 0x0f,
          .simple 0x0b,
          .localGet 0, .i32Const (-1), .simple 0x46, .«if» .empty,
            .throw 0,
          .simple 0x0b,
          .localGet 0, .i32Const (-2), .simple 0x46, .«if» .empty,
            .i32Const (-1), .i32Const 0, .callIndirect 0 0, .simple 0x0f,
          .simple 0x0b,
          .localGet 0, .i32Const 5000, .simple 0x46, .«if» .empty,
            .localGet 0, .i32Const 1, .simple 0x6b, .call 0,
            .i32Const 3000, .i32Const 0, .callIndirect 0 0,
            .simple 0x6a, .call 4, .simple 0x0f,
          .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b,
          .call 0,
          .call 4,
          .simple 0x0b
        ] },
      -- func 1: cb(n) -> rec(n)
      { locals := #[], instrs := #[.localGet 0, .call 0, .simple 0x0b] },
      -- func 2: leaf_tbl1(x) -> x + 1
      { locals := #[], instrs := #[.localGet 0, .i32Const 1, .simple 0x6a, .simple 0x0b] },
      -- func 3: leaf_tbl2(x) -> x + 2
      { locals := #[], instrs := #[.localGet 0, .i32Const 2, .simple 0x6a, .simple 0x0b] },
      -- func 4: pure_leaf(x) -> x + 1
      { locals := #[], instrs := #[.localGet 0, .i32Const 1, .simple 0x6a, .simple 0x0b] },
      -- func 5: catch_test(n) -> try { rec(n) } catch 0 { 777 } end
      { locals := #[], instrs := #[
          .tryLegacy (.valType .i32),
            .localGet 0, .call 0,
          .catchLegacy 0,
            .i32Const 777,
          .simple 0x0b, .simple 0x0b
        ] }
    ]
  }
  -- With `onlyList := #["rec"]` (forces root-table-wrap / per-signature call_indirect isolation without touching elements!)
  let isoRes := Wasm.applyElasticStackPass isoMod {
    segmentDepth := 4, slabBytes := 65536, maxBytes := 8388608,
    onlyList := #["rec"], ignoreIndirect := true, useLegacyExceptions := some true
  }
  r.check "Fix1 (PerSigIndirect): validated cleanly" (isoRes.validated && isoRes.error?.isNone)
  let elemsUnchanged := match isoRes.wasmModule.elements.toList with
    | [.activeFuncs _ fids] => fids == #[1, 2, 3]
    | _ => false
  r.check "Fix1 (PerSigIndirect): elements table is 100% untouched (zero per-callee table bloat)" elemsUnchanged
  r.checkEq "Fix1 (PerSigIndirect): emits exactly 1 per-signature indirect wrapper" isoRes.depthIsoIndirectCount 1
  r.checkEq "Fix1 (PerSigIndirect): pure_leaf pruned (0 direct depth-iso wrappers)" isoRes.depthIsoDirectCount 0
  r.check "Fix1 (PerSigIndirect): passes wasm-validate --enable-multi-memory --enable-exceptions"
    (← validateWasmBytesWith (Wasm.encodeModule isoRes.wasmModule) #["--enable-multi-memory", "--enable-exceptions"])
  let tmpIso ← IO.FS.createTempDir
  try
    let pIso := tmpIso / "iso.wasm"
    IO.FS.writeBinFile pIso (Wasm.encodeModule isoRes.wasmModule)
    let out ← IO.Process.output {
      cmd := "node"
      args := #["--stack-size=384", "-e", s!"const fs=require('fs');const m=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync('{pIso}')));const a=m.exports.rec(10000);const b=m.exports.catch_test(-2);const c=m.exports.rec(100);console.log(a+','+b+','+c);"]
    }
    r.checkEq "Fix1 (PerSigIndirect): survives mid-spill re-entrant call_indirect(3000) + Legacy EH throw under 384 KiB"
      (strTrim out.stdout) "13000,777,100"
  finally
    removeRecursive tmpIso

  -- 2. Fix 1b: Multi-value `(i32, i32)` per-signature `call_indirect` depth isolation
  let mvMod : Wasm.WasmModule := {
    types := #[
      { params := #[.i32], results := #[.i32, .i32] },
      { params := #[], results := #[.i32, .i32] }
    ]
    funcTypes := #[0, 0]
    tables := #[{ elemType := .funcref, limits := { flags := 0, initial := 1 } }]
    memories := #[{ flags := 0, initial := 1 }]
    elements := #[.activeFuncs #[.i32Const 0, .simple 0x0b] #[1]]
    exports := #[{ name := "mv_rec", kind := .func, index := 0 }]
    codes := #[
      -- func 0: mv_rec(n): if n <= 0 return (0, 0) else call_indirect(n - 1, idx=0)
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» (.typeIdx 1),
            .i32Const 0, .i32Const 0,
          .simple 0x05,
            .localGet 0, .i32Const 1, .simple 0x6b, .i32Const 0, .callIndirect 0 0,
          .simple 0x0b, .simple 0x0b
        ] },
      -- func 1: mv_cb(n): let (a, b) = mv_rec(n); return (a + 1, b + 2)
      { locals := #[{ count := 2, valType := .i32 }], instrs := #[
          .localGet 0, .call 0, .localSet 2, .localSet 1,
          .localGet 1, .i32Const 1, .simple 0x6a,
          .localGet 2, .i32Const 2, .simple 0x6a, .simple 0x0b
        ] }
    ]
  }
  let mvRes := Wasm.applyElasticStackPass mvMod {
    segmentDepth := 4, slabBytes := 65536, maxBytes := 8388608,
    onlyList := #["mv_rec"], ignoreIndirect := true
  }
  r.check "Fix1 (MultiValueIndirect): validated cleanly" (mvRes.validated && mvRes.error?.isNone)
  r.check "Fix1 (MultiValueIndirect): passes wasm-validate --enable-multi-memory"
    (← validateWasmBytesWith (Wasm.encodeModule mvRes.wasmModule) #["--enable-multi-memory"])
  let tmpMv ← IO.FS.createTempDir
  try
    let pMv := tmpMv / "mv.wasm"
    IO.FS.writeBinFile pMv (Wasm.encodeModule mvRes.wasmModule)
    let out ← IO.Process.output {
      cmd := "node"
      args := #["-e", s!"const fs=require('fs');const m=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync('{pMv}')));console.log(m.exports.mv_rec(25).join(','));"]
    }
    r.checkEq "Fix1 (MultiValueIndirect): multi-value return matches (25, 50)" (strTrim out.stdout) "25,50"
  finally
    removeRecursive tmpMv

  -- 3. Fix 1c: Sound re-entrancy pruning (`computeCanReenterTarget`)
  -- func 0 = import; func 1 = target; func 2 = pure leaf; func 3 = calls import 0;
  -- func 4 = calls indirect; func 5 = calls func 3 (transitively reaches import!)
  let pruneMod : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    imports := #[{ module := "env", field := "imp", desc := .func 0 }]
    funcTypes := #[0, 0, 0, 0, 0]
    tables := #[{ elemType := .funcref, limits := { flags := 0, initial := 1 } }]
    codes := #[
      { locals := #[], instrs := #[.localGet 0, .call 1, .simple 0x0b] }, -- fid 1 (target)
      { locals := #[], instrs := #[.localGet 0, .i32Const 1, .simple 0x6a, .simple 0x0b] }, -- fid 2 (pure leaf)
      { locals := #[], instrs := #[.localGet 0, .call 0, .simple 0x0b] }, -- fid 3 (calls import)
      { locals := #[], instrs := #[.localGet 0, .i32Const 0, .callIndirect 0 0, .simple 0x0b] }, -- fid 4 (call_indirect)
      { locals := #[], instrs := #[.localGet 0, .call 3, .simple 0x0b] }  -- fid 5 (transitive -> import)
    ]
  }
  let reenter := Wasm.computeCanReenterTarget pruneMod (Std.HashSet.emptyWithCapacity.insert 1)
  r.check "Fix1 (ReentrancyPrune): pure leaf (fid 2) is NOT marked re-entrant" (!reenter[2]!)
  r.check "Fix1 (ReentrancyPrune): import-calling helper (fid 3) IS marked re-entrant" reenter[3]!
  r.check "Fix1 (ReentrancyPrune): indirect-calling helper (fid 4) IS marked re-entrant" reenter[4]!
  r.check "Fix1 (ReentrancyPrune): transitive helper (fid 5 -> 3 -> import) IS marked re-entrant" reenter[5]!

  -- 4. Fix 2: Virtual signature hubs detect indirect mutual recursion & ELASTIC_STACK_MAX_TARGETS fails closed
  let hubMod : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    funcTypes := #[0, 0]
    tables := #[{ elemType := .funcref, limits := { flags := 0, initial := 1 } }]
    memories := #[{ flags := 0, initial := 1 }]
    elements := #[.activeFuncs #[.i32Const 0, .simple 0x0b] #[1]]
    exports := #[{ name := "a", kind := .func, index := 0 }]
    codes := #[
      -- func 0: calls table[0] (= func 1) indirectly
      { locals := #[], instrs := #[.localGet 0, .i32Const 0, .callIndirect 0 0, .simple 0x0b] },
      -- func 1: calls func 0 directly
      { locals := #[], instrs := #[.localGet 0, .call 0, .simple 0x0b] }
    ]
  }
  let hubTargets := Wasm.computeElasticTargetSet hubMod {}
  r.check "Fix2 (VirtualHubs): detects indirect mutual cycle {0, 1}" (hubTargets.contains 0 && hubTargets.contains 1)
  let capRes := Wasm.applyElasticStackPass hubMod { maxTargets := 1 }
  r.check "Fix2 (MaxTargets): fails closed when target count exceeds maxTargets"
    (!capRes.validated && capRes.error?.isSome)
  r.check "Fix2 (MaxTargets): error message mentions ELASTIC_STACK_MAX_TARGETS"
    (match capRes.error? with | some msg => strContainsSubstr msg "ELASTIC_STACK_MAX_TARGETS" | none => false)

  -- 5. Fix 3: 64-bit word-level LocalColoring verifier across multiple UInt64 words (>64 locals)
  -- Create a function with 130 i32 non-param locals: locals 0..129 used sequentially
  -- All 130 locals have disjoint live ranges -> should collapse to <= 4 slots AND pass verifyLocalColoring!
  let mut bigInstrs : Array Wasm.Instr := #[]
  for i in [:130] do
    bigInstrs := bigInstrs.push (.i32Const (Int.ofNat i))
    bigInstrs := bigInstrs.push (.localSet i)
    bigInstrs := bigInstrs.push (.localGet i)
    bigInstrs := bigInstrs.push (.simple 0x1a) -- drop
  bigInstrs := bigInstrs.push (.i32Const 0)
  bigInstrs := bigInstrs.push (.simple 0x0b)
  let bigBody : Wasm.FuncBody := { locals := #[{ count := 130, valType := .i32 }], instrs := bigInstrs }
  let coloredBig := Wasm.colorFunctionLocals { params := #[], results := #[.i32] } bigBody
  let coloredCount := coloredBig.locals.foldl (fun acc d => acc + d.count) 0
  r.check "Fix3 (WordLevelColoring): 130 sequential locals across 3 UInt64 words shrink to <= 4 slots"
    (coloredCount <= 4)
  -- Now test that verifyLocalColoring rejects a cross-word interference bug (local 5 live across local 70 write)
  let conflictInstrs : Array Wasm.Instr := #[
    .i32Const 1, .localSet 5,
    .i32Const 2, .localSet 70,
    .localGet 5, .localGet 70, .simple 0x6a, .simple 0x0b
  ]
  let nL := 72
  let badOk := match Wasm.buildWasmCfg conflictInstrs with
    | some succs =>
      match Wasm.computeBackwardLiveness conflictInstrs succs nL with
      | some (lIn, lOut) =>
        let badMap := (Array.ofFn (n := nL) fun i => i.val).set! 70 5 -- ILLEGAL: aliases local 70 (word 1) with live local 5 (word 0)!
        Wasm.verifyLocalColoring 0 (Array.replicate nL .i32) (Array.replicate nL .i32)
          conflictInstrs succs lIn lOut badMap
      | none => true
    | none => true
  r.check "Fix3 (WordLevelColoring): rejects cross-word aliasing conflict (local 5 vs local 70)" (!badOk)

  -- 6. Fix 4: Positional & ignored wasm-ld flag classifiers
  r.check "Fix4 (WasmLdFlags): ignores --start-group/--end-group/-(/-)"
    (Driver.isIgnoredWasmLdFlag "--start-group" && Driver.isIgnoredWasmLdFlag "--end-group" &&
     Driver.isIgnoredWasmLdFlag "-(" && Driver.isIgnoredWasmLdFlag "-)")
  r.check "Fix4 (WasmLdFlags): preserves --whole-archive/--no-whole-archive positionally"
    (Driver.isPositionalWasmLdFlag "--whole-archive" && Driver.isPositionalWasmLdFlag "--no-whole-archive")
  r.check "Fix4 (WasmLdFlags): ordinary flags are neither ignored nor positional"
    (!Driver.isIgnoredWasmLdFlag "--allow-undefined" && !Driver.isPositionalWasmLdFlag "--allow-undefined")

  -- 7. CLI flag parsing for ELASTIC_STACK_MAX_TARGETS
  let cfg ← Config.load
  let diag ← DiagnosticsState.init "emcc"
  let sm ← SettingsManager.load cfg.emscriptenRoot
  r.checkEq "Settings: ELASTIC_STACK_MAX_TARGETS defaults to 0" (sm.getNat "ELASTIC_STACK_MAX_TARGETS") 0
  let parsedMax ← parseArguments cfg diag {} sm #["-sELASTIC_STACK_MAX_TARGETS=50000", "test.c"]
  r.checkEq "Settings: -sELASTIC_STACK_MAX_TARGETS=50000 parsed"
    (parsedMax.settings.getNat "ELASTIC_STACK_MAX_TARGETS") 50000

  -- 8. Shared $__elastic_rethrow_pending helper + true tail-call preservation (`return_call` to non-target)
  -- func 0: rec(n): if n == 0 return_call leaf_id(0); if n == -1 throw 0;
  --                 if n == 5000 return_call cb(3000) (tail call to re-entrant non-target!);
  --                 return rec(n - 1) + 1
  -- func 1: leaf_id(x): x (pruned pure leaf)
  -- func 2: cb(n): rec(n) + 10 (re-entrant non-target helper!)
  -- func 3: catch_wrap(n): try { rec(n) } catch 0 { 999 } end
  let tcMod : Wasm.WasmModule := {
    types := #[
      { params := #[.i32], results := #[.i32] },
      { params := #[], results := #[] }
    ]
    funcTypes := #[0, 0, 0, 0]
    memories := #[{ flags := 0, initial := 1 }]
    tags := #[{ attr := 0, typeIdx := 1 }]
    exports := #[
      { name := "rec", kind := .func, index := 0 },
      { name := "catch_wrap", kind := .func, index := 3 }
    ]
    codes := #[
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x46, .«if» .empty,
            .i32Const 0, .returnCall 1,
          .simple 0x0b,
          .localGet 0, .i32Const (-1), .simple 0x46, .«if» .empty,
            .throw 0,
          .simple 0x0b,
          .localGet 0, .i32Const (-2), .simple 0x46, .«if» .empty,
            .i32Const (-1), .returnCall 2,
          .simple 0x0b,
          .localGet 0, .i32Const 5000, .simple 0x46, .«if» .empty,
            .i32Const 3000, .returnCall 2,
          .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 0, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] },
      { locals := #[], instrs := #[.localGet 0, .simple 0x0b] },
      { locals := #[], instrs := #[.localGet 0, .call 0, .i32Const 10, .simple 0x6a, .simple 0x0b] },
      { locals := #[], instrs := #[
          .tryLegacy (.valType .i32), .localGet 0, .call 0,
          .catchLegacy 0, .i32Const 999,
          .simple 0x0b, .simple 0x0b
        ] }
    ]
  }
  let tcRes := Wasm.applyElasticStackPass tcMod {
    segmentDepth := 4, slabBytes := 65536, maxBytes := 8388608,
    onlyList := #["rec"], ignoreIndirect := true, useLegacyExceptions := some true
  }
  r.check "Fix1 (TailCall+RethrowHelper): validated cleanly" (tcRes.validated && tcRes.error?.isNone)
  let recHasReturnCall := tcRes.wasmModule.codes[0]!.instrs.any fun i =>
    match i with | .returnCall _ => true | _ => false
  r.check "Fix1 (TailCall+RethrowHelper): instrumented rec preserves true return_call to non-targets" recHasReturnCall
  let recThrowCount := tcRes.wasmModule.codes[0]!.instrs.foldl (init := 0) fun acc i =>
    match i with | .throw _ => acc + 1 | _ => acc
  r.checkEq "Fix1 (TailCall+RethrowHelper): zero duplicated throw ops in instrumented rec (uses shared rethrowPendingFn)"
    recThrowCount 1
  r.check "Fix1 (TailCall+RethrowHelper): passes wasm-validate --enable-tail-call --enable-multi-memory --enable-exceptions"
    (← validateWasmBytesWith (Wasm.encodeModule tcRes.wasmModule) #["--enable-tail-call", "--enable-multi-memory", "--enable-exceptions"])
  let tmpTc ← IO.FS.createTempDir
  try
    let pTc := tmpTc / "tc.wasm"
    IO.FS.writeBinFile pTc (Wasm.encodeModule tcRes.wasmModule)
    let out ← IO.Process.output {
      cmd := "node"
      args := #["--stack-size=384", "-e", s!"const fs=require('fs');const m=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync('{pTc}')));const a=m.exports.rec(5000);const b=m.exports.rec(6000);const c=m.exports.catch_wrap(-2);const d=m.exports.rec(100);console.log(a+','+b+','+c+','+d);"]
    }
    -- rec(5000): entryDepth=0 -> tail-calls cb(3000) -> 3000+10 = 3010
    -- rec(6000): 1000 frames down to rec(5000) (entryDepth>0) -> tail-calls depthIsoWrap(cb)(3000) -> 3010 + 1000 = 4010
    -- catch_wrap(-2): throws across tail-called cb -> 999
    -- rec(100): 100
    r.checkEq "Fix1 (TailCall+RethrowHelper): entryDepth==0 & entryDepth>0 non-target return_call + EH throw work under 384 KiB"
      (strTrim out.stdout) "3010,4010,999,100"
  finally
    removeRecursive tmpTc

  -- 9. PR #22 Review Bug 1 & Bug 2 regressions: stateful `-Wl,` / `-Xlinker` token routing & `hasRealInput`
  let rCommaArch := Driver.routeWasmLdTokens {} #["--whole-archive", "libctor.a", "--no-whole-archive"]
  r.checkEq "PR22-Bug1: -Wl,--whole-archive,libctor.a,--no-whole-archive keeps libctor.a scoped"
    rCommaArch.linkerInputs #["--whole-archive", "libctor.a", "--no-whole-archive"]
  r.check "PR22-Bug1: comma-separated archive sets hasRealInput=true" rCommaArch.hasRealInput
  let rCommaLib := Driver.routeWasmLdTokens {} #["-L", "dir", "--whole-archive", "-lctor", "--no-whole-archive"]
  r.checkEq "PR22-Bug1: -Wl,-L,dir,--whole-archive,-lctor,--no-whole-archive preserves exact order"
    rCommaLib.linkerInputs #["-Ldir", "--whole-archive", "-lctor", "--no-whole-archive"]
  r.check "PR22-Bug1: -Wl,-lctor sets hasRealInput=true" rCommaLib.hasRealInput
  let rValFlag := Driver.routeWasmLdTokens {} #["--whole-archive", "-u", "keep_sym", "-z", "stack-size=4096", "-mllvm", "-wasm-enable-sjlj", "libctor.a", "--no-whole-archive"]
  r.checkEq "PR22-Bug1: 2-arg flags (-u, -z, -mllvm) stay paired in extraLinkerFlags without stealing archive"
    rValFlag.extraLinkerFlags #["-u", "keep_sym", "-z", "stack-size=4096", "-mllvm", "-wasm-enable-sjlj"]
  r.checkEq "PR22-Bug1: archive remains scoped in linkerInputs across interleaved 2-arg flags"
    rValFlag.linkerInputs #["--whole-archive", "libctor.a", "--no-whole-archive"]
  let rFlagsOnly := Driver.routeWasmLdTokens {} #["--start-group", "--whole-archive", "-L", "/tmp", "-u", "foo", "--no-whole-archive", "--end-group"]
  r.check "PR22-Bug2: flags-only tokens leave hasRealInput=false" (!rFlagsOnly.hasRealInput)
  let rEmptyLib := Driver.routeWasmLdTokens {} #["--library=", "-l", ""]
  r.check "PR22-Bug2: empty --library= / -l leaves hasRealInput=false and empty linkerInputs"
    (!rEmptyLib.hasRealInput && rEmptyLib.linkerInputs.isEmpty)
  let rOptVal := Driver.routeWasmLdTokens {} #["--export-memory", "libctor.a"]
  r.checkEq "PR22-Bug1: optional-value 0-arg flag --export-memory does not swallow following archive"
    rOptVal.linkerInputs #["libctor.a"]
  let normXlinker := normalizeArgs #["-Xlinker", "-l", "-Xlinker", "ctor", "-Xlinker", "-u", "-Xlinker", "main", "-Xlinker", "-L", "-Xlinker", "/tmp"]
  r.checkEq "PR22-Bug1: normalizeArgs preserves opaque -Xlinker argument pairs without mangling -l/-u/-L"
    normXlinker #["-Xlinker", "-l", "-Xlinker", "ctor", "-Xlinker", "-u", "-Xlinker", "main", "-Xlinker", "-L", "-Xlinker", "/tmp"]

  -- 10. PR #22 Review Bug 3 regression: ELASTIC_STACK_ONLY (default ignoreIndirect=false) MUST match
  -- ignoreIndirect=true (zero dead asyncCall wrapper on call_indirect & preserves return_call_indirect tail call!)
  let onlyIndMod : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    funcTypes := #[0, 0]
    tables := #[{ elemType := .funcref, limits := { flags := 0, initial := 1 } }]
    memories := #[{ flags := 0, initial := 1 }]
    elements := #[.activeFuncs #[.i32Const 0, .simple 0x0b] #[1]]
    exports := #[{ name := "rec", kind := .func, index := 0 }]
    codes := #[
      -- func 0 (rec): if n <= 0 return 0; if n == 50 return_call_indirect(n - 1, idx=0); return rec(n - 1) + 1
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty,
            .i32Const 0, .simple 0x0f,
          .simple 0x0b,
          .localGet 0, .i32Const 50, .simple 0x46, .«if» .empty,
            .localGet 0, .i32Const 1, .simple 0x6b, .i32Const 0, .returnCallIndirect 0 0,
          .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 0, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] },
      -- func 1 (cb): rec(n) + 10
      { locals := #[], instrs := #[.localGet 0, .call 0, .i32Const 10, .simple 0x6a, .simple 0x0b] }
    ]
  }
  let resOnlyDef := Wasm.applyElasticStackPass onlyIndMod { segmentDepth := 4, onlyList := #["rec"], ignoreIndirect := false }
  let resOnlyIgn := Wasm.applyElasticStackPass onlyIndMod { segmentDepth := 4, onlyList := #["rec"], ignoreIndirect := true }
  r.check "PR22-Bug3: ELASTIC_STACK_ONLY (default ignoreIndirect=false) validated cleanly" (resOnlyDef.validated && resOnlyDef.error?.isNone)
  r.checkEq "PR22-Bug3: ELASTIC_STACK_ONLY (ignoreIndirect=false) produces exact same instruction count as ignoreIndirect=true (zero dead asyncCall bloat)"
    resOnlyDef.wasmModule.codes[0]!.instrs.size resOnlyIgn.wasmModule.codes[0]!.instrs.size
  let onlyPreservesTail := resOnlyDef.wasmModule.codes[0]!.instrs.any fun i =>
    match i with | .returnCallIndirect _ _ => true | _ => false
  r.check "PR22-Bug3: ELASTIC_STACK_ONLY (ignoreIndirect=false) preserves return_call_indirect tail call" onlyPreservesTail
  r.check "PR22-Bug3: ELASTIC_STACK_ONLY (ignoreIndirect=false) passes wasm-validate --enable-tail-call --enable-multi-memory"
    (← validateWasmBytesWith (Wasm.encodeModule resOnlyDef.wasmModule) #["--enable-tail-call", "--enable-multi-memory"])
  let tmpOnly ← IO.FS.createTempDir
  try
    let pOnly := tmpOnly / "only_ind.wasm"
    IO.FS.writeBinFile pOnly (Wasm.encodeModule resOnlyDef.wasmModule)
    let out ← IO.Process.output {
      cmd := "node"
      args := #["--stack-size=384", "-e", s!"const fs=require('fs');const m=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync('{pOnly}')));console.log(m.exports.rec(50)+','+m.exports.rec(150));"]
    }
    -- rec(50): entryDepth=0 -> return_call_indirect cb(49) -> 49 + 10 = 59
    -- rec(150): 100 direct frames -> rec(50) (entryDepth>0) -> return_call depthIsoIndirect(cb)(49) -> 59 + 100 = 159
    r.checkEq "PR22-Bug3: ELASTIC_STACK_ONLY return_call_indirect works for entryDepth==0 & entryDepth>0 under 384 KiB"
      (strTrim out.stdout) "59,159"
  finally
    removeRecursive tmpOnly

  -- 11. Fail-closed glob-drift guardrails for `-sELASTIC_STACK_ONLY=...`
  let resOnlyUnmatched := Wasm.applyElasticStackPass onlyIndMod { segmentDepth := 4, onlyList := #["missing_fn_*"] }
  r.check "ELASTIC_STACK_ONLY: completely unmatched pattern fails closed with error naming pattern"
    (!resOnlyUnmatched.validated && resOnlyUnmatched.instrumentedCount == 0 &&
     (resOnlyUnmatched.error?.map (fun e => strContainsSubstr e "missing_fn_*")).getD false)
  let resOnlyPartial := Wasm.applyElasticStackPass onlyIndMod { segmentDepth := 4, onlyList := #["rec", "renamed_ns::*"] }
  r.check "ELASTIC_STACK_ONLY: partial glob drift (1 matched + 1 unmatched) fails closed naming only unmatched pattern"
    (!resOnlyPartial.validated && resOnlyPartial.instrumentedCount == 0 &&
     (resOnlyPartial.error?.map (fun e => strContainsSubstr e "renamed_ns::*" && !strContainsSubstr e "rec (")).getD false)
  let resOnlyExcluded := Wasm.applyElasticStackPass onlyIndMod { segmentDepth := 4, onlyList := #["rec"], excludeList := #["rec"] }
  r.check "ELASTIC_STACK_ONLY: pattern matching only excluded function fails closed"
    (!resOnlyExcluded.validated && resOnlyExcluded.error?.isSome)
  let resOnlyMultiOk := Wasm.applyElasticStackPass onlyIndMod { segmentDepth := 4, onlyList := #["rec", "r*"] }
  r.check "ELASTIC_STACK_ONLY: multiple patterns all matching eligible functions succeed and validate"
    (resOnlyMultiOk.validated && resOnlyMultiOk.error?.isNone && resOnlyMultiOk.instrumentedCount == 1)

def testTrackBPlusPhase0Security (r : TestRunner) : IO Unit := do
  -- 1. #35: Utils.removeRecursive MUST NOT follow directory symlinks
  let baseTmp ← IO.FS.createTempDir
  try
    let victimDir := baseTmp / "victim"
    let victimFile := victimDir / "secret.txt"
    let workDir := baseTmp / "work"
    safeEnsureDirs victimDir
    safeEnsureDirs workDir
    IO.FS.writeFile victimFile "DO_NOT_DELETE"
    let linkPath := workDir / "escape_link"
    let _ ← IO.Process.output { cmd := "ln", args := #["-s", victimDir.toString, linkPath.toString] }
    removeRecursive workDir
    r.check "Phase0 #35: removeRecursive deletes workDir and symlink without touching victim target"
      (!(← workDir.pathExists) && (← isRegularFile victimFile) &&
       (← IO.FS.readFile victimFile) == "DO_NOT_DELETE")
  finally
    removeRecursive baseTmp

  -- 2. #33: emrun path containment rejects //etc/passwd, .., and escaping symlinks
  r.check "Phase0 #33: parseSafeHttpRelSegments rejects //etc/passwd"
    (match parseSafeHttpRelSegments "//etc/passwd" with | .error _ => true | .ok _ => false)
  r.check "Phase0 #33: parseSafeHttpRelSegments rejects /../etc/passwd"
    (match parseSafeHttpRelSegments "/../etc/passwd" with | .error _ => true | .ok _ => false)
  r.check "Phase0 #33: parseSafeSingleFilename rejects ../evil.bin"
    (match parseSafeSingleFilename "../evil.bin" with | .error _ => true | .ok _ => false)
  let rootTmp ← IO.FS.createTempDir
  try
    let serveDir := rootTmp / "serve"
    let outsideFile := rootTmp / "outside.txt"
    safeEnsureDirs serveDir
    IO.FS.writeFile outsideFile "TOP_SECRET"
    let symEscape := serveDir / "leak.txt"
    let _ ← IO.Process.output { cmd := "ln", args := #["-s", outsideFile.toString, symEscape.toString] }
    let resEscape ← resolveContainedRealPath serveDir symEscape
    r.check "Phase0 #33: resolveContainedRealPath rejects symlink escaping serveRoot"
      resEscape.isNone
    let goodFile := serveDir / "app.wasm"
    IO.FS.writeBinFile goodFile (ByteArray.mk #[0, 97, 115, 109])
    let resGood ← resolveContainedRealPath serveDir goodFile
    r.check "Phase0 #33: resolveContainedRealPath allows regular file inside serveRoot"
      resGood.isSome
  finally
    removeRecursive rootTmp

  -- 3. #41: emrunStaticHeaders emits Content-Type exactly once & extracts ?file=
  let wasmHdrs := Tools.emrunStaticHeaders "app.wasm"
  r.checkEq "Phase0 #41: emrunStaticHeaders emits exactly 1 Content-Type for .wasm"
    ((wasmHdrs.filter (fun kv => kv.1 == "Content-Type")).length) 1
  r.check "Phase0 #41: emrunStaticHeaders sets application/wasm for .wasm"
    (wasmHdrs.any (fun kv => kv.1 == "Content-Type" && kv.2 == "application/wasm"))
  r.checkEq "Phase0 #41: extractEmrunFileParam reads ?file=dump.bin"
    (Tools.extractEmrunFileParam "/stdio.html" (some "file=dump.bin")) (some "dump.bin")

  -- 4. #37: Html.lean escapes </script> XSS and preserves placeholder text inside payload
  let xssJs := "var x = '</SCRIPT><img src=x onerror=alert(1)>'; var y = '{{{ EXPORT_NAME }}}';"
  let escaped := Js.Spec.escapeInlineScript xssJs
  r.check "Phase0 #37: escapeInlineScript eliminates case-insensitive </script"
    (!Js.Spec.containsCloseScriptCI escaped.toList)
  let shell := "<style>{{{ SHELL_CSS }}}</style>{{{ SCRIPT }}}<script>var n = '{{{ EXPORT_NAME }}}';</script>"
  match expandTraditionalHtmlPlaceholders shell (mkInlineScriptTag xssJs) "MyMod" (some "body{}") none with
  | .ok rendered =>
    r.check "Phase0 #37: single-pass splice preserves literal {{{ EXPORT_NAME }}} inside embedded JS payload"
      (strContainsSubstr rendered "var y = '{{{ EXPORT_NAME }}}';" &&
       strContainsSubstr rendered "var n = 'MyMod';")
  | .error e => r.check s!"Phase0 #37: expandTraditionalHtmlPlaceholders unexpected error: {e}" false

  -- 5. #45: MINIMAL_RUNTIME HTML shell expands DOWNLOAD_JS_AND_WASM_FILES & JS_CONTENTS_IN_SINGLE_FILE_BUILD
  let minShell := "<script>var {{{ EXPORT_NAME }}}={};{{{ DOWNLOAD_JS_AND_WASM_FILES }}}\n{{{ JS_CONTENTS_IN_SINGLE_FILE_BUILD }}}</script>"
  match expandMinimalRuntimeHtml minShell "Module" "app.js" "app.wasm" false false none with
  | .ok (htmlOut, inlined) =>
    r.check "Phase0 #45: MINIMAL_RUNTIME non-single-file injects loader script & inlined=false"
      (!inlined && strContainsSubstr htmlOut "app.js" && strContainsSubstr htmlOut "app.wasm" &&
       !strContainsSubstr htmlOut "{{{ DOWNLOAD_JS_AND_WASM_FILES }}}")
  | .error e => r.check s!"Phase0 #45 non-single-file error: {e}" false
  match expandMinimalRuntimeHtml minShell "Module" "app.js" "app.wasm" true false (some "console.log('</script>');") with
  | .ok (htmlOut, inlined) =>
    r.check "Phase0 #45: MINIMAL_RUNTIME SINGLE_FILE=1 inlines escaped JS & inlined=true"
      (inlined && strContainsSubstr htmlOut "console.log('<\\/script>');" &&
       !strContainsSubstr htmlOut "{{{ JS_CONTENTS_IN_SINGLE_FILE_BUILD }}}")
  | .error e => r.check s!"Phase0 #45 single-file error: {e}" false

  -- 6. #51: TempFiles.create with debugMode=true never uses fixed /tmp/emscripten_temp
  let tf ← TempFiles.create (debugMode := true)
  try
    r.check "Phase0 #51: TempFiles.create (debugMode := true) does not use predictable /tmp/emscripten_temp"
      (tf.tmpDir.toString != "/tmp/emscripten_temp")
  finally
    removeRecursive tf.tmpDir

  -- 7. #55: escapeHtml & escapeJsonForScript block raw angle brackets
  r.check "Phase0 #55: escapeHtml strips raw < > \" '"
    (!strContainsSubstr (Js.Spec.escapeHtml "<script>\"'</script>") "<")
  r.check "Phase0 #55: escapeJsonForScript strips raw < > &"
    (!strContainsSubstr (Js.Spec.escapeJsonForScript "{\"x\":\"</script>&\"}") "<")

def testTrackBPlusPhase1WasmSpec (r : TestRunner) : IO Unit := do
  -- 1. #36: internFuncType NEVER aliases GC struct/array type at index 0
  let gcMod : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[] }] -- placeholder for GC struct type 0
    gcTypeGroups := #[{ explicitRec := false, subtypes := #[{ comp := .«struct» #[] }] }]
  }
  let (gcMod', tidx) := gcMod.internFuncType { params := #[], results := #[] }
  r.check "Phase1 #36: internFuncType appends new func type (idx 1) instead of aliasing GC struct type 0"
    (tidx == 1 && gcMod'.isFuncTypeAt 1 && !gcMod'.isFuncTypeAt 0 && gcMod'.gcTypeGroups.size == 2)

  -- 2. #36: Wasm 3.0 table with initializer expression (0x40 0x00) round-trips losslessly
  let tblInitMod : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[] }]
    funcTypes := #[0]
    tables := #[{ elemType := .funcref, limits := { flags := 0, initial := 2 } }]
    tableInitExprs := #[some #[.refFunc 0, .simple 0x0b]]
    codes := #[{ locals := #[], instrs := #[.simple 0x0b] }]
  }
  let tblBytes := Wasm.encodeModule tblInitMod
  match Wasm.parseModule tblBytes with
  | .ok parsed =>
    r.check "Phase1 #36: Wasm 3.0 table init expr round-trips through encodeModule -> parseModule"
      (parsed.tables.size == 1 && parsed.tableInitExprs.size == 1 && parsed.tableInitExprs[0]?.join.isSome)
  | .error e =>
    r.check s!"Phase1 #36: Wasm 3.0 table init expr parse failed: {e}" false

  -- 3. #29: Structured ElemSegment flags 0..7 round-trip & remapFuncIndices
  let elemMod : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[] }]
    funcTypes := #[0, 0]
    tables := #[{ elemType := .funcref, limits := { flags := 0, initial := 4 } }]
    elements := #[
      .activeFuncs #[.i32Const 0, .simple 0x0b] #[0],
      .passiveFuncs 0x00 #[1],
      .declarativeFuncs 0x00 #[0, 1],
      .passiveExprs .funcref #[#[.refFunc 1, .simple 0x0b]]
    ]
    codes := #[
      { locals := #[], instrs := #[.simple 0x0b] },
      { locals := #[], instrs := #[.simple 0x0b] }
    ]
  }
  let elemBytes := Wasm.encodeModule elemMod
  match Wasm.parseModule elemBytes with
  | .ok parsed =>
    r.checkEq "Phase1 #29: all structured ElemSegment forms (0,1,3,5) round-trip count"
      parsed.elements.size 4
    let remapped := parsed.elements.map (·.mapFuncs (· + 10))
    r.check "Phase1 #29: ElemSegment.mapFuncs remaps passiveFuncs (flags=1) and passiveExprs ref.func (flags=5)"
      (remapped[1]?.map (·.collectFuncIndices) == some #[11] &&
       remapped[3]?.map (·.collectFuncIndices) == some #[11])
  | .error e =>
    r.check s!"Phase1 #29: structured ElemSegment parse failed: {e}" false
  r.check "Phase1 #29: structured ElemSegment module passes validateWasmModule"
    (Wasm.Spec.validateWasmModule elemMod).isOk
  r.check "Phase1 #29: structured ElemSegment module passes /usr/bin/wasm-validate"
    (← validateWasmBytesWith elemBytes #[])

  -- 4. #9, #28, #31, #38: Certified validateWasmModule rejects invalid modules
  let badMemMod : Wasm.WasmModule := {
    memories := #[{ flags := 1, initial := 1, maximum := some 70000 }] -- 32-bit > 65536 (#28)
  }
  r.check "Phase1 #28: validateWasmModule rejects 32-bit memory max > 65536"
    (!(Wasm.Spec.validateWasmModule badMemMod).isOk)

  let badRethrowMod : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[] }]
    funcTypes := #[0]
    codes := #[{ locals := #[], instrs := #[.rethrow 0, .simple 0x0b] }] -- rethrow outside catch (#9)
  }
  r.check "Phase1 #9: validateWasmModule rejects invalid rethrow depth outside catch"
    (!(Wasm.Spec.validateWasmModule badRethrowMod).isOk)

  let badRefNullMod : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[] }]
    funcTypes := #[0]
    codes := #[{ locals := #[], instrs := #[.refNull 99, .simple 0x1a, .simple 0x0b] }] -- dangling type 99 (#31)
  }
  r.check "Phase1 #31: validateWasmModule rejects out-of-bounds ref.null $t"
    (!(Wasm.Spec.validateWasmModule badRefNullMod).isOk)

  let badIfNoElseMod : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[.i32] }]
    funcTypes := #[0]
    codes := #[{ locals := #[], instrs := #[.i32Const 1, .«if» (.valType .i32), .i32Const 7, .simple 0x0b, .simple 0x0b] }]
  }
  r.check "Phase1 #38: validateWasmModule rejects parametrized/result-bearing if without else"
    (!(Wasm.Spec.validateWasmModule badIfNoElseMod).isOk)

def testTrackBPlusPhase2DriverAndAbi (r : TestRunner) : IO Unit := do
  -- 1. #50, #51: AbiFingerprint injectivity & cross-ABI port cache isolation
  let fpBase : AbiFingerprint := {}
  let fpWasmEh : AbiFingerprint := { ehMode := .wasmExnref, longjmpMode := .wasmExnref }
  let fpNoRtti : AbiFingerprint := { rtti := false }
  r.check "Phase2 #50: AbiFingerprint.toCacheKey distinguishes EH/SjLj"
    (fpBase.toCacheKey != fpWasmEh.toCacheKey)
  r.check "Phase2 #50: AbiFingerprint.toCacheKey distinguishes RTTI"
    (fpBase.toCacheKey != fpNoRtti.toCacheKey)

  let cfg ← Config.load
  let sm ← SettingsManager.load cfg.emscriptenRoot
  let zlibSpec := (lookupPortSpec "zlib").get!
  let smWasmEh := sm.setRaw "WASM_EXCEPTIONS" (.int 1) |>.setRaw "WASM_LEGACY_EXCEPTIONS" (.int 0) |>.setRaw "SUPPORT_LONGJMP" (.str "wasm")
  let smLegacyEh := smWasmEh.setRaw "WASM_LEGACY_EXCEPTIONS" (.int 1)
  r.checkEq "Phase2 #50: zlib default archive name preserved"
    (portEffectiveLibName sm zlibSpec none) "libz.a"
  r.check "Phase2 #50: zlib wasm-eh vs legacy-eh get distinct archive names"
    (portEffectiveLibName smWasmEh zlibSpec none != portEffectiveLibName smLegacyEh zlibSpec none &&
     portEffectiveLibName smWasmEh zlibSpec none != "libz.a")

  -- 2. #52, #54: Atomic 2-arg clang/linker flag classification (including -undefined bug caught by DA-4!)
  r.checkEq "Phase2 DA-4: -undefined consumes 2 tokens as clang flag, not -u<sym>"
    (Driver.classifyClangOrLinkerFlag "-undefined" (some "dynamic_lookup"))
    (2, #["-undefined", "dynamic_lookup"], #[])
  r.checkEq "Phase2 #52: -mllvm consumes 2 tokens atomically"
    (Driver.classifyClangOrLinkerFlag "-mllvm" (some "-wasm-enable-sjlj"))
    (2, #["-mllvm", "-wasm-enable-sjlj"], #[])
  r.checkEq "Phase2 #52: -imacros consumes 2 tokens atomically"
    (Driver.classifyClangOrLinkerFlag "-imacros" (some "config.h"))
    (2, #["-imacros", "config.h"], #[])
  r.checkEq "Phase2 #54: -u sym routes to extraLinkerFlags"
    (Driver.classifyClangOrLinkerFlag "-u" (some "my_sym"))
    (2, #[], #["-umy_sym"])
  r.checkEq "Phase2 #54: -z stack-size=65536 routes to extraLinkerFlags"
    (Driver.classifyClangOrLinkerFlag "-z" (some "stack-size=65536"))
    (2, #[], #["-z", "stack-size=65536"])

  -- 3. #10, #52, #54: --target=wasm64, -shared, -sUSE_PTHREADS=1, --js-eval=node, -Wl,--library-path=
  let diag ← DiagnosticsState.init "emcc"
  let parsed64 ← parseArguments cfg diag {} sm #["--target=wasm64-unknown-emscripten", "-shared", "--js-eval=node", "a.c"]
  r.checkEq "Phase2 #52: --target=wasm64 sets MEMORY64=1" (parsed64.settings.getInt "MEMORY64") 1
  r.checkEq "Phase2 #54: -shared sets SIDE_MODULE=1" (parsed64.settings.getInt "SIDE_MODULE") 1
  r.checkEq "Phase2: --js-eval=node parsed into EmccOptions" parsed64.options.jsEvalMode "node"
  let wlRes := Driver.routeWasmLdTokens {} #["--library-path=/opt/lib", "foo.o"]
  r.check "Phase2 #10: -Wl,--library-path= does not swallow following .o"
    (wlRes.pending == .none && wlRes.hasRealInput && wlRes.linkerInputs == #["-L/opt/lib", "foo.o"])

  -- 4. #50: SystemLibs manifests (libembind -fno-rtti, libstandalonewasm defines & 15 sources, single-threaded libc C11 threads, libmalloc)
  let libsDefault := getUsableSystemLibraries sm
  let smNoRtti := sm.setRaw "USE_RTTI" (.int 0)
  let embSpec := ((getUsableSystemLibraries smNoRtti).get? "libembind").get!
  r.check "Phase2 #50: libembind includes -fno-rtti and -DEMSCRIPTEN_HAS_UNBOUND_TYPE_NAMES=0 when USE_RTTI=0"
    (embSpec.extraCflags.contains "-fno-rtti" && embSpec.extraCflags.contains "-DEMSCRIPTEN_HAS_UNBOUND_TYPE_NAMES=0")
  let smSa := sm.setRaw "ALLOW_MEMORY_GROWTH" (.int 1) |>.setRaw "PURE_WASI" (.int 1) |>.setRaw "DISABLE_EXCEPTION_CATCHING" (.int 1)
  let saSpec := ((getUsableSystemLibraries smSa).get? "libstandalonewasm").get!
  r.check "Phase2 #50: libstandalonewasm includes all defines and musl time/exit sources"
    (saSpec.extraCflags.contains "-DEMSCRIPTEN_STANDALONE_WASM" &&
     saSpec.extraCflags.contains "-DEMSCRIPTEN_MEMORY_GROWTH" &&
     saSpec.extraCflags.contains "-DEMSCRIPTEN_PURE_WASI" &&
     saSpec.extraCflags.contains "-DEMSCRIPTEN_NOCATCH" &&
     saSpec.srcFiles.size == 15)
  let libcSpec := (libsDefault.get? "libc").get!
  r.check "Phase2 #50: single-threaded libc includes musl C11/attr thread sources"
    (libcSpec.srcFiles.contains "system/lib/libc/musl/src/thread/mtx_lock.c" &&
     libcSpec.srcFiles.contains "system/lib/libc/musl/src/thread/pthread_attr_init.c")
  let smTrace := sm.setRaw "EMSCRIPTEN_TRACING" (.int 1) |>.setRaw "ASSERTIONS" (.int 1)
  let mallocSpec := ((getUsableSystemLibraries smTrace).get? "libmalloc").get!
  r.check "Phase2 #50: libmalloc debug + tracing emits -UNDEBUG -DDLMALLOC_DEBUG -D__EMSCRIPTEN_TRACING__=1"
    (mallocSpec.extraCflags.contains "-UNDEBUG" &&
     mallocSpec.extraCflags.contains "-DDLMALLOC_DEBUG" &&
     mallocSpec.extraCflags.contains "-D__EMSCRIPTEN_TRACING__=1")

  -- 5. #54: ResponseFile expandResponseFiles handles -Wl,@file and fails closed on cyclic response files
  let tmpRspDir ← IO.FS.createTempDir
  try
    let rspFile := tmpRspDir / "link.rsp"
    IO.FS.writeFile rspFile "--export=foo\nbar.o\n"
    let expWl ← expandResponseFiles #[s!"-Wl,@{rspFile}"]
    r.checkEq "Phase2 #54: expandResponseFiles expands -Wl,@file"
      expWl #["-Wl,--export=foo", "-Wl,bar.o"]
    let cycFile := tmpRspDir / "cycle.rsp"
    IO.FS.writeFile cycFile s!"@{cycFile}\n"
    let cycFailed ← try
      let _ ← expandResponseFiles #[s!"@{cycFile}"] 4
      pure false
    catch _ => pure true
    r.check "Phase2 #54: expandResponseFiles fails closed on cyclic response file" cycFailed
  finally
    removeRecursive tmpRspDir

  -- 6. #53: isDylinkWasmModule detects dylink.0 side modules
  let sideMod : Wasm.WasmModule := {
    customSections := #[{ name := "dylink.0", payload := ByteArray.mk #[1, 2] }]
  }
  r.check "Phase2 #53: isDylinkWasmModule identifies dylink.0 side module"
    (isDylinkWasmModule (Wasm.encodeModule sideMod))
  r.check "Phase2 #53: isDylinkWasmModule returns false on regular Wasm module"
    (!isDylinkWasmModule (Wasm.encodeModule {}))

def testTrackBPlusPhase3WasmPasses (r : TestRunner) : IO Unit := do
  -- 1. #9: shiftEscapingBranchesDown1 shifts .rethrow and convertBlocksToIf skips EH setup
  let shOut := Wasm.shiftEscapingBranchesDown1 #[.rethrow 2, .br 1] 0 2
  r.check "Phase3 #9: shiftEscapingBranchesDown1 decrements escaping .rethrow 2 -> 1"
    (match shOut.toList with | [.rethrow 1, .br 0] => true | _ => false)

  -- 2. #26: checkRetiredWasm2Js unconditionally fails closed on WASM=0 / WASM2JS=1
  let sm0 := (default : SettingsManager).setRaw "WASM" (.int 0)
  let sm1 := (default : SettingsManager).setRaw "WASM" (.int 1) |>.setRaw "WASM2JS" (.int 1)
  r.check "Phase3 #26: checkRetiredWasm2Js unconditionally fails closed on WASM=0"
    (match checkRetiredWasm2Js sm0 with | .error _ => true | .ok _ => false)
  r.check "Phase3 #26: checkRetiredWasm2Js unconditionally fails closed on WASM2JS=1"
    (match checkRetiredWasm2Js sm1 with | .error _ => true | .ok _ => false)

  -- 3. #27: CtorEval preserves f64 globals bit-exact, persists memory.grow pages, and bails on start
  let f64Bits : UInt64 := 0x400921fb54442d18 -- pi
  let ctorMod27 : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[] }]
    funcTypes := #[0]
    memories := #[{ flags := 1, initial := 1, maximum := some 4 }]
    globals := #[
      { valType := .f64, mutable := true, init := #[.f64Const 0, .simple 0x0b] },
      { valType := .f64, mutable := false, init := #[.f64Const f64Bits, .simple 0x0b] }
    ]
    exports := #[{ name := "__wasm_call_ctors", kind := .func, index := 0 }]
    codes := #[{
      locals := #[]
      instrs := #[
        .globalGet 1, .globalSet 0,
        .i32Const 1, .memoryGrow 0, .simple 0x1a,
        .simple 0x0b
      ]
    }]
  }
  let res27 := Wasm.evalCtors ctorMod27 #["__wasm_call_ctors"]
  r.checkEq "Phase3 #27: CtorEval succeeds on f64 + memory.grow ctor" res27.succeededCtors #["__wasm_call_ctors"]
  r.check "Phase3 #27: CtorEval bakes f64 global bit-exact"
    (match res27.wasmModule.globals[0]!.init.toList with | [.f64Const b, .simple 0x0b] => b == f64Bits | _ => false)
  r.checkEq "Phase3 #27: CtorEval persists memory.grow initial page count (1 -> 2)"
    res27.wasmModule.memories[0]!.initial 2
  let startMod27 := { ctorMod27 with start := some 0 }
  r.check "Phase3 #27: CtorEval bails out safely when start section is present"
    (Wasm.evalCtors startMod27 #["__wasm_call_ctors"]).succeededCtors.isEmpty

  -- 4. #28: Memory64 lowering clamps >65536 limits to <=65536 and lowers activeTableFuncs
  let mem64Mod : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[] }]
    funcTypes := #[0]
    memories := #[{ flags := Wasm.limitsIs64 ||| Wasm.limitsHasMax, initial := 70000, maximum := some 100000 }]
    tables := #[{ elemType := .funcref, limits := { flags := Wasm.limitsIs64, initial := 2 } }]
    elements := #[.activeTableFuncs 0 #[.i64Const 0, .simple 0x0b] 0x00 #[0]]
    codes := #[{ locals := #[], instrs := #[.simple 0x0b] }]
  }
  let lowered28 := Wasm.applyMemory64Lowering mem64Mod
  r.check "Phase3 #28: Memory64 lowering clamps initial & max to <= 65536 and clears is64"
    (!lowered28.memories[0]!.is64 && lowered28.memories[0]!.initial == 65536 &&
     lowered28.memories[0]!.maximum == some 65536)
  r.check "Phase3 #28: lowered activeTableFuncs passes Spec.validateWasmModule"
    (match Wasm.Spec.validateWasmModule lowered28 with | .ok () => true | .error _ => false)

  -- 5. #30: applyFpCastEmuPass handles return_call_indirect and table64 index type
  let fpMod : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    funcTypes := #[0, 0]
    tables := #[{ elemType := .funcref, limits := { flags := Wasm.limitsIs64, initial := 1 } }]
    elements := #[.activeFuncs #[.i64Const 0, .simple 0x0b] #[0]]
    codes := #[
      { locals := #[], instrs := #[.localGet 0, .simple 0x0b] },
      { locals := #[], instrs := #[.localGet 0, .i64Const 0, .returnCallIndirect 0 0, .simple 0x0b] }
    ]
  }
  let fpOut := Wasm.applyFpCastEmuPass fpMod
  let hasReturnCallAdapter := fpOut.codes[1]!.instrs.any fun i => match i with | .returnCall _ => true | _ => false
  r.check "Phase3 #30: applyFpCastEmuPass rewrites return_call_indirect to return_call adapter" hasReturnCallAdapter
  r.check "Phase3 #30: applyFpCastEmuPass on table64 passes Spec.validateWasmModule"
    (match Wasm.Spec.validateWasmModule fpOut with | .ok () => true | .error _ => false)

  -- 6. #31: dedupTypes keeps & remaps ValType.ref and Instr.refNull type indices
  let refMod : Wasm.WasmModule := {
    types := #[
      { params := #[.i32], results := #[.i32] },
      { params := #[.i32], results := #[.i32] }, -- duplicate of 0
      { params := #[], results := #[.ref true 1] }
    ]
    funcTypes := #[2]
    codes := #[{ locals := #[], instrs := #[.refNull 1, .simple 0x0b] }]
  }
  let ddRef := Wasm.dedupTypes refMod true
  r.checkEq "Phase3 #31: dedupTypes preserves referenced type 0/1 merged + type 2 (3 -> 2)" ddRef.types.size 2
  r.check "Phase3 #31: dedupTypes remaps Instr.refNull 1 -> 0"
    (match ddRef.codes[0]!.instrs[0]! with | .refNull 0 => true | _ => false)

  -- 7. #32: Finalize never binds __get_temp_ret to unrelated global when setter already exists, and handles table64 dynCall
  let finMod : Wasm.WasmModule := {
    types := #[
      { params := #[.i32], results := #[] },
      { params := #[.i64], results := #[.i64] }
    ]
    imports := #[{ module := "env", field := "setTempRet0", desc := .func 0 }]
    funcTypes := #[1]
    globals := #[{ valType := .i64, mutable := true, init := #[.i64Const 99, .simple 0x0b] }] -- unrelated i64 global!
    tables := #[{ elemType := .funcref, limits := { flags := Wasm.limitsIs64, initial := 1 } }]
    elements := #[.activeFuncs #[.i64Const 0, .simple 0x0b] #[1]]
    exports := #[{ name := "id64", kind := .func, index := 1 }]
    codes := #[{ locals := #[], instrs := #[.localGet 0, .simple 0x0b] }]
  }
  let finOut := Wasm.finalizeWasmModule finMod { bigint := false, dyncallsI64 := true }
  r.check "Phase3 #32: Finalize allocates fresh i32 global instead of binding __get_temp_ret to unrelated i64 global"
    (finOut.globals.size >= 2 && finOut.globals[1]!.valType == .i32)
  r.check "Phase3 #32: Finalize on table64 + !bigint passes Spec.validateWasmModule"
    (match Wasm.Spec.validateWasmModule finOut with | .ok () => true | .error _ => false)

  -- 8. #34: Split.instrumentForSplit uses i64 on Memory64 & multiSplitModule skips memory.init funcs
  let splitM64 : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[] }]
    funcTypes := #[0, 0]
    memories := #[{ flags := Wasm.limitsIs64, initial := 1 }]
    datas := #[{ flags := 1, memIdx := 0, offsetExpr := none, data := ByteArray.mk #[1, 2] }]
    exports := #[
      { name := "pure_fn", kind := .func, index := 0 },
      { name := "passive_fn", kind := .func, index := 1 }
    ]
    codes := #[
      { locals := #[], instrs := #[.simple 0x0b] },
      { locals := #[], instrs := #[.i64Const 0, .i32Const 0, .i32Const 2, .memoryInit 0 0, .simple 0x0b] }
    ]
  }
  let profM64 := Wasm.instrumentForSplit splitM64
  let profFt? := (profM64.getExport? "__write_profile").bind fun e => profM64.getFunctionType? e.index
  r.check "Phase3 #34: Split.instrumentForSplit emits (i64,i64)->i64 on Memory64"
    (profFt? == some { params := #[.i64, .i64], results := #[.i64] })
  let splitRes := Wasm.multiSplitModule splitM64 #[("sec.wasm", #["pure_fn", "passive_fn"])]
  r.checkEq "Phase3 #34: Split.multiSplitModule skips passive memory.init function"
    (splitRes.secondaries[0]!.2.exports.map (·.name)) #["pure_fn"]

  -- 9. #38 & #40: Asyncify fail-closed on return_call inside try, and Relaxed SIMD 275 arity
  let badAsyncMod : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[] }]
    imports := #[{ module := "env", field := "sleep", desc := .func 0 }]
    funcTypes := #[0]
    exports := #[{ name := "caller", kind := .func, index := 1 }]
    codes := #[{
      locals := #[]
      instrs := #[.tryLegacy .empty, .returnCall 0, .simple 0x19, .simple 0x0b, .simple 0x0b]
    }]
  }
  r.check "Phase3 #38/#40: applyFullAsyncifyPassChecked fails closed on return_call inside active try"
    (match Wasm.applyFullAsyncifyPassChecked badAsyncMod #["sleep"] #[] #[] #[] true false with
     | .error _ => true | .ok _ => false)
  r.checkEq "Phase3 #38: simdSimpleArity 275 is ternary (3,1) and 273 is binary (2,1)"
    (Wasm.Spec.simdSimpleArity 275, Wasm.Spec.simdSimpleArity 273) ((3, 1), (2, 1))

  -- 10. #42: trimZeroDataSegments preserves zero bytes overwriting an earlier active data segment
  let ovMod : Wasm.WasmModule := {
    memories := #[{ flags := 0, initial := 1 }]
    datas := #[
      { flags := 0, memIdx := 0, offsetExpr := some #[.i32Const 16, .simple 0x0b], data := ByteArray.mk #[7, 8, 9, 10] },
      { flags := 0, memIdx := 0, offsetExpr := some #[.i32Const 16, .simple 0x0b], data := ByteArray.mk #[0, 0, 5, 0] }
    ]
  }
  let ovTrim := Wasm.trimZeroDataSegments ovMod
  r.checkEq "Phase3 #42: trimZeroDataSegments preserves overlapping zero bytes at [16,20)"
    ovTrim.datas[1]!.data (ByteArray.mk #[0, 0, 5, 0])

  -- 11. LC-8: LocalColoring.buildWasmCfgWithWitness passes certified Spec.verifyWasmCfg
  let cfgInstrs : Array Wasm.Instr := #[
    .block .empty, .localGet 0, .brIf 0, .i32Const 1, .localSet 1, .simple 0x0b, .localGet 1, .simple 0x0b
  ]
  let cfgVerified := match Wasm.buildWasmCfgWithWitness cfgInstrs with
    | some (succs, blocksAt) => Wasm.Spec.verifyWasmCfg cfgInstrs succs blocksAt
    | none => false
  r.check "Phase3 LC-8: LocalColoring.buildWasmCfgWithWitness passes certified Spec.verifyWasmCfg" cfgVerified

def testTrackBPlusPhase4JsAndTools (r : TestRunner) : IO Unit := do
  -- 1. #46: Lexer `/=/` regex vs `/=` div-assign, Parser `export default`, `export { ... }`, tagged template, getters/setters, destructuring
  let regToks := (Js.lexJs "var r = /=/g;").map (·.kind)
  r.check "Phase4 #46: lexJs lexes /=/g as TokKind.regex"
    (regToks.any fun k => k == .regex "=" "g")
  let divToks := (Js.lexJs "x /= 2;").map (·.kind)
  r.check "Phase4 #46: lexJs lexes x /= 2 as TokKind.punct \"/=\""
    (divToks.any fun k => k == .punct "/=")
  let expDefRes := ((Js.parseJsProgram "export default foo;").map (Js.printProgram · true)).toOption
  r.checkEq "Phase4 #46: export default round-trips with 'default' preserved"
    expDefRes (some "export default foo;")
  let expNamedRes := ((Js.parseJsProgram "export { a, b as c };").map (Js.printProgram · true)).toOption
  r.checkEq "Phase4 #46: export { ... } round-trips without bogus parens"
    expNamedRes (some "export { a, b as c };")
  let tagRes := ((Js.parseJsProgram "tag`hi ${x}`;").map (Js.printProgram · true)).toOption
  r.checkEq "Phase4 #46: tagged template round-trips as tag`...`"
    tagRes (some "tag`hi ${x}`;")

  -- 2. #47: Printer token separation (`a + ++b`, `a - --b`) & nested dangling-`else`
  let plusMinRes := (Js.parseJsProgram "var z = a + ++b;").map (Js.printProgram · true)
  r.check "Phase4 #47: minified a + ++b never fuses into +++"
    (match plusMinRes with
     | .ok out => !strContainsSubstr out "+++" && (Js.parseJsProgram out).isOk
     | .error _ => false)
  let minusMinRes := (Js.parseJsProgram "var z = a - --b;").map (Js.printProgram · true)
  r.check "Phase4 #47: minified a - --b never fuses into ---"
    (match minusMinRes with
     | .ok out => !strContainsSubstr out "---" && (Js.parseJsProgram out).isOk
     | .error _ => false)
  let dangleOut := Js.printStmt
    (.«if» (.ident "a")
      (.«while» (.ident "b") (.«if» (.ident "c") (.exprStmt (.call (.ident "d") #[] false)) none))
      (some (.exprStmt (.call (.ident "e") #[] false)))) true
  r.checkEq "Phase4 #47: nested while+if inside if-else wrapped in braces"
    dangleOut "if(a){while(b)if(c)d();}else e();"

  -- 3. #48: Custom `--closure 2` retired unconditionally fail-closed (`--closure 1` drop-in parity) + AST minifier round-trip
  let baseS : SettingsManager := default
  let clos1 := baseS.setRaw "USE_CLOSURE_COMPILER" (.int 1)
  r.check "Phase4 #48: checkRetiredClosure allows --closure 1 drop-in (verified AST minify)"
    ((checkRetiredClosure clos1).isOk)
  let clos2Default := baseS.setRaw "USE_CLOSURE_COMPILER" (.int 2)
  r.check "Phase4 #48: checkRetiredClosure unconditionally fails closed on USE_CLOSURE_COMPILER=2"
    (!(checkRetiredClosure clos2Default).isOk)
  r.check "Phase4 #48: minifyJsAstChecked produces valid minified JS"
    (match Js.minifyJsAstChecked "function add(x, y) { return x + ++y; }" with
     | .ok out => !strContainsSubstr out "+++" && (Js.parseJsProgram out).isOk
     | .error _ => false)

  -- 4. #49: Js.Eval real getters/setters (`setjmp__deps`), Object.defineProperty, substring vs slice, callback replace, destructuring defaults & rest
  let sc ← Js.JsScope.mkRoot
  Js.installStdJsBuiltins sc
  let gVal ← Js.evalJsProgramStr sc
    "var _x = 10; var obj = { get val() { return _x * 2; }, set val(v) { _x = v; } }; obj.val = 21; obj.val;"
  r.check "Phase4 #49: Js.Eval executes object literal getter & setter" (gVal == .num 42.0)
  let dpVal ← Js.evalJsProgramStr sc
    "var o2 = {}; Object.defineProperty(o2, 'deps', { get: function() { return ['a', 'b']; } }); o2.deps.join(',');"
  r.check "Phase4 #49: Js.Eval Object.defineProperty getter works" (dpVal == .str "a,b")
  let subVal ← Js.evalJsProgramStr sc "'abcdef'.substring(4, 2) + ':' + 'abcdef'.substring(-3, 2);"
  r.check "Phase4 #49: String.prototype.substring swaps start>end & clamps negatives" (subVal == .str "cd:ab")
  let cbRep ← Js.evalJsProgramStr sc "'a1b2'.replace(/\\d/g, function(m) { return '[' + m + ']'; });"
  r.check "Phase4 #49: String.prototype.replace supports callback functions" (cbRep == .str "a[1]b[2]")
  let destr ← Js.evalJsProgramStr sc "var { a = 7, ...rest } = { b: 2, c: 3 }; a + rest.b + rest.c;"
  r.check "Phase4 #46/#49: object destructuring default + ...rest" (destr == .num 12.0)

  -- 5. #49: ParseTools i64 shift sync under WASM_BIGINT=0 & EM_JS compact pointer param extraction
  r.checkEq "Phase4 #49: makeGetValuePure i64 under WASM_BIGINT=0 uses HEAP32 >>2"
    (Js.makeGetValuePure "ptr" "0" "i64" false 0 false false) "HEAP32[((ptr)>>2)]"
  r.checkEq "Phase4 #49: makeGetValuePure i64 under WASM_BIGINT=1 uses HEAP64 >>3"
    (Js.makeGetValuePure "ptr" "0" "i64" false 0 false true) "HEAP64[((ptr)>>3)]"
  r.checkEq "Phase4 #49: extractEmJsParamName handles int*p" (extractEmJsParamName "int*p") (some "p")
  r.checkEq "Phase4 #49: extractEmJsParamName handles void**pp" (extractEmJsParamName "void**pp") (some "pp")
  r.checkEq "Phase4 #49: extractEmJsParamName handles const char *const s" (extractEmJsParamName "const char *const s") (some "s")
  r.checkEq "Phase4 #49: extractEmJsParamName handles int buf[16]" (extractEmJsParamName "int buf[16]") (some "buf")
  r.checkEq "Phase4 #49: extractEmJsParamName handles void" (extractEmJsParamName "void") none

  -- 6. #43, #44, #55: FilePackager trailing slash, WebIdlBinder topo sort + negative defaults + stackSave + wasm64, Profiler XSS escaping
  r.checkEq "Phase4 #43: FilePackager strips trailing slash on /data/"
    (Tools.parseSrcDstSpec "assets@/data/") ("assets", "/data")
  let idlSrc := "interface Child : Parent { void greet(optional long x = -1, DOMString s); }; interface Parent { void Parent(); };"
  match Tools.parseWebIdl idlSrc with
  | .error e => r.check s!"Phase4 #44: parseWebIdl failed: {e}" false
  | .ok decls =>
    let (_, jsGlue) := Tools.generateWebIdlGlue decls true
    let parentPos := (jsGlue.splitOn "function Parent()").headD "" |>.length
    let childPos := (jsGlue.splitOn "function Child()").headD "" |>.length
    r.check "Phase4 #44: WebIdlBinder emits Parent before Child (topological order)" (parentPos < childPos)
    r.check "Phase4 #44: WebIdlBinder wraps DOMString call with stackSave/stackRestore"
      (strContainsSubstr jsGlue "stackSave()" && strContainsSubstr jsGlue "stackRestore(sp)")
    r.check "Phase4 #44: WebIdlBinder --wasm64 emits wrapPointer(0n)"
      (strContainsSubstr jsGlue "wrapPointer(0n)")
  let profHtml := Tools.renderEmProfileHtml 1 1 "[{\"name\":\"</pre><script>alert(1)</script>\"}]"
  r.check "Phase4 #55: Profiler HTML escapes </pre><script> XSS payload"
    (!strContainsSubstr profHtml "<script>" && strContainsSubstr profHtml "&lt;/pre&gt;&lt;script&gt;")

def testPr56ReviewFixes (r : TestRunner) : IO Unit := do
  -- P0-1: Valid Wasm validator cases (atomic.notify, SIMD128 arities, polymorphic unreachable, WasmGC, subtyped func)
  let mkMod (types : Array Wasm.FuncType) (fnTypeIdx : Nat) (instrs : Array Wasm.Instr)
      (mems : Array Wasm.Limits := #[{ flags := 0, initial := 1 }])
      (tables : Array Wasm.TableType := #[])
      (globals : Array Wasm.GlobalDef := #[])
      (exports : Array Wasm.Export := #[])
      (tags : Array Wasm.TagType := #[])
      (startFn : Option Nat := none)
      (gcGroups : Array Wasm.RecGroup := #[]) : Wasm.WasmModule :=
    { types := types, funcTypes := #[fnTypeIdx], memories := mems, tables := tables,
      globals := globals, exports := exports, tags := tags, start := startFn,
      gcTypeGroups := gcGroups,
      codes := #[{ locals := #[], instrs := instrs }] }

  -- 1. memory.atomic.notify (0xfe 0x00) pops 2 (addr, count), not 3
  let mNotify := mkMod #[{ params := #[], results := #[.i32] }] 0 #[
    .i32Const 99, .i32Const 0, .i32Const 1, .atomicMem 0 { align := 2, offset := 0 },
    .simple 0x1a, -- drop notify result, leaving 99
    .simple 0x0b
  ]
  r.check "PR56 P0-1: memory.atomic.notify pops 2 operands (preserves operand underneath)"
    (Wasm.Spec.validateWasmModule mNotify).isOk

  -- 2. SIMD128 exact arities: f32x4.add (228), v128.not (77), f64x2.mul (242), i8x16.swizzle (14), i16x8.bitmask (132), i16x8.q15mulr_sat_s (130), relaxed 273/274/275
  let zeroV128 := Wasm.Instr.simdBytes16 12 (ByteArray.mk (Array.replicate 16 0))
  let mSimd := mkMod #[{ params := #[], results := #[.i32] }] 0 #[
    zeroV128, zeroV128, .simdNoImm 228, -- f32x4.add (2->1)
    .simdNoImm 77,                       -- v128.not (1->1)
    zeroV128, .simdNoImm 242,            -- f64x2.mul (2->1)
    zeroV128, .simdNoImm 14,             -- i8x16.swizzle (2->1)
    zeroV128, .simdNoImm 130,            -- i16x8.q15mulr_sat_s (2->1)
    .simdNoImm 132,                      -- i16x8.bitmask (1->1 i32)
    .simple 0x0b
  ]
  r.check "PR56 P0-1: SIMD128 f32x4.add/v128.not/f64x2.mul/swizzle/q15mulr/bitmask validate"
    (Wasm.Spec.validateWasmModule mSimd).isOk
  r.checkEq "PR56 P0-1: simdSimpleArity 275 is ternary (3,1)" (Wasm.Spec.simdSimpleArity 275) (3, 1)
  r.checkEq "PR56 P0-1: simdSimpleArity 273 is binary (2,1)" (Wasm.Spec.simdSimpleArity 273) (2, 1)
  r.checkEq "PR56 P0-1: simdSimpleArity 274 is binary (2,1)" (Wasm.Spec.simdSimpleArity 274) (2, 1)

  -- 3. Stack polymorphism: unreachable + i32.atomic.store (0xfe 0x17)
  let mUnreachAtomic := mkMod #[{ params := #[], results := #[] }] 0 #[
    .simple 0x00, .atomicMem 0x17 { align := 2, offset := 0 }, .simple 0x0b
  ]
  r.check "PR56 P0-1: unreachable + i32.atomic.store validates (stack polymorphism)"
    (Wasm.Spec.validateWasmModule mUnreachAtomic).isOk

  -- 4. WasmGC struct.new + struct.set + subtyped func
  let gcSubGroups : Array Wasm.RecGroup := #[
    { explicitRec := false, subtypes := #[{ isFinal := false, explicitSub := true, comp := .func { params := #[], results := #[] } }] },
    { explicitRec := false, subtypes := #[{ comp := .struct #[{ storage := .val .i32, mutable := true }] }] }
  ]
  let mGc := mkMod #[{ params := #[], results := #[] }, { params := #[], results := #[] }] 0 #[
    .i32Const 7, .gcTypeImm 0x00 1, -- struct.new 1
    .i32Const 42, .gcTypeFieldImm 0x05 1 0, -- struct.set 1 0
    .i32Const 0, .callIndirect 0 0, -- call_indirect on subtyped GC func type 0
    .simple 0x0b
  ] (tables := #[{ elemType := .funcref, limits := { flags := 0, initial := 1 } }]) (gcGroups := gcSubGroups)
  r.check "PR56 P0-1: WasmGC struct.new/struct.set and subtyped GC func validate"
    (Wasm.Spec.validateWasmModule mGc).isOk
  r.check "PR56 P0-1: internFuncType never aliases non-final/subtyped GC func type 0"
    ((mGc.internFuncType { params := #[], results := #[] }).2 == 2)

  -- P0-2: All 8 false-acceptance regressions + fail-closed unknown opcodes
  -- FA1: br_table mismatched label types ([] vs [i32])
  let mFa1 := mkMod #[{ params := #[], results := #[] }] 0 #[
    .block .empty,
      .block (.valType .i32),
        .i32Const 0, .brTable #[0] 1,
      .simple 0x0b, .simple 0x1a,
    .simple 0x0b, .simple 0x0b
  ]
  r.check "PR56 P0-2 FA1: br_table with mismatched label types rejected"
    (!(Wasm.Spec.validateWasmModule mFa1).isOk)

  -- FA2: untyped select on funcref rejected
  let mFa2 := mkMod #[{ params := #[], results := #[.funcref] }] 0 #[
    .refNull (-16), .refNull (-16), .i32Const 1, .simple 0x1b, .simple 0x0b
  ]
  r.check "PR56 P0-2 FA2: untyped select on funcref rejected"
    (!(Wasm.Spec.validateWasmModule mFa2).isOk)

  -- FA3: duplicate export names rejected
  let mFa3 := mkMod #[{ params := #[], results := #[] }] 0 #[.simple 0x0b]
    (exports := #[{ name := "dup", kind := .func, index := 0 }, { name := "dup", kind := .func, index := 0 }])
  r.check "PR56 P0-2 FA3: duplicate export names rejected"
    (!(Wasm.Spec.validateWasmModule mFa3).isOk)

  -- FA4: start function with non-empty signature rejected
  let mFa4 := mkMod #[{ params := #[.i32], results := #[] }] 0 #[.simple 0x0b] (startFn := some 0)
  r.check "PR56 P0-2 FA4: start function with non-empty signature rejected"
    (!(Wasm.Spec.validateWasmModule mFa4).isOk)

  -- FA5: ref.is_null on i32 rejected
  let mFa5 := mkMod #[{ params := #[], results := #[.i32] }] 0 #[.i32Const 0, .simple 0xd1, .simple 0x0b]
  r.check "PR56 P0-2 FA5: ref.is_null on i32 rejected"
    (!(Wasm.Spec.validateWasmModule mFa5).isOk)

  -- FA6: catch after catch_all rejected
  let mFa6 := mkMod #[{ params := #[], results := #[] }] 0 #[
    .tryLegacy .empty, .simple 0x19, .catchLegacy 0, .simple 0x0b, .simple 0x0b
  ] (tags := #[{ typeIdx := 0 }])
  r.check "PR56 P0-2 FA6: catch after catch_all rejected"
    (!(Wasm.Spec.validateWasmModule mFa6).isOk)

  -- FA7: typed global init expression rejects mismatched type
  let mFa7 := mkMod #[{ params := #[], results := #[] }] 0 #[.simple 0x0b]
    (globals := #[{ valType := .i32, mutable := false, init := #[.i64Const 5, .simple 0x0b] }])
  r.check "PR56 P0-2 FA7: global init type mismatch (i64 for i32) rejected"
    (!(Wasm.Spec.validateWasmModule mFa7).isOk)

  -- FA8: try_table catch payload mismatch with target label rejected
  let mFa8 := mkMod #[{ params := #[], results := #[] }, { params := #[.i32], results := #[] }] 0 #[
    .block .empty,
      .tryTable .empty #[.catch 0 0],
      .simple 0x0b,
    .simple 0x0b, .simple 0x0b
  ] (tags := #[{ typeIdx := 1 }])
  r.check "PR56 P0-2 FA8: try_table catch payload/label mismatch rejected"
    (!(Wasm.Spec.validateWasmModule mFa8).isOk)

  -- Unknown simple opcode & fcNoImm >= 8 fail closed
  let mUnk := mkMod #[{ params := #[], results := #[] }] 0 #[.simple 0xff, .simple 0x0b]
  r.check "PR56 P0-2: unknown simple opcode 0xff fails closed" (!(Wasm.Spec.validateWasmModule mUnk).isOk)
  let mFcBad := mkMod #[{ params := #[], results := #[] }] 0 #[.fcNoImm 99, .simple 0x0b]
  r.check "PR56 P0-2: unknown fcNoImm 99 fails closed" (!(Wasm.Spec.validateWasmModule mFcBad).isOk)

  -- Non-circular CFG verifier rejects forged blocksAt
  let cfgInstrs : Array Wasm.Instr := #[.block .empty, .br 0, .simple 0x0b, .simple 0x0b]
  let bogusBlock : Wasm.Spec.CfgBlockEntry := { kind := .block, startPc := 0, endPc := 1 } -- endPc=1 is br, not end!
  let bogusBlocksAt : Array (List Wasm.Spec.CfgBlockEntry) := #[
    [bogusBlock], [bogusBlock], [], []
  ]
  let bogusSuccs : Array (Array Nat) := #[#[1], #[1], #[3], #[]]
  r.check "PR56 P0-2: verifyWasmCfg rejects forged blocksAt whose endPc is not 0x0b"
    (!Wasm.Spec.verifyWasmCfg cfgInstrs bogusSuccs bogusBlocksAt)

  -- P1-1 / P1-2 / P1-4 / P1-5 / P1-6 regressions
  r.checkEq "PR56 P1-1: parseSafeHttpRelSegments accepts /sub/ directory URL"
    (parseSafeHttpRelSegments "/sub/").toOption (some ["sub"])
  r.check "PR56 P1-1: parseSafeHttpRelSegments rejects /sub//"
    (!(parseSafeHttpRelSegments "/sub//").isOk)
  let sq := Js.Spec.escapeJsSingleQuote "a'+alert(1)+'</script>"
  r.check "PR56 P1-2: escapeJsSingleQuote neutralizes quotes and <script>"
    (!strContainsSubstr sq "</script" && strContainsSubstr sq "\\'")
  let upperHtml := minifyHtml "<SCRIPT>var x = 1; // keep\n</SCRIPT>"
  r.check "PR56 P1-2: minifyHtml preserves uppercase <SCRIPT> body verbatim"
    (strContainsSubstr upperHtml "// keep")
  r.check "PR56 P1-6: AbiFingerprint default rtti is true (matching USE_RTTI=1)"
    (({ } : AbiFingerprint).rtti == true && ({ } : PortAbiKey).rtti == true)
  r.checkEq "PR56 JS-9 moved: topologicalSortInterfaces orders GrandParent -> Parent -> Child"
    (Tools.topologicalSortInterfaces ["Child", "Parent", "GrandParent"]
      (fun nm => match nm with | "Child" => some "Parent" | "Parent" => some "GrandParent" | _ => none))
    ["GrandParent", "Parent", "Child"]

  -- P1-5: tableInitExprs scanned as roots in gcDeadFunctions & remapped in dedupTypes
  let mTblInit : Wasm.WasmModule := {
    types := #[{ params := #[], results := #[] }, { params := #[], results := #[] }],
    funcTypes := #[0, 1],
    tables := #[{ elemType := .funcref, limits := { flags := 0, initial := 1 } }],
    tableInitExprs := #[some #[.refFunc 1, .simple 0x0b]],
    exports := #[{ name := "keep0", kind := .func, index := 0 }],
    codes := #[{ locals := #[], instrs := #[.simple 0x0b] }, { locals := #[], instrs := #[.i32Const 1, .simple 0x1a, .simple 0x0b] }]
  }
  let mGcDead := Wasm.gcDeadFunctions mTblInit
  r.check "PR56 P1-5: gcDeadFunctions preserves func referenced only by tableInitExprs"
    (mGcDead.codes.size == 2)
  let mDedup := Wasm.dedupTypes mTblInit
  r.check "PR56 P1-5: dedupTypes preserves tableInitExprs and collapses duplicate func types"
    (mDedup.types.size == 1 && mDedup.tableInitExprs.size == 1)

  -- P1-4: Js/Modules loadAllLibraries evaluates JS getters on library objects (e.g. setjmp__deps)
  let tmpLibMgr ← TempFiles.create
  try
    let libFile ← tmpLibMgr.get ".js" "getter_lib_"
    IO.FS.writeFile libFile "addToLibrary({ foo: function() { return 1; }, get foo__deps() { return ['bar']; } });"
    let modSc ← Js.JsScope.mkRoot
    Js.installStdJsBuiltins modSc
    let cts ← Js.CompileTimeState.init "." default
    let libMap ← Js.loadAllLibraries modSc cts #[libFile]
    r.check "PR56 P1-4: loadAllLibraries evaluates getter property foo__deps"
      (match libMap.get? "foo" with | some sym => sym.deps.contains "bar" | none => false)
  finally
    tmpLibMgr.clean

  -- Round 2 regressions: Cfg forged catches, Validate FA9-FA13, Js/Eval uncatchable exhaustion & while break, FilePackager ././a/
  -- M5: Forged tryLegacy catches := #[] rejected by verifyWasmCfg, while real buildWasmCfgWithWitness passes!
  let tryInstrs : Array Wasm.Instr := #[
    .tryLegacy .empty, .simple 0x01, .catchLegacy 0, .simple 0x01, .simple 0x0b, .simple 0x0b
  ]
  let forgedTryEntry : Wasm.Spec.CfgBlockEntry := {
    kind := .tryLegacy, startPc := 0, endPc := 4, catches := #[] -- forged empty catches!
  }
  let forgedTryBlocksAt : Array (List Wasm.Spec.CfgBlockEntry) := #[
    [], [forgedTryEntry], [forgedTryEntry], [forgedTryEntry], [forgedTryEntry], []
  ]
  let forgedTrySuccs : Array (Array Nat) := #[#[1], #[2], #[3], #[4], #[5], #[]]
  r.check "PR56 R2 M5: verifyWasmCfg rejects forged tryLegacy with empty catches"
    (!Wasm.Spec.verifyWasmCfg tryInstrs forgedTrySuccs forgedTryBlocksAt)
  r.check "PR56 R2 M5: buildWasmCfgWithWitness on tryLegacy/catchLegacy passes verifyWasmCfg"
    (match Wasm.buildWasmCfgWithWitness tryInstrs with
     | some (succs, blocksAt) => Wasm.Spec.verifyWasmCfg tryInstrs succs blocksAt
     | none => false)

  -- L7 FA9: self-referential defined global init (global.get 0 in global 0) rejected
  let mFa9 := mkMod #[{ params := #[], results := #[] }] 0 #[.simple 0x0b]
    (globals := #[{ valType := .i32, mutable := false, init := #[.globalGet 0, .simple 0x0b] }])
  r.check "PR56 R2 FA9: self-referential defined global.get 0 rejected"
    (!(Wasm.Spec.validateWasmModule mFa9).isOk)

  -- L7 FA10: elem segment init expr type mismatch (i32.const 0 in funcref elem) rejected
  let mFa10 : Wasm.WasmModule := {
    (mkMod #[{ params := #[], results := #[] }] 0 #[.simple 0x0b]
      (tables := #[{ elemType := .funcref, limits := { flags := 0, initial := 1 } }])) with
    elements := #[.activeExprs #[.i32Const 0, .simple 0x0b] #[#[.i32Const 0, .simple 0x0b]]]
  }
  r.check "PR56 R2 FA10: elem segment expr returning i32 for funcref rejected"
    (!(Wasm.Spec.validateWasmModule mFa10).isOk)

  -- L7 FA11: br_table nullable funcref pushed to non-null (ref 0) label rejected
  let mFa11 := mkMod #[{ params := #[], results := #[] }] 0 #[
    .block (.valType (.ref false 0)),
      .refNull (-16), .i32Const 0, .brTable #[0] 0,
    .simple 0x0b, .simple 0x1a, .simple 0x0b
  ]
  r.check "PR56 R2 FA11: br_table nullable funcref -> non-null (ref 0) label rejected"
    (!(Wasm.Spec.validateWasmModule mFa11).isOk)

  -- L7 FA12: br_on_null targeting [f64] label with only funcref on stack rejected
  let mFa12 := mkMod #[{ params := #[], results := #[] }] 0 #[
    .block (.valType .f64),
      .refNull (-16), .brOnNull 0, .simple 0x1a, .f64Const 0,
    .simple 0x0b, .simple 0x1a, .simple 0x0b
  ]
  r.check "PR56 R2 FA12: br_on_null targeting [f64] label with funcref rejected"
    (!(Wasm.Spec.validateWasmModule mFa12).isOk)

  -- L7 FA13: atomicMem i32.atomic.store (0x17) given f64 value rejected
  let mFa13 := mkMod #[{ params := #[], results := #[] }] 0 #[
    .i32Const 0, .f64Const 0, .atomicMem 0x17 { align := 2, offset := 0 }, .simple 0x0b
  ]
  r.check "PR56 R2 FA13: i32.atomic.store given f64 value rejected"
    (!(Wasm.Spec.validateWasmModule mFa13).isOk)

  -- M4: Js/Eval loop exhaustion is uncatchable by JS try/catch & while-break does not re-evaluate test
  let evalSc ← Js.JsScope.mkRoot
  Js.installStdJsBuiltins evalSc
  let loopCaught ← try
    let _ ← Js.evalJsProgramStr evalSc "try { while (true) {} } catch (e) { 'swallowed'; }"
    pure true
  catch _ =>
    pure false
  r.check "PR56 R2 M4: Js.Eval loop fuel exhaustion cannot be swallowed by JS try/catch" (!loopCaught)
  let whileBreakVal ← Js.evalJsProgramStr evalSc
    "var c = 0; function cond() { c++; return true; } while (cond()) { break; } c;"
  r.check "PR56 R2 M4: Js.Eval while-break evaluates condition once without spurious throw"
    (whileBreakVal == .num 1.0)

  -- Item 8: FilePackager normalizeVirtualDstPath removes inner "." segments
  r.checkEq "PR56 R2: normalizeVirtualDstPath strips inner dot segments (././a/ -> /a)"
    (Tools.normalizeVirtualDstPath "././a/") "/a"

  -- Round 3 regressions: Validate.lean br_on_non_null/br_on_null nullability stripping + tableInitExprs imported-global cap
  let mBrNonNull := mkMod #[{ params := #[], results := #[] }] 0 #[
    .block (.valType (.ref false 0)),
      .refNull 0, .brOnNonNull 0, .refFunc 0,
    .simple 0x0b, .simple 0x1a, .simple 0x0b
  ]
  r.check "PR56 R3: br_on_non_null strips nullability (ref null 0 -> ref 0)"
    (Wasm.Spec.validateWasmModule mBrNonNull).isOk

  let mBrNullFall := mkMod #[{ params := #[], results := #[] }] 0 #[
    .block (.valType (.ref false 0)),
      .block .empty,
        .refNull 0, .brOnNull 0, .br 1,
      .simple 0x0b,
      .refFunc 0,
    .simple 0x0b, .simple 0x1a, .simple 0x0b
  ]
  r.check "PR56 R3: br_on_null fallthrough narrows nullable ref to non-null (ref 0)"
    (Wasm.Spec.validateWasmModule mBrNullFall).isOk

  let mTblInitDefGlobal : Wasm.WasmModule := {
    (mkMod #[{ params := #[], results := #[] }] 0 #[.simple 0x0b]
      (tables := #[{ elemType := .funcref, limits := { flags := 0, initial := 1 } }])
      (globals := #[{ valType := .funcref, mutable := false, init := #[.refNull (-16), .simple 0x0b] }])) with
    tableInitExprs := #[some #[.globalGet 0, .simple 0x0b]]
  }
  r.check "PR56 R3: tableInitExprs rejects reference to defined (non-imported) global 0"
    (!(Wasm.Spec.validateWasmModule mTblInitDefGlobal).isOk)

def testElasticStackHardening57To61 (r : TestRunner) : IO Unit := do
  let runNodeWasm (wasmBytes : ByteArray) (jsScript : String) : IO (UInt32 × String × String) := do
    let tmp ← IO.FS.createTempDir
    try
      let p := tmp / "test.wasm"
      IO.FS.writeBinFile p wasmBytes
      let out ← IO.Process.output {
        cmd := "node"
        args := #["--stack-size=384", "-e", s!"const fs=require('fs');const WASM_PATH='{p}';{jsScript}"]
      }
      return (out.exitCode, strTrim out.stdout, strTrim out.stderr)
    finally
      removeRecursive tmp

  -- ==========================================================================
  -- 1. Issue #57: Trap Recovery (ELASTIC_STACK_MAX_BYTES, mid-spill div-by-zero,
  --    table_wrap post-trap guard, active RefSpillTable, & catch_all+rethrow non-false-positive!)
  -- ==========================================================================
  -- 57a + 57b: rec(n) traps on div-by-zero when n == -777 (after spilling!), AND hits maxBytes on rec(50000);
  -- table_call(n) calls rec indirectly via table_wrap (forceRootTableWrap = false!).
  let mod57 : Wasm.WasmModule := {
    types := #[
      { params := #[.i32], results := #[.i32] },
      { params := #[], results := #[.i32] }
    ]
    funcTypes := #[0, 0, 1, 1]
    tables := #[{ elemType := .funcref, limits := { flags := 0, initial := 1 } }]
    memories := #[{ flags := 0, initial := 1 }]
    elements := #[.activeFuncs #[.i32Const 0, .simple 0x0b] #[0]]
    exports := #[
      { name := "rec", kind := .func, index := 0 },
      { name := "table_call", kind := .func, index := 1 },
      { name := "__lean_emscripten_elastic_stack_bytes", kind := .func, index := 2 },
      { name := "__lean_emscripten_elastic_stack_depth", kind := .func, index := 3 }
    ]
    codes := #[
      -- fn 0 (rec): if n <= 0 return 0; if n == 1 && global? No: if n == 99999 -> div-by-zero when n == 99970!
      -- Specifically: if n == 99970 trap via 1/0; if n <= 0 return 0; else return rec(n - 1) + 1
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 99970, .simple 0x46, .«if» .empty,
            .i32Const 1, .i32Const 0, .simple 0x6d, .simple 0x1a,
          .simple 0x0b,
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty,
            .i32Const 0, .simple 0x0f,
          .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 0, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] },
      -- fn 1 (table_call): call_indirect type 0 table 0 idx 0 -> calls table_wrap(rec)!
      { locals := #[], instrs := #[.localGet 0, .i32Const 0, .callIndirect 0 0, .simple 0x0b] },
      -- fn 2 & 3: elastic stack introspection intrinsics
      { locals := #[], instrs := #[.i32Const 0, .simple 0x0b] },
      { locals := #[], instrs := #[.i32Const 0, .simple 0x0b] }
    ]
  }
  let res57 := Wasm.applyElasticStackPass mod57 { segmentDepth := 4, slabBytes := 65536, maxBytes := 65536 }
  r.check "Issue #57: trap-recovery module validates in ElasticStack & Spec.validateWasmModule"
    (res57.validated && res57.error?.isNone && (Wasm.Spec.validateWasmModule res57.wasmModule).isOk)
  let (ec57, out57, err57) ← runNodeWasm (Wasm.encodeModule res57.wasmModule) "
    const m = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(WASM_PATH)));
    const e = m.exports;
    let t1 = false, t2 = false;
    try { e.rec(50000); } catch (_) { t1 = true; }
    const afterMax = e.rec(3);
    const b1 = e.__lean_emscripten_elastic_stack_bytes();
    const d1 = e.__lean_emscripten_elastic_stack_depth();
    const afterMaxTbl = e.table_call(25);
    try { e.rec(99990); } catch (_) { t2 = true; }
    const afterDivTbl = e.table_call(12);
    const afterDivExp = e.rec(40);
    const b2 = e.__lean_emscripten_elastic_stack_bytes();
    const d2 = e.__lean_emscripten_elastic_stack_depth();
    console.log([t1, afterMax, b1, d1, afterMaxTbl, t2, afterDivTbl, afterDivExp, b2, d2].join(','));
  "
  r.checkEq s!"Issue #57: maxBytes & mid-spill div-by-zero traps fully recover via export_wrap & table_wrap (err={err57})"
    s!"{ec57}:{out57}" "0:true,3,0,0,25,true,12,40,0,0"

  -- 57c: Trap with active RefSpillTable (both BEFORE table growth AND AFTER ref spilling!)
  let mod57Ref : Wasm.WasmModule := {
    types := #[{ params := #[.i32, .externref], results := #[.i32, .externref] }]
    funcTypes := #[0]
    memories := #[{ flags := 0, initial := 1 }]
    exports := #[{ name := "rec_ref", kind := .func, index := 0 }]
    codes := #[
      -- if n == -1 -> trap immediately (BEFORE RefSpillTable has ever grown, rt.gLimit == 0!)
      -- if n == 1000 -> trap mid-spill (AFTER RefSpillTable has grown and holds externref frames!)
      -- if n <= 0 -> return (0, ref)
      -- else -> let (s, r) = rec_ref(n - 1, ref); return (s + 1, r)
      { locals := #[{ count := 1, valType := .i32 }, { count := 1, valType := .externref }],
        instrs := #[
          .localGet 0, .i32Const (-1), .simple 0x46, .«if» .empty, .simple 0x00, .simple 0x0b,
          .localGet 0, .i32Const 1000, .simple 0x46, .«if» .empty, .simple 0x00, .simple 0x0b,
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty,
            .i32Const 0, .localGet 1, .simple 0x0f,
          .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .localGet 1, .call 0,
          .localSet 3, .localSet 2,
          .localGet 2, .i32Const 1, .simple 0x6a, .localGet 3, .simple 0x0b
        ] }
    ]
  }
  let res57Ref := Wasm.applyElasticStackPass mod57Ref { segmentDepth := 4, slabBytes := 65536, maxBytes := 1048576 }
  r.check "Issue #57c: RefSpillTable trap-recovery module validates"
    (res57Ref.validated && res57Ref.error?.isNone && (Wasm.Spec.validateWasmModule res57Ref.wasmModule).isOk)
  let (ec57Ref, out57Ref, err57Ref) ← runNodeWasm (Wasm.encodeModule res57Ref.wasmModule) "
    const m = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(WASM_PATH)));
    const o1 = { id: 1 }, o2 = { id: 2 }, o3 = { id: 3 };
    let tPre = false, tPost = false;
    try { m.exports.rec_ref(-1, o1); } catch (_) { tPre = true; }
    const r1 = m.exports.rec_ref(30, o2);
    try { m.exports.rec_ref(1020, o1); } catch (_) { tPost = true; }
    const r2 = m.exports.rec_ref(40, o3);
    console.log([tPre, r1[0], r1[1] === o2, tPost, r2[0], r2[1] === o3].join(','));
  "
  r.checkEq s!"Issue #57c: RefSpillTable pre-growth & mid-spill trap recovery preserves externref identity (err={err57Ref})"
    s!"{ec57Ref}:{out57Ref}" "0:true,30,true,true,40,true"

  -- 57d: Anti-false-positive — target call inside non-hoisted Legacy EH `catch_all + rethrow` arm
  -- MUST NOT falsely trigger emitTrapRecoverySanitize and wipe outer spilled frames!
  let mod57Rethrow : Wasm.WasmModule := {
    types := #[
      { params := #[.i32], results := #[.i32] },
      { params := #[], results := #[] }
    ]
    funcTypes := #[0, 0, 0]
    memories := #[{ flags := 0, initial := 1 }]
    globals := #[{ valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] }]
    tags := #[{ attr := 0, typeIdx := 1 }]
    exports := #[
      { name := "outer", kind := .func, index := 2 },
      { name := "g", kind := .global, index := 0 }
    ]
    codes := #[
      -- fn 0 (helper_target): recursive sum(n) adding to global 0 once at base case
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty,
            .globalGet 0, .i32Const 1, .simple 0x6a, .globalSet 0,
            .i32Const 0, .simple 0x0f,
          .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 0, .localGet 0, .simple 0x6a, .simple 0x0b
        ] },
      -- fn 1 (rec_throw): at n == 0 throws tag 0; at n == 1 catches_all, calls helper_target(10), rethrows 0!
      { locals := #[{ count := 1, valType := .i32 }], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty, .throw 0, .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x46, .«if» .empty,
            .tryLegacy .empty,
              .i32Const 0, .call 1, .simple 0x1a,
            .simple 0x19, -- catch_all
              .i32Const 10, .call 0, .globalGet 0, .simple 0x6a, .globalSet 0,
              .rethrow 0,
            .simple 0x0b,
          .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 1, .localSet 1,
          .localGet 1, .localGet 0, .simple 0x6a, .simple 0x0b
        ] },
      -- fn 2 (outer): calls rec_throw(n) inside try/catch 0; also calls helper_target(n) around it to verify outer spills survive!
      { locals := #[{ count := 1, valType := .i32 }], instrs := #[
          .localGet 0, .i32Const 20, .simple 0x46, .«if» .empty,
            .tryLegacy .empty,
              .i32Const 20, .call 1, .simple 0x1a,
            .catchLegacy 0,
              .i32Const 1000, .localSet 1,
            .simple 0x0b,
            .localGet 1, .simple 0x0f,
          .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 2, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] }
    ]
  }
  let res57Rethrow := Wasm.applyElasticStackPass mod57Rethrow {
    segmentDepth := 4, useLegacyExceptions := some true
  }
  r.check "Issue #57d: catch_all+rethrow with nested target call validates"
    (res57Rethrow.validated && res57Rethrow.error?.isNone && (Wasm.Spec.validateWasmModule res57Rethrow.wasmModule).isOk)
  let (ec57R, out57R, err57R) ← runNodeWasm (Wasm.encodeModule res57Rethrow.wasmModule) "
    const m = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(WASM_PATH)));
    const r = m.exports.outer(40);
    console.log(r + ',' + m.exports.g.value);
  "
  -- outer(40) spills 20 frames down to outer(20) -> calls rec_throw(20) (spills 20 frames) -> catches_all at n=1,
  -- calls helper_target(10) (sum=55, g += 1 -> 1, then g += 55 -> 56), rethrows -> caught at outer(20) returning 1000
  -- -> outer(21..40) unwind/rewind cleanly adding 20 -> 1020!
  r.checkEq s!"Issue #57d: catch_all+rethrow target call preserves outer spilled frames (err={err57R})"
    s!"{ec57R}:{out57R}" "0:1020,56"

  -- ==========================================================================
  -- 2. Issue #58: EVAL_CTORS Multi-Memory Guard + Pass Ordering
  -- ==========================================================================
  let mod58 : Wasm.WasmModule := {
    types := #[
      { params := #[], results := #[] },
      { params := #[.i32], results := #[.i32] }
    ]
    funcTypes := #[0, 1]
    memories := #[{ flags := 0, initial := 1 }]
    exports := #[
      { name := "memory", kind := .memory, index := 0 },
      { name := "__wasm_call_ctors", kind := .func, index := 0 },
      { name := "rec", kind := .func, index := 1 }
    ]
    codes := #[
      -- fn 0 (__wasm_call_ctors): mem0[0] = 0x11223344; mem0[1024] = rec(5) (= 15)
      { locals := #[], instrs := #[
          .i32Const 0, .i32Const 0x11223344, .memOp 0x36 { align := 2, offset := 0 },
          .i32Const 1024, .i32Const 5, .call 1, .memOp 0x36 { align := 2, offset := 0 },
          .simple 0x0b
        ] },
      -- fn 1 (rec): sum 1..n
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty, .i32Const 0, .simple 0x0f, .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 1, .localGet 0, .simple 0x6a, .simple 0x0b
        ] }
    ]
  }
  -- 58a: Manual reversed order (ElasticStack FIRST, then evalCtors) MUST fail closed on memory[1] without corrupting mem0[0]!
  let es58a := Wasm.applyElasticStackPass mod58 { segmentDepth := 2 }
  let ctor58a := Wasm.evalCtors es58a.wasmModule #["__wasm_call_ctors"]
  r.check "Issue #58a: evalCtors on ElasticStack-instrumented module validates cleanly"
    (es58a.validated && (Wasm.Spec.validateWasmModule ctor58a.wasmModule).isOk)
  let (ec58a, out58a, err58a) ← runNodeWasm (Wasm.encodeModule ctor58a.wasmModule) "
    const m = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(WASM_PATH)));
    m.exports.__wasm_call_ctors();
    const u32 = new Uint32Array(m.exports.memory.buffer);
    console.log(u32[0].toString(16) + ',' + u32[256] + ',' + m.exports.rec(10));
  "
  r.checkEq s!"Issue #58a: CtorEval multi-memory guard prevents mem0[0] corruption even when run after ElasticStack (err={err58a})"
    s!"{ec58a}:{out58a}" "0:11223344,15,55"

  -- 58b: Full pipeline optimizeWasmModuleChecked runs evalCtors BEFORE ElasticStack (fully evaluating ctors!)
  let opt58b := Wasm.optimizeWasmModuleChecked mod58 {
    optLevel := 2,
    evalCtorsNames := #["__wasm_call_ctors"],
    elasticStack := true,
    elasticStackConfig := { segmentDepth := 4 }
  }
  match opt58b with
  | .error e => r.check s!"Issue #58b: optimizeWasmModuleChecked failed: {e}" false
  | .ok (m58b, _, _) =>
    r.check "Issue #58b: optimizeWasmModuleChecked(EVAL_CTORS + ELASTIC_STACK) passes Spec.validateWasmModule"
      (Wasm.Spec.validateWasmModule m58b).isOk
    let (ec58b, out58b, err58b) ← runNodeWasm (Wasm.encodeModule m58b) "
      const m = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(WASM_PATH)));
      const u32 = new Uint32Array(m.exports.memory.buffer);
      // Even BEFORE calling __wasm_call_ctors, ctor-eval baked mem0[0] & mem0[1024] into data segments!
      const pre = u32[0].toString(16) + ',' + u32[256];
      m.exports.__wasm_call_ctors();
      const post = u32[0].toString(16) + ',' + u32[256] + ',' + m.exports.rec(5000);
      console.log(pre + '|' + post);
    "
    r.checkEq s!"Issue #58b: EVAL_CTORS runs before ElasticStack and preserves Memory 0 + deep recursion (err={err58b})"
      s!"{ec58b}:{out58b}" "0:11223344,15|11223344,15,12502500"

  -- ==========================================================================
  -- 3. Issue #59: Ref-Typed Signatures, Ref-Typed Indirect Calls, & Direct Validation Seam
  -- ==========================================================================
  -- 59a + 59b: Mutually recursive cycle `f(n, obj) <-> g(n, obj)` with `(i32, externref) -> (i32, externref)`
  -- AND `call_indirect () -> externref` inside `f` in full auto-SCC mode (`ignoreIndirect = false`)!
  let mod59 : Wasm.WasmModule := {
    types := #[
      { params := #[.i32, .externref], results := #[.i32, .externref] },
      { params := #[], results := #[.externref] }
    ]
    funcTypes := #[0, 0, 1]
    tables := #[{ elemType := .funcref, limits := { flags := 0, initial := 2 } }]
    memories := #[{ flags := 0, initial := 1 }]
    elements := #[.activeFuncs #[.i32Const 0, .simple 0x0b] #[1, 2]]
    exports := #[{ name := "f", kind := .func, index := 0 }]
    codes := #[
      -- fn 0 (f): if n <= 0 return (0, call_indirect[idx=1] () -> externref ? no: return (0, obj) after testing call_indirect!)
      { locals := #[{ count := 1, valType := .i32 }, { count := 1, valType := .externref }],
        instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty,
            .i32Const 1, .callIndirect 1 0, .simple 0x1a, -- exercise () -> externref indirect call!
            .i32Const 0, .localGet 1, .simple 0x0f,
          .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .localGet 1, .i32Const 0, .callIndirect 0 0,
          .localSet 3, .localSet 2,
          .localGet 2, .i32Const 1, .simple 0x6a, .localGet 3, .simple 0x0b
        ] },
      -- fn 1 (g): if n <= 0 return (0, obj); else return f(n - 1, obj) + (1, same obj)
      { locals := #[{ count := 1, valType := .i32 }, { count := 1, valType := .externref }],
        instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty,
            .i32Const 0, .localGet 1, .simple 0x0f,
          .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .localGet 1, .call 0,
          .localSet 3, .localSet 2,
          .localGet 2, .i32Const 1, .simple 0x6a, .localGet 3, .simple 0x0b
        ] },
      -- fn 2 (get_null_ext): () -> externref
      { locals := #[], instrs := #[.refNull (-17), .simple 0x0b] }
    ]
  }
  let res59 := Wasm.applyElasticStackPass mod59 { segmentDepth := 4 }
  r.check "Issue #59: externref mutual cycle + () -> externref call_indirect instruments both & validates"
    (res59.validated && res59.error?.isNone && res59.instrumentedCount == 2 &&
     (Wasm.Spec.validateWasmModule res59.wasmModule).isOk)
  let (ec59, out59, err59) ← runNodeWasm (Wasm.encodeModule res59.wasmModule) "
    const m = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(WASM_PATH)));
    const sentinel = { tag: 'elastic-ref-59' };
    const [sum, ref] = m.exports.f(10000, sentinel);
    console.log(sum + ',' + (ref === sentinel));
  "
  r.checkEq s!"Issue #59: (i32, externref) -> (i32, externref) mutual indirect cycle survives depth 10,000 preserving JS identity (err={err59})"
    s!"{ec59}:{out59}" "0:10000,true"

  -- 59c: Direct validation seam closed — corrupting a target body MUST make validateElasticModule return false!
  let badCodes := res59.wasmModule.codes.set! 0 {
    locals := #[], instrs := #[.i64Const 0, .simple 0x0b] -- wrong return type!
  }
  let corrupted59 := { res59.wasmModule with codes := badCodes }
  r.check "Issue #59c: validateElasticModule rejects type-corrupted instrumented target body via Spec.validateFuncBody"
    (!Wasm.validateElasticModule mod59 corrupted59 res59.targetSet res59.spillMemIdx)

  -- ==========================================================================
  -- 4. Issue #60: All Non-Form-0 ElemSegment Variants (.activeExprs, .passiveFuncs,
  --    .activeTableFuncs on Table 1) & Wasm 3.0 tableInitExprs!
  -- ==========================================================================
  let mkIndirectCycleMod (tables : Array Wasm.TableType) (tblInits : Array (Option (Array Wasm.Instr)))
      (elems : Array Wasm.ElemSegment) (initBody : Array Wasm.Instr) (tblIdx : Nat) : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }, { params := #[], results := #[] }]
    funcTypes := #[0, 0, 1]
    tables := tables
    tableInitExprs := tblInits
    memories := #[{ flags := 0, initial := 1 }]
    elements := elems
    exports := #[{ name := "a", kind := .func, index := 0 }, { name := "init_tbl", kind := .func, index := 2 }]
    codes := #[
      -- fn 0 (a): if n <= 0 return 0; else call_indirect[table=tblIdx, idx=0](n - 1) + 1
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty, .i32Const 0, .simple 0x0f, .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .i32Const 0, .callIndirect 0 tblIdx, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] },
      -- fn 1 (b): if n <= 0 return 0; else a(n - 1) + 1
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty, .i32Const 0, .simple 0x0f, .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 0, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] },
      -- fn 2 (init_tbl): optional table.init
      { locals := #[], instrs := initBody ++ #[.simple 0x0b] }
    ]
  }
  -- 60a: .activeExprs (form 4)
  let mod60a := mkIndirectCycleMod
    #[{ elemType := .funcref, limits := { flags := 0, initial := 1 } }] #[]
    #[.activeExprs #[.i32Const 0, .simple 0x0b] #[#[.refFunc 1, .simple 0x0b]]] #[] 0
  let res60a := Wasm.applyElasticStackPass mod60a { segmentDepth := 4 }
  r.check "Issue #60a: .activeExprs discovers full indirect cycle (2 targets) & validates"
    (res60a.validated && res60a.instrumentedCount == 2 && (Wasm.Spec.validateWasmModule res60a.wasmModule).isOk)
  let (ec60a, out60a, err60a) ← runNodeWasm (Wasm.encodeModule res60a.wasmModule) "
    const m = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(WASM_PATH)));
    console.log(m.exports.a(10000));
  "
  r.checkEq s!"Issue #60a: .activeExprs indirect cycle survives depth 10,000 under 384 KiB (err={err60a})"
    s!"{ec60a}:{out60a}" "0:10000"

  -- 60b: .passiveFuncs + table.init (form 1)
  let mod60b := mkIndirectCycleMod
    #[{ elemType := .funcref, limits := { flags := 0, initial := 1 } }] #[]
    #[.passiveFuncs 0x00 #[1]] #[.i32Const 0, .i32Const 0, .i32Const 1, .tableInit 0 0] 0
  let res60b := Wasm.applyElasticStackPass mod60b { segmentDepth := 4 }
  r.check "Issue #60b: .passiveFuncs discovers full indirect cycle (2 targets) & validates"
    (res60b.validated && res60b.instrumentedCount == 2 && (Wasm.Spec.validateWasmModule res60b.wasmModule).isOk)
  let (ec60b, out60b, err60b) ← runNodeWasm (Wasm.encodeModule res60b.wasmModule) "
    const m = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(WASM_PATH)));
    m.exports.init_tbl();
    console.log(m.exports.a(10000));
  "
  r.checkEq s!"Issue #60b: .passiveFuncs + table.init indirect cycle survives depth 10,000 under 384 KiB (err={err60b})"
    s!"{ec60b}:{out60b}" "0:10000"

  -- 60c: .activeTableFuncs on table 1 + non-target callback side-effect isolation (g must be 1, NOT 2!)
  let mod60cFixed : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    funcTypes := #[0, 0, 0]
    tables := #[
      { elemType := .funcref, limits := { flags := 0, initial := 1 } },
      { elemType := .funcref, limits := { flags := 0, initial := 1 } }
    ]
    memories := #[{ flags := 0, initial := 1 }]
    globals := #[{ valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] }]
    elements := #[.activeTableFuncs 1 #[.i32Const 0, .simple 0x0b] 0x00 #[2]]
    exports := #[
      { name := "rec_a", kind := .func, index := 0 },
      { name := "g", kind := .global, index := 0 }
    ]
    codes := #[
      -- fn 0 (rec_a): if n <= 0 return 0; if n == 5 r = call_indirect[tbl 1, idx 0](20); return rec_a(n-1) + r + 1
      { locals := #[{ count := 1, valType := .i32 }], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty, .i32Const 0, .simple 0x0f, .simple 0x0b,
          .localGet 0, .i32Const 5, .simple 0x46, .«if» .empty,
            .i32Const 20, .i32Const 0, .callIndirect 0 1, .localSet 1,
          .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 0, .localGet 1, .simple 0x6a, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] },
      -- fn 1 (rec_b): pure recursive target (sum 1..n -> n)
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty, .i32Const 0, .simple 0x0f, .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 1, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] },
      -- fn 2 (cb, excluded!): calls rec_b(n) (which spills!), increments g once, returns r + 100
      { locals := #[{ count := 1, valType := .i32 }], instrs := #[
          .localGet 0, .call 1, .localSet 1,
          .globalGet 0, .i32Const 1, .simple 0x6a, .globalSet 0,
          .localGet 1, .i32Const 100, .simple 0x6a, .simple 0x0b
        ] }
    ]
    customSections := #[{ name := "name", payload := Wasm.encodeNameSectionPayload {
      funcNames := ({} : Std.HashMap Nat String).insert 0 "rec_a" |>.insert 1 "rec_b" |>.insert 2 "cb"
    } }]
  }
  let res60cF := Wasm.applyElasticStackPass mod60cFixed { segmentDepth := 4, excludeList := #["cb"] }
  r.check "Issue #60c: .activeTableFuncs(table 1) wraps excluded callback cb in depthIsoWrap (exact side-effect test)"
    (res60cF.validated && res60cF.depthIsoDirectCount >= 1 && (Wasm.Spec.validateWasmModule res60cF.wasmModule).isOk)
  let (ec60cF, out60cF, err60cF) ← runNodeWasm (Wasm.encodeModule res60cF.wasmModule) "
    const m = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(WASM_PATH)));
    const ret = m.exports.rec_a(10);
    console.log(ret + ',' + m.exports.g.value);
  "
  -- rec_a(10) = 10 + cb(20) = 10 + (20 + 100) = 130, g MUST be 1 (NOT 2!)
  r.checkEq s!"Issue #60c: .activeTableFuncs(table 1) callback executes side effect exactly once (err={err60cF})"
    s!"{ec60cF}:{out60cF}" "0:130,1"

  -- 60d: Wasm 3.0 tableInitExprs (zero element segments!)
  let mod60d := mkIndirectCycleMod
    #[{ elemType := .funcref, limits := { flags := 0, initial := 1 } }]
    #[some #[.refFunc 1, .simple 0x0b]]
    #[] #[] 0
  let res60d := Wasm.applyElasticStackPass mod60d { segmentDepth := 4 }
  r.check "Issue #60d: Wasm 3.0 tableInitExprs discovers full indirect cycle (2 targets) & validates"
    (res60d.validated && res60d.instrumentedCount == 2 && (Wasm.Spec.validateWasmModule res60d.wasmModule).isOk)
  let (ec60d, out60d, err60d) ← runNodeWasm (Wasm.encodeModule res60d.wasmModule) "
    const m = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(WASM_PATH)));
    console.log(m.exports.a(10000));
  "
  r.checkEq s!"Issue #60d: tableInitExprs indirect cycle survives depth 10,000 under 384 KiB (err={err60d})"
    s!"{ec60d}:{out60d}" "0:10000"

  -- ==========================================================================
  -- 5. Issue #61: All Sub-Items (#61(1) -O2 inlining, #61(2) WasmGC fail-closed,
  --    #61(3) O(1) self/mutual/hybrid/try tail calls, #61(4) mixed 32/64-bit multi-memory)
  -- ==========================================================================
  -- 61(1): -O2 must NOT inline away single-caller helper matched by ELASTIC_STACK_ONLY glob!
  let mod61Inl : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    funcTypes := #[0, 0]
    memories := #[{ flags := 0, initial := 1 }]
    exports := #[{ name := "entry", kind := .func, index := 0 }]
    codes := #[
      -- fn 0 (entry): calls tiny single-caller helper fn 1 (`my_target_rec`)
      { locals := #[], instrs := #[.localGet 0, .call 1, .simple 0x0b] },
      -- fn 1 (my_target_rec): small (10 instrs) single-caller recursive function
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty, .i32Const 0, .simple 0x0f, .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 1, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] }
    ]
    customSections := #[{ name := "name", payload := Wasm.encodeNameSectionPayload {
      funcNames := ({} : Std.HashMap Nat String).insert 0 "entry" |>.insert 1 "my_target_rec"
    } }]
  }
  match Wasm.optimizeWasmModuleChecked mod61Inl {
    optLevel := 2,
    elasticStack := true,
    elasticStackConfig := { segmentDepth := 4, onlyList := #["my_target_*"] }
  } with
  | .error e => r.check s!"Issue #61(1): -O2 + ELASTIC_STACK_ONLY glob unexpectedly failed: {e}" false
  | .ok (m61Inl, _, _) =>
    r.check "Issue #61(1): -O2 protects ELASTIC_STACK_ONLY glob target from inlining & validates"
      (Wasm.Spec.validateWasmModule m61Inl).isOk
    let (ec61i, out61i, err61i) ← runNodeWasm (Wasm.encodeModule m61Inl) "
      const m = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(WASM_PATH)));
      console.log(m.exports.entry(15000));
    "
    r.checkEq s!"Issue #61(1): -O2-protected ELASTIC_STACK_ONLY target survives depth 15,000 under 384 KiB (err={err61i})"
      s!"{ec61i}:{out61i}" "0:15000"

  -- 61(2): Unspillable WasmGC concrete `(ref null 0)` cycle fails closed in auto-SCC mode,
  --        and succeeds cleanly when excluded via `excludeList`!
  let mod61Gc : Wasm.WasmModule := {
    types := #[
      { params := #[], results := #[] },
      { params := #[.i32, .ref true 0], results := #[.i32] }
    ]
    funcTypes := #[1]
    memories := #[{ flags := 0, initial := 1 }]
    exports := #[{ name := "gc_rec", kind := .func, index := 0 }]
    codes := #[
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty, .i32Const 0, .simple 0x0f, .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .localGet 1, .call 0, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] }
    ]
  }
  let res61GcBad := Wasm.applyElasticStackPass mod61Gc { segmentDepth := 4 }
  r.check "Issue #61(2): unspillable WasmGC concrete (ref null 0) cycle fails closed in auto-SCC mode"
    (!res61GcBad.validated && res61GcBad.error?.isSome && res61GcBad.instrumentedCount == 0)
  let res61GcExcl := Wasm.applyElasticStackPass mod61Gc { segmentDepth := 4, excludeList := #["gc_rec"] }
  r.check "Issue #61(2): excluding WasmGC cycle via excludeList allows pass to complete cleanly"
    (res61GcExcl.validated && res61GcExcl.error?.isNone && res61GcExcl.instrumentedCount == 0)

  -- 61(3): O(1) self return_call, O(1) mutual return_call (A <-> B), hybrid non-tail -> tail -> non-tail,
  --        and return_call inside try (must pop inner try per Wasm spec!)
  let mod61Tail : Wasm.WasmModule := {
    types := #[
      { params := #[.i32, .i32], results := #[.i32] }, -- 0: (n, acc) -> i32
      { params := #[.i32], results := #[.i32] },       -- 1: (n) -> i32
      { params := #[], results := #[] },               -- 2: () -> () tag
      { params := #[], results := #[.i32] }            -- 3: () -> i32 intrinsic
    ]
    funcTypes := #[0, 0, 0, 1, 1, 1, 1, 1, 1, 3]
    memories := #[{ flags := 0, initial := 1 }]
    tags := #[{ attr := 0, typeIdx := 2 }]
    exports := #[
      { name := "tail_self", kind := .func, index := 0 },
      { name := "tail_even", kind := .func, index := 1 },
      { name := "hybrid_outer", kind := .func, index := 3 },
      { name := "try_outer", kind := .func, index := 6 },
      { name := "__lean_emscripten_elastic_stack_bytes", kind := .func, index := 9 }
    ]
    codes := #[
      -- fn 0 (tail_self): if n <= 0 return acc; else return_call tail_self(n-1, acc+1)
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty, .localGet 1, .simple 0x0f, .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .localGet 1, .i32Const 1, .simple 0x6a, .returnCall 0, .simple 0x0b
        ] },
      -- fn 1 (tail_even): if n <= 0 return acc; else return_call tail_odd(n-1, acc+1)
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty, .localGet 1, .simple 0x0f, .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .localGet 1, .i32Const 1, .simple 0x6a, .returnCall 2, .simple 0x0b
        ] },
      -- fn 2 (tail_odd): if n <= 0 return acc; else return_call tail_even(n-1, acc+1)
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty, .localGet 1, .simple 0x0f, .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .localGet 1, .i32Const 1, .simple 0x6a, .returnCall 1, .simple 0x0b
        ] },
      -- fn 3 (hybrid_outer): if n <= 0 return hybrid_mid(5000); else return hybrid_outer(n-1) + 1
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty,
            .i32Const 5000, .call 4, .simple 0x0f,
          .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 3, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] },
      -- fn 4 (hybrid_mid): in same SCC via dummy branch? Call fn 5 via return_call! Make it mutually cyclic with fn 5
      { locals := #[], instrs := #[
          .localGet 0, .i32Const (-99), .simple 0x46, .«if» .empty, .i32Const 0, .call 4, .simple 0x0f, .simple 0x0b,
          .localGet 0, .returnCall 5, .simple 0x0b
        ] },
      -- fn 5 (deep_nontail): if n <= 0 return 0; else return deep_nontail(n-1) + 1
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty, .i32Const 0, .simple 0x0f, .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 5, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] },
      -- fn 6 (try_outer): recursive down to 0, then try { call try_mid(10) } catch 0 { 888 }
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty,
            .tryLegacy (.valType .i32),
              .i32Const 10, .call 7,
            .catchLegacy 0,
              .i32Const 888,
            .simple 0x0b, .simple 0x0f,
          .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 6, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] },
      -- fn 7 (try_mid): self-recursive down to 0, at 0 runs `try { return_call thrower(5) } catch 0 { 777 }`!
      -- Per Wasm spec, return_call pops try_mid's try BEFORE entering thrower -> outer MUST catch (888, NOT 777)!
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty,
            .tryLegacy (.valType .i32),
              .i32Const 5, .returnCall 8,
            .catchLegacy 0,
              .i32Const 777,
            .simple 0x0b, .simple 0x0f,
          .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 7, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] },
      -- fn 8 (thrower): self-recursive down to 0, then throws tag 0!
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty, .throw 0, .simple 0x0b,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 8, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] },
      -- fn 9: elastic stack bytes intrinsic
      { locals := #[], instrs := #[.i32Const 0, .simple 0x0b] }
    ]
  }
  let res61Tail64k := Wasm.applyElasticStackPass mod61Tail {
    segmentDepth := 4, slabBytes := 65536, maxBytes := 65536, useLegacyExceptions := some true
  }
  r.check "Issue #61(3): self/mutual/hybrid/try tail-call module (64 KiB cap) validates cleanly"
    (res61Tail64k.validated && res61Tail64k.error?.isNone && (Wasm.Spec.validateWasmModule res61Tail64k.wasmModule).isOk)
  let selfPreserved := res61Tail64k.wasmModule.codes[0]!.instrs.any fun i =>
    match i with | .returnCall 0 => true | _ => false
  r.check "Issue #61(3): self tail call preserves native `return_call 0`" selfPreserved
  let (ec61t1, out61t1, err61t1) ← runNodeWasm (Wasm.encodeModule res61Tail64k.wasmModule) "
    const m = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(WASM_PATH)));
    const s = m.exports.tail_self(100000, 0);
    const b1 = m.exports.__lean_emscripten_elastic_stack_bytes();
    const mut = m.exports.tail_even(100000, 0);
    const b2 = m.exports.__lean_emscripten_elastic_stack_bytes();
    console.log([s, b1, mut, b2].join(','));
  "
  r.checkEq s!"Issue #61(3a): O(1) self (100k) and O(1) mutual (100k) tail calls stay under strict 64 KiB cap with 0 leaked bytes (err={err61t1})"
    s!"{ec61t1}:{out61t1}" "0:100000,0,100000,0"

  let res61Tail1M := Wasm.applyElasticStackPass mod61Tail {
    segmentDepth := 4, slabBytes := 65536, maxBytes := 1048576, useLegacyExceptions := some true
  }
  let (ec61t2, out61t2, err61t2) ← runNodeWasm (Wasm.encodeModule res61Tail1M.wasmModule) "
    const m = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(WASM_PATH)));
    const hyb = m.exports.hybrid_outer(20);
    const tryRes = m.exports.try_outer(20);
    console.log([hyb, tryRes].join(','));
  "
  -- hybrid_outer(20) = 20 + 5000 = 5020; try_outer(20) = 20 + 888 = 908 (proving inner try in try_mid was popped!)
  r.checkEq s!"Issue #61(3b): hybrid non-tail->tail->5000-deep-non-tail and try-pop return_call both exact (err={err61t2})"
    s!"{ec61t2}:{out61t2}" "0:5020,908"

  -- 61(4): Mixed 32-bit mem0 + 64-bit mem1 multi-memory module
  let mod61MixedMem : Wasm.WasmModule := {
    types := #[{ params := #[.i32], results := #[.i32] }]
    funcTypes := #[0]
    memories := #[
      { flags := 0, initial := 1 },                       -- mem 0: 32-bit
      { flags := Wasm.limitsIs64, initial := 1 }          -- mem 1: 64-bit!
    ]
    exports := #[{ name := "rec_mm", kind := .func, index := 0 }]
    codes := #[
      -- fn 0: loads from mem0 (i32 addr 0) and mem1 (i64 addr 0), plus memory.size 0 (i32) + wrap(memory.size 1 (i64))
      { locals := #[], instrs := #[
          .localGet 0, .i32Const 0, .simple 0x4c, .«if» .empty,
            .memorySize 0, .memorySize 1, .simple 0xa7, .simple 0x6a, .simple 0x0f,
          .simple 0x0b,
          .i32Const 0, .memOp 0x28 { align := 2, offset := 0, memIdx := some 0 },
          .i64Const 0, .memOp 0x28 { align := 2, offset := 0, memIdx := some 1 },
          .simple 0x6a,
          .localGet 0, .i32Const 1, .simple 0x6b, .call 0, .simple 0x6a, .i32Const 1, .simple 0x6a, .simple 0x0b
        ] }
    ]
  }
  let res61MM := Wasm.applyElasticStackPass mod61MixedMem { segmentDepth := 4 }
  r.check "Issue #61(4): mixed 32-bit mem0 + 64-bit mem1 target appends spillMemIdx=2 & passes Spec.validateWasmModule"
    (res61MM.validated && res61MM.error?.isNone && res61MM.spillMemIdx == 2 &&
     (Wasm.Spec.validateWasmModule res61MM.wasmModule).isOk)
  let (ec61mm, out61mm, err61mm) ← runNodeWasm (Wasm.encodeModule res61MM.wasmModule) "
    const m = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(WASM_PATH)));
    console.log(m.exports.rec_mm(100));
  "
  -- rec_mm(100) = 100 + (memory.size 0 = 1) + (memory.size 1 = 1) = 102
  r.checkEq s!"Issue #61(4): mixed 32/64-bit multi-memory module runs cleanly in V8 (err={err61mm})"
    s!"{ec61mm}:{out61mm}" "0:102"

def main : IO UInt32 := do
  let r : TestRunner := { passed := ← IO.mkRef 0, failed := ← IO.mkRef 0 }
  testEncodings r
  testUtilsAndConfig r
  testSettingsAndCmdline r
  testWasmEngine r
  testJsCompilerAndOptimizer r
  testSystemLibsPortsAndCompile r
  testCompanionTools r
  testWasmSizePasses r
  testFormalizationHardening r
  testIssues1To7Regression r
  testLocalColoringTailCallAndElasticStack r
  testTier1GenericFeatures r
  testElasticScalingAndParityFixes r
  testTrackBPlusPhase0Security r
  testTrackBPlusPhase1WasmSpec r
  testTrackBPlusPhase2DriverAndAbi r
  testTrackBPlusPhase3WasmPasses r
  testTrackBPlusPhase4JsAndTools r
  testPr56ReviewFixes r
  testElasticStackHardening57To61 r
  let p ← r.passed.get
  let f ← r.failed.get
  IO.println s!"LeanEmscripten tests: {p} passed, {f} failed"
  return if f == 0 then 0 else 1



