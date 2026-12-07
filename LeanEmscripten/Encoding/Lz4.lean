import Lean.Data.Json

namespace LeanEmscripten.Encoding

/-- Chunk size used by Emscripten's MiniLZ4 (`third_party/mini-lz4.js`). -/
def lz4ChunkSize : Nat := 2048

private def readLE32 (ba : ByteArray) (off : Nat) : UInt32 :=
  ba[off]!.toUInt32 |||
  (ba[off + 1]!.toUInt32 <<< 8) |||
  (ba[off + 2]!.toUInt32 <<< 16) |||
  (ba[off + 3]!.toUInt32 <<< 24)

private def pushLenExt (out : ByteArray) (rem : Nat) : ByteArray := Id.run do
  let mut o := out
  let mut r := rem
  while r >= 255 do
    o := o.push 255
    r := r - 255
  o := o.push (UInt8.ofNat r)
  return o

/-- Pure Lean standard LZ4 raw block compressor. -/
def lz4CompressBlock (src : ByteArray) : ByteArray := Id.run do
  let n := src.size
  if n == 0 then return ByteArray.empty
  let mut out := ByteArray.emptyWithCapacity (n + n / 255 + 16)
  if n < 13 then
    -- All literals
    let tok : Nat := if n >= 15 then 0xf0 else n <<< 4
    out := out.push (UInt8.ofNat tok)
    if n >= 15 then out := pushLenExt out (n - 15)
    for i in [:n] do
      out := out.push src[i]!
    return out
  let hashBits := 12
  let hashSize := 1 <<< hashBits
  let mut hashTable : Array Nat := Array.replicate hashSize 0xffffffff
  let mflimit := n - 12
  let matchlimit := n - 5
  let mut anchor := 0
  let mut ip := 0
  while ip <= mflimit do
    let v := readLE32 src ip
    let h := ((v * 2654435761) >>> (32 - hashBits).toUInt32).toNat &&& (hashSize - 1)
    let ref := hashTable[h]!
    hashTable := hashTable.set! h ip
    if ref != 0xffffffff && ip > ref && ip - ref <= 65535 && readLE32 src ref == v then
      -- Match found!
      let mut matchLen := 4
      while ip + matchLen < matchlimit && src[ref + matchLen]! == src[ip + matchLen]! do
        matchLen := matchLen + 1
      let litLen := ip - anchor
      let mlCode := matchLen - 4
      let tokLit := min litLen 15
      let tokMl := min mlCode 15
      out := out.push (UInt8.ofNat ((tokLit <<< 4) ||| tokMl))
      if litLen >= 15 then
        out := pushLenExt out (litLen - 15)
      for j in [:litLen] do
        out := out.push src[anchor + j]!
      let offset := ip - ref
      out := out.push (UInt8.ofNat (offset &&& 0xff))
      out := out.push (UInt8.ofNat ((offset >>> 8) &&& 0xff))
      if mlCode >= 15 then
        out := pushLenExt out (mlCode - 15)
      ip := ip + matchLen
      anchor := ip
    else
      ip := ip + 1
  -- Emit trailing literals
  let lastLits := n - anchor
  let tokLit := min lastLits 15
  out := out.push (UInt8.ofNat (tokLit <<< 4))
  if lastLits >= 15 then
    out := pushLenExt out (lastLits - 15)
  for j in [:lastLits] do
    out := out.push src[anchor + j]!
  return out

/-- Pure Lean standard LZ4 raw block decompressor. -/
def lz4DecompressBlock (src : ByteArray) : Option ByteArray := Id.run do
  let n := src.size
  let mut out := ByteArray.emptyWithCapacity (n * 2)
  let mut ip := 0
  while ip < n do
    let token := src[ip]!.toNat
    ip := ip + 1
    let mut litLen := token >>> 4
    if litLen == 15 then
      let mut done := false
      while !done do
        if ip >= n then return none
        let b := src[ip]!.toNat
        ip := ip + 1
        litLen := litLen + b
        if b != 255 then done := true
    if ip + litLen > n then return none
    for j in [:litLen] do
      out := out.push src[ip + j]!
    ip := ip + litLen
    if ip == n then
      return some out
    if ip + 2 > n then return none
    let offset := src[ip]!.toNat ||| (src[ip + 1]!.toNat <<< 8)
    ip := ip + 2
    if offset == 0 || offset > out.size then return none
    let mut matchLen := (token &&& 0x0f) + 4
    if (token &&& 0x0f) == 15 then
      let mut done := false
      while !done do
        if ip >= n then return none
        let b := src[ip]!.toNat
        ip := ip + 1
        matchLen := matchLen + b
        if b != 255 then done := true
    let matchStart := out.size - offset
    for j in [:matchLen] do
      out := out.push out[matchStart + j]!
  return some out

/-- Result of `lz4CompressPackage` matching `MiniLZ4.compressPackage` metadata layout. -/
structure Lz4Package where
  data         : ByteArray
  cachedOffset : Nat
  offsets      : Array Nat
  sizes        : Array Nat
  successes    : Array Nat
  deriving Inhabited

/-- Compress a file-packager payload into Emscripten `MiniLZ4` 2048-byte chunks. -/
def lz4CompressPackage (input : ByteArray) : Lz4Package := Id.run do
  let mut chunks : Array ByteArray := #[]
  let mut successes : Array Nat := #[]
  let mut offset := 0
  let mut total := 0
  while offset < input.size do
    let stop := min (offset + lz4ChunkSize) input.size
    let chunk := input.extract offset stop
    offset := stop
    let comp := lz4CompressBlock chunk
    if comp.size < chunk.size then
      chunks := chunks.push comp
      total := total + comp.size
      successes := successes.push 1
    else
      chunks := chunks.push chunk
      total := total + chunk.size
      successes := successes.push 0
  let mut data := ByteArray.emptyWithCapacity (total + lz4ChunkSize * 2)
  let mut offsets : Array Nat := Array.mkEmpty chunks.size
  let mut sizes : Array Nat := Array.mkEmpty chunks.size
  let mut cur := 0
  for c in chunks do
    offsets := offsets.push cur
    sizes := sizes.push c.size
    data := data ++ c
    cur := cur + c.size
  -- Append room for two cached decompressed chunks (matches MiniLZ4 layout)
  data := data ++ ByteArray.mk (Array.replicate (lz4ChunkSize * 2) 0)
  return {
    data := data
    cachedOffset := total
    offsets := offsets
    sizes := sizes
    successes := successes
  }

/-- Serialize `Lz4Package` metadata (with `data: null`) matching `tools/lz4-compress.mjs` stdout JSON. -/
def Lz4Package.toMetadataJson (pkg : Lz4Package) : Lean.Json :=
  Lean.Json.mkObj [
    ("data", .null),
    ("cachedOffset", Lean.toJson pkg.cachedOffset),
    ("cachedIndexes", Lean.toJson (#[-1, -1] : Array Int)),
    ("cachedChunks", .arr #[.null, .null]),
    ("offsets", Lean.toJson pkg.offsets),
    ("sizes", Lean.toJson pkg.sizes),
    ("successes", Lean.toJson pkg.successes)
  ]

end LeanEmscripten.Encoding
