namespace LeanEmscripten.Encoding

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + n - 10)

def toHex (ba : ByteArray) : String := Id.run do
  let mut chars : Array Char := Array.mkEmpty (ba.size * 2)
  for i in [:ba.size] do
    let b := ba[i]!.toNat
    chars := chars.push (hexDigit (b >>> 4))
    chars := chars.push (hexDigit (b &&& 0x0f))
  return String.ofList chars.toList

private def rotl32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def rotr64 (x : UInt64) (n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

private def readBE32 (ba : ByteArray) (off : Nat) : UInt32 :=
  (ba[off]!.toUInt32 <<< 24) |||
  (ba[off + 1]!.toUInt32 <<< 16) |||
  (ba[off + 2]!.toUInt32 <<< 8) |||
  ba[off + 3]!.toUInt32

private def readBE64 (ba : ByteArray) (off : Nat) : UInt64 :=
  (ba[off]!.toUInt64 <<< 56) |||
  (ba[off + 1]!.toUInt64 <<< 48) |||
  (ba[off + 2]!.toUInt64 <<< 40) |||
  (ba[off + 3]!.toUInt64 <<< 32) |||
  (ba[off + 4]!.toUInt64 <<< 24) |||
  (ba[off + 5]!.toUInt64 <<< 16) |||
  (ba[off + 6]!.toUInt64 <<< 8) |||
  ba[off + 7]!.toUInt64

private def pushBE32 (ba : ByteArray) (v : UInt32) : ByteArray :=
  ba.push (v >>> 24).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push v.toUInt8

private def pushBE64 (ba : ByteArray) (v : UInt64) : ByteArray :=
  ba.push (v >>> 56).toUInt8
    |>.push (v >>> 48).toUInt8
    |>.push (v >>> 40).toUInt8
    |>.push (v >>> 32).toUInt8
    |>.push (v >>> 24).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push v.toUInt8

private def pad64 (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let mut out := msg.push 0x80
  while out.size % 64 != 56 do
    out := out.push 0x00
  out := pushBE64 out bitLen
  return out

private def pad128 (msg : ByteArray) : ByteArray := Id.run do
  let bitLenLow : UInt64 := msg.size.toUInt64 * 8
  let bitLenHigh : UInt64 := (msg.size.toUInt64 >>> 61)
  let mut out := msg.push 0x80
  while out.size % 128 != 112 do
    out := out.push 0x00
  out := pushBE64 out bitLenHigh
  out := pushBE64 out bitLenLow
  return out

/-- Pure Lean FIPS 180-4 SHA-1. -/
def sha1Bytes (msg : ByteArray) : ByteArray := Id.run do
  let padded := pad64 msg
  let mut h0 : UInt32 := 0x67452301
  let mut h1 : UInt32 := 0xEFCDAB89
  let mut h2 : UInt32 := 0x98BADCFE
  let mut h3 : UInt32 := 0x10325476
  let mut h4 : UInt32 := 0xC3D2E1F0
  let numBlocks := padded.size / 64
  for blk in [:numBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 80 0
    for i in [:16] do
      w := w.set! i (readBE32 padded (base + i * 4))
    for i in [16:80] do
      w := w.set! i (rotl32 (w[i - 3]! ^^^ w[i - 8]! ^^^ w[i - 14]! ^^^ w[i - 16]!) 1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    for i in [:80] do
      let (f, k) : UInt32 × UInt32 :=
        if i < 20 then ((b &&& c) ||| ((~~~b) &&& d), 0x5A827999)
        else if i < 40 then (b ^^^ c ^^^ d, 0x6ED9EBA1)
        else if i < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8F1BBCDC)
        else (b ^^^ c ^^^ d, 0xCA62C1D6)
      let temp := rotl32 a 5 + f + e + k + w[i]!
      e := d
      d := c
      c := rotl32 b 30
      b := a
      a := temp
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
  let mut out := ByteArray.emptyWithCapacity 20
  out := pushBE32 out h0
  out := pushBE32 out h1
  out := pushBE32 out h2
  out := pushBE32 out h3
  out := pushBE32 out h4
  return out

def sha1Hex (msg : ByteArray) : String := toHex (sha1Bytes msg)
def sha1String (s : String) : String := sha1Hex s.toUTF8

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

/-- Pure Lean FIPS 180-4 SHA-256. -/
def sha256Bytes (msg : ByteArray) : ByteArray := Id.run do
  let padded := pad64 msg
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let numBlocks := padded.size / 64
  for blk in [:numBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [:16] do
      w := w.set! i (readBE32 padded (base + i * 4))
    for i in [16:64] do
      let s0 := rotr32 w[i - 15]! 7 ^^^ rotr32 w[i - 15]! 18 ^^^ (w[i - 15]! >>> 3)
      let s1 := rotr32 w[i - 2]! 17 ^^^ rotr32 w[i - 2]! 19 ^^^ (w[i - 2]! >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7
    for i in [:64] do
      let S1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + S1 + ch + sha256K[i]! + w[i]!
      let S0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := S0 + maj
      h := g; g := f; f := e; e := d + temp1
      d := c; c := b; b := a; a := temp1 + temp2
    h0 := h0 + a; h1 := h1 + b; h2 := h2 + c; h3 := h3 + d
    h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + h
  let mut out := ByteArray.emptyWithCapacity 32
  for v in #[h0, h1, h2, h3, h4, h5, h6, h7] do
    out := pushBE32 out v
  return out

def sha256Hex (msg : ByteArray) : String := toHex (sha256Bytes msg)
def sha256String (s : String) : String := sha256Hex s.toUTF8

private def sha512K : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817
]

/-- Pure Lean FIPS 180-4 SHA-512. -/
def sha512Bytes (msg : ByteArray) : ByteArray := Id.run do
  let padded := pad128 msg
  let mut h0 : UInt64 := 0x6a09e667f3bcc908
  let mut h1 : UInt64 := 0xbb67ae8584caa73b
  let mut h2 : UInt64 := 0x3c6ef372fe94f82b
  let mut h3 : UInt64 := 0xa54ff53a5f1d36f1
  let mut h4 : UInt64 := 0x510e527fade682d1
  let mut h5 : UInt64 := 0x9b05688c2b3e6c1f
  let mut h6 : UInt64 := 0x1f83d9abfb41bd6b
  let mut h7 : UInt64 := 0x5be0cd19137e2179
  let numBlocks := padded.size / 128
  for blk in [:numBlocks] do
    let base := blk * 128
    let mut w : Array UInt64 := Array.replicate 80 0
    for i in [:16] do
      w := w.set! i (readBE64 padded (base + i * 8))
    for i in [16:80] do
      let s0 := rotr64 w[i - 15]! 1 ^^^ rotr64 w[i - 15]! 8 ^^^ (w[i - 15]! >>> 7)
      let s1 := rotr64 w[i - 2]! 19 ^^^ rotr64 w[i - 2]! 61 ^^^ (w[i - 2]! >>> 6)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0; let mut b := h1; let mut c := h2; let mut d := h3
    let mut e := h4; let mut f := h5; let mut g := h6; let mut h := h7
    for i in [:80] do
      let S1 := rotr64 e 14 ^^^ rotr64 e 18 ^^^ rotr64 e 41
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + S1 + ch + sha512K[i]! + w[i]!
      let S0 := rotr64 a 28 ^^^ rotr64 a 34 ^^^ rotr64 a 39
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := S0 + maj
      h := g; g := f; f := e; e := d + temp1
      d := c; c := b; b := a; a := temp1 + temp2
    h0 := h0 + a; h1 := h1 + b; h2 := h2 + c; h3 := h3 + d
    h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + h
  let mut out := ByteArray.emptyWithCapacity 64
  for v in #[h0, h1, h2, h3, h4, h5, h6, h7] do
    out := pushBE64 out v
  return out

def sha512Hex (msg : ByteArray) : String := toHex (sha512Bytes msg)
def sha512String (s : String) : String := sha512Hex s.toUTF8

end LeanEmscripten.Encoding
