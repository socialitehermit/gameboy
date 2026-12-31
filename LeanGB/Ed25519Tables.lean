namespace LeanGB.Ed25519Tables

/-! ## Pure Lean 4 SHA-512 (FIPS 180-4) -/

private def k512 : Array UInt64 := #[
  (0x428a2f98d728ae22 : UInt64), (0x7137449123ef65cd : UInt64),
  (0xb5c0fbcfec4d3b2f : UInt64), (0xe9b5dba58189dbbc : UInt64),
  (0x3956c25bf348b538 : UInt64), (0x59f111f1b605d019 : UInt64),
  (0x923f82a4af194f9b : UInt64), (0xab1c5ed5da6d8118 : UInt64),
  (0xd807aa98a3030242 : UInt64), (0x12835b0145706fbe : UInt64),
  (0x243185be4ee4b28c : UInt64), (0x550c7dc3d5ffb4e2 : UInt64),
  (0x72be5d74f27b896f : UInt64), (0x80deb1fe3b1696b1 : UInt64),
  (0x9bdc06a725c71235 : UInt64), (0xc19bf174cf692694 : UInt64),
  (0xe49b69c19ef14ad2 : UInt64), (0xefbe4786384f25e3 : UInt64),
  (0x0fc19dc68b8cd5b5 : UInt64), (0x240ca1cc77ac9c65 : UInt64),
  (0x2de92c6f592b0275 : UInt64), (0x4a7484aa6ea6e483 : UInt64),
  (0x5cb0a9dcbd41fbd4 : UInt64), (0x76f988da831153b5 : UInt64),
  (0x983e5152ee66dfab : UInt64), (0xa831c66d2db43210 : UInt64),
  (0xb00327c898fb213f : UInt64), (0xbf597fc7beef0ee4 : UInt64),
  (0xc6e00bf33da88fc2 : UInt64), (0xd5a79147930aa725 : UInt64),
  (0x06ca6351e003826f : UInt64), (0x142929670a0e6e70 : UInt64),
  (0x27b70a8546d22ffc : UInt64), (0x2e1b21385c26c926 : UInt64),
  (0x4d2c6dfc5ac42aed : UInt64), (0x53380d139d95b3df : UInt64),
  (0x650a73548baf63de : UInt64), (0x766a0abb3c77b2a8 : UInt64),
  (0x81c2c92e47edaee6 : UInt64), (0x92722c851482353b : UInt64),
  (0xa2bfe8a14cf10364 : UInt64), (0xa81a664bbc423001 : UInt64),
  (0xc24b8b70d0f89791 : UInt64), (0xc76c51a30654be30 : UInt64),
  (0xd192e819d6ef5218 : UInt64), (0xd69906245565a910 : UInt64),
  (0xf40e35855771202a : UInt64), (0x106aa07032bbd1b8 : UInt64),
  (0x19a4c116b8d2d0c8 : UInt64), (0x1e376c085141ab53 : UInt64),
  (0x2748774cdf8eeb99 : UInt64), (0x34b0bcb5e19b48a8 : UInt64),
  (0x391c0cb3c5c95a63 : UInt64), (0x4ed8aa4ae3418acb : UInt64),
  (0x5b9cca4f7763e373 : UInt64), (0x682e6ff3d6b2b8a3 : UInt64),
  (0x748f82ee5defb2fc : UInt64), (0x78a5636f43172f60 : UInt64),
  (0x84c87814a1f0ab72 : UInt64), (0x8cc702081a6439ec : UInt64),
  (0x90befffa23631e28 : UInt64), (0xa4506cebde82bde9 : UInt64),
  (0xbef9a3f7b2c67915 : UInt64), (0xc67178f2e372532b : UInt64),
  (0xca273eceea26619c : UInt64), (0xd186b8c721c0c207 : UInt64),
  (0xeada7dd6cde0eb1e : UInt64), (0xf57d4f7fee6ed178 : UInt64),
  (0x06f067aa72176fba : UInt64), (0x0a637dc5a2c898a6 : UInt64),
  (0x113f9804bef90dae : UInt64), (0x1b710b35131c471b : UInt64),
  (0x28db77f523047d84 : UInt64), (0x32caab7b40c72493 : UInt64),
  (0x3c9ebe0a15c9bebc : UInt64), (0x431d67c49c100d4c : UInt64),
  (0x4cc5d4becb3e42b6 : UInt64), (0x597f299cfc657e2a : UInt64),
  (0x5fcb6fab3ad6faec : UInt64), (0x6c44198c4a475817 : UInt64)
]

private def initH512 : Array UInt64 := #[
  (0x6a09e667f3bcc908 : UInt64), (0xbb67ae8584caa73b : UInt64),
  (0x3c6ef372fe94f82b : UInt64), (0xa54ff53a5f1d36f1 : UInt64),
  (0x510e527fade682d1 : UInt64), (0x9b05688c2b3e6c1f : UInt64),
  (0x1f83d9abfb41bd6b : UInt64), (0x5be0cd19137e2179 : UInt64)
]

@[inline] private def rotr (x : UInt64) (n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

private def readBe64 (buf : ByteArray) (off : Nat) : UInt64 := Id.run do
  let mut w : UInt64 := 0
  for j in List.range 8 do
    w := (w <<< 8) ||| (buf.get! (off + j)).toUInt64
  return w

def sha512 (msg : ByteArray) : ByteArray := Id.run do
  let mut buf := msg.push 0x80
  while (buf.size + 16) % 128 != 0 do
    buf := buf.push 0
  let bitLo : UInt64 := ((msg.size * 8) % 2^64).toUInt64
  let bitHi : UInt64 := ((msg.size / 2^61) % 2^64).toUInt64
  for j in List.range 8 do
    buf := buf.push ((bitHi >>> (UInt64.ofNat (56 - 8 * j))).toUInt8)
  for j in List.range 8 do
    buf := buf.push ((bitLo >>> (UInt64.ofNat (56 - 8 * j))).toUInt8)
  let mut h0 := initH512[0]!
  let mut h1 := initH512[1]!
  let mut h2 := initH512[2]!
  let mut h3 := initH512[3]!
  let mut h4 := initH512[4]!
  let mut h5 := initH512[5]!
  let mut h6 := initH512[6]!
  let mut h7 := initH512[7]!
  let numBlocks := buf.size / 128
  for blk in List.range numBlocks do
    let base := blk * 128
    let mut w : Array UInt64 := Array.replicate 80 (0 : UInt64)
    for i in List.range 16 do
      w := w.set! i (readBe64 buf (base + i * 8))
    for i in List.range 64 do
      let idx := i + 16
      let w15 := w[idx - 15]!
      let w2 := w[idx - 2]!
      let s0 := (rotr w15 1) ^^^ (rotr w15 8) ^^^ (w15 >>> 7)
      let s1 := (rotr w2 19) ^^^ (rotr w2 61) ^^^ (w2 >>> 6)
      w := w.set! idx (w[idx - 16]! + s0 + w[idx - 7]! + s1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7
    for i in List.range 80 do
      let S1 := (rotr e 14) ^^^ (rotr e 18) ^^^ (rotr e 41)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + S1 + ch + k512[i]! + w[i]!
      let S0 := (rotr a 28) ^^^ (rotr a 34) ^^^ (rotr a 39)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := S0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h
  let mut out := ByteArray.empty
  for k in [h0, h1, h2, h3, h4, h5, h6, h7] do
    for j in List.range 8 do
      out := out.push ((k >>> (UInt64.ofNat (56 - 8 * j))).toUInt8)
  return out

/-! ## Curve25519 / Ed25519 field and group arithmetic -/

/-- Prime field modulus `p = 2^255 - 19`. -/
def p : Nat := 2^255 - 19

/-- Group order `L = 2^252 + 27742317777372353535851937790883648493`. -/
def L : Nat := 2^252 + 27742317777372353535851937790883648493

/-- Twisted Edwards curve parameter `d = -121665/121666 mod p`. -/
def d_ed : Nat :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

@[inline] private def mulP (a b : Nat) : Nat := (a * b) % p
@[inline] private def addP (a b : Nat) : Nat := (a + b) % p
@[inline] private def subP (a b : Nat) : Nat := (a + p - b) % p

/-- Square-and-multiply modular exponentiation. -/
def modPow (base exp mod : Nat) : Nat := Id.run do
  let mut b := base % mod
  let mut e := exp
  let mut acc := 1 % mod
  while e > 0 do
    if e % 2 == 1 then
      acc := (acc * b) % mod
    b := (b * b) % mod
    e := e / 2
  return acc

/-- Multiplicative inverse modulo `p` via Fermat's little theorem. -/
def modInv (a : Nat) : Nat := modPow a (p - 2) p

/-- Extended twisted Edwards coordinates `(X, Y, Z, T)` with `x = X/Z`, `y = Y/Z`, `xy = T/Z`. -/
structure ExtPoint where
  X : Nat
  Y : Nat
  Z : Nat
  T : Nat
  deriving Repr, Inhabited

def identityPoint : ExtPoint := { X := 0, Y := 1, Z := 1, T := 0 }

/-- Ed25519 basepoint `B = (Bx, By)`, with `By = 4/5 mod p` and `Bx` the even root. -/
def baseX : Nat := 15112221349535400772501151409588531511454012693041857206046113283949847762202
def baseY : Nat := 46316835694926478169428394003475163141307993866256225615783033603165251855960

def basePoint : ExtPoint :=
  { X := baseX, Y := baseY, Z := 1, T := (baseX * baseY) % p }

/-- Unified extended-coordinate addition for twisted Edwards `a = -1`. -/
def pointAdd (P Q : ExtPoint) : ExtPoint :=
  let A := mulP (subP P.Y P.X) (subP Q.Y Q.X)
  let B := mulP (addP P.Y P.X) (addP Q.Y Q.X)
  let C := mulP (mulP ((2 * d_ed) % p) P.T) Q.T
  let D := (2 * P.Z * Q.Z) % p
  let E := subP B A
  let F := subP D C
  let G := addP D C
  let H := addP B A
  { X := mulP E F, Y := mulP G H, T := mulP E H, Z := mulP F G }

/-- Extended-coordinate point doubling for twisted Edwards `a = -1`. -/
def pointDouble (P : ExtPoint) : ExtPoint :=
  let A := mulP P.X P.X
  let B := mulP P.Y P.Y
  let C := (2 * P.Z * P.Z) % p
  let D := subP 0 A
  let E := subP (subP (mulP (addP P.X P.Y) (addP P.X P.Y)) A) B
  let G := addP D B
  let F := subP G C
  let H := subP D B
  { X := mulP E F, Y := mulP G H, T := mulP E H, Z := mulP F G }

/-- Scalar multiplication of an extended point by a scalar `< 2^256`. -/
def scalarMul (P : ExtPoint) (k : Nat) : ExtPoint :=
  let rec go : Nat → ExtPoint → ExtPoint
    | 0, acc => acc
    | i + 1, acc =>
      let acc := pointDouble acc
      let acc := if ((k >>> i) &&& 1) == 1 then pointAdd acc P else acc
      go i acc
  go 256 identityPoint

def scalarMulBase (k : Nat) : ExtPoint := scalarMul basePoint k

/-- RFC 8032 point encoding: 32-byte little-endian `y` with the top bit set to `x & 1`. -/
def encodePoint (P : ExtPoint) : ByteArray := Id.run do
  let zinv := modInv P.Z
  let x := mulP P.X zinv
  let y := mulP P.Y zinv
  let y' := if x % 2 == 1 then y + 2^255 else y
  let mut out := ByteArray.empty
  for i in List.range 32 do
    out := out.push (((y' >>> (8 * i)) &&& 0xFF).toUInt8)
  return out

private def leBytesToNatAt (bs : ByteArray) (off len : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc => go i (acc * 256 + (bs.get! (off + i)).toNat)
  go len 0

def leBytesToNat (bs : ByteArray) : Nat :=
  leBytesToNatAt bs 0 bs.size

/-- Decode 32 LE bytes from `h[0..32)`, clear low 3 bits, clear bit 255, set bit 254. -/
def clampedScalar (h : ByteArray) : Nat :=
  let raw := leBytesToNatAt h 0 32
  (raw &&& (2^255 - 8)) ||| 2^254

private def pushLe32 (out : ByteArray) (v : Nat) : ByteArray := Id.run do
  let mut res := out
  for i in List.range 32 do
    res := res.push (((v >>> (8 * i)) &&& 0xFF).toUInt8)
  return res

/-- RFC 8032 public key derivation from a 32-byte seed. -/
def ed25519PubkeyFromSeed (seed : ByteArray) : ByteArray :=
  let h := sha512 seed
  encodePoint (scalarMulBase (clampedScalar h))

/-- RFC 8032 deterministic Ed25519 signing; returns 64 bytes `R || S`. -/
def ed25519SignRef (seed msg : ByteArray) : ByteArray := Id.run do
  let h := sha512 seed
  let a := clampedScalar h
  let mut pref := ByteArray.empty
  for i in List.range 32 do
    pref := pref.push (h.get! (32 + i))
  let A := encodePoint (scalarMulBase a)
  let rHash := sha512 (pref ++ msg)
  let r := leBytesToNat rHash % L
  let R := encodePoint (scalarMulBase r)
  let kHash := sha512 ((R ++ A) ++ msg)
  let k := leBytesToNat kHash % L
  let S := (r + k * a) % L
  return pushLe32 R S

/-! ## Precomputed 16-table radix-16 basepoint comb -/

/--
12,288-byte precomputed basepoint table: 16 tables × 8 multiples × 96 bytes.

Table `t` (for `t = 0..15`) holds multiples `m * (65536^t) * B` for `m = 1..8`
at index `d = m - 1`. Each entry is three 32-byte little-endian field elements:
`(y + x) mod p`, `(y - x) mod p`, `(2 * d_ed * x * y) mod p` in affine coordinates.

Computed at runtime (not reduced by the kernel). -/
def ed25519CombTable : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut bt := basePoint
  for _t in List.range 16 do
    let mut acc := identityPoint
    for _m in List.range 8 do
      acc := pointAdd acc bt
      let zinv := modInv acc.Z
      let x := mulP acc.X zinv
      let y := mulP acc.Y zinv
      out := pushLe32 out ((y + x) % p)
      out := pushLe32 out ((y + p - x) % p)
      out := pushLe32 out (mulP (mulP ((2 * d_ed) % p) x) y)
    for _ in List.range 16 do
      bt := pointDouble bt
  return out

end LeanGB.Ed25519Tables
