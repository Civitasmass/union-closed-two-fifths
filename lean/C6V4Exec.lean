/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

/-!
# Precompiled Pure-Integer Executable Checker (`C6V4Exec`)

Contains ALL pure-`Init` (zero-Mathlib) executable definitions for the `v4` (`> 2/5`)
band certificate verifier:
- `UNIT`, `DEN`, `D2`, `reducedLogLo`, `logLo`, `logTab4096`, `quicklogLoWith`,
  `hbLo`, `hbHi`, `binaryPenalty`, `binaryPenaltyFast`
- `N_cell`
- `segmentInt`, `check6Try`, `check6Tree`
- `BandV4`, `mkBandV4`, `checkSecondary`, `checkGrid`, `checkRowPrices`,
  `checkPassWith`, `checkPass`, `checkTableV4`, `checkBandV4`

Because this module has zero Mathlib imports, `precompileModules = true` compiles it
Compiles directly to native machine code in ~2 seconds, accelerating the 64 band checks by >20x
while using strictly total integer arithmetic (`Nat`, `Int`, `UInt64`, `Int64`).
All soundness theorems live in `C6V4.*` (pure Lean kernel).
-/

@[expose] public section

namespace C6V4

/-! ### 1. Directed Integer Logarithms & Binary Entropy Bounds -/

/-- Fixed log scale `10^21`. -/
def UNIT : Nat := 1000000000000000000000

/-- Factor denominator `10^19` and its square `10^38`. -/
def DEN : Nat := 10000000000000000000
def D2 : Nat := DEN * DEN

/-- 25-term floored `2 atanh((a-b)/(a+b))` series for `b ≤ a ≤ 2*b`. -/
def reducedLogRec (u v : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | m + 1, j, p => 2 * (p / j) + reducedLogRec u v m (j + 2) (p * u * u / (v * v))

def reducedLogLo (a b : Nat) : Nat :=
  let u := a - b
  let v := a + b
  reducedLogRec u v 25 1 (UNIT * u / v)

def LOG2_LO : Nat := 693147180559945309402
def LOG2_HI : Nat := 693147180559945309552

/-- Parametric 4096-base log table builder; abstracting `m` prevents kernel WHNF expansion. -/
def makeLogTab (m : Nat) : Array Nat :=
  Array.ofFn (fun i : Fin m => reducedLogLo (4096 + i.val) 4096)

def arrayGetZero (a : Array Nat) (i : Nat) : Nat :=
  if h : i < a.size then a[i] else 0

/-- 4097-entry table `logTab4096[i] = reducedLogLo (4096 + i) 4096`, computed once at runtime. -/
def logTab4096 : Array Nat := makeLogTab 4097

def logTab4096Get (i : Nat) : Nat := arrayGetZero logTab4096 i

/-- Slow-path exact lower bound on `UNIT * log(a / b)` (no table needed, matches `log_lo`). -/
def logLo (a b : Nat) : Int :=
  let k0 : Int := (Nat.log2 a : Int) - (Nat.log2 b : Int)
  let a1 : Nat := if k0 < 0 then a * 2 ^ k0.natAbs else a
  let b1 : Nat := if k0 < 0 then b else b * 2 ^ k0.natAbs
  let a2 : Nat := if a1 < b1 then 2 * a1 else a1
  let k : Int := if a1 < b1 then k0 - 1 else k0
  let kterm : Int := if 0 ≤ k then k * (LOG2_LO : Int) else k * (LOG2_HI : Int)
  (reducedLogLo a2 b1 : Int) + kterm

def UNIT2 : Nat := 2 * UNIT
def UNIT4 : Nat := 4 * UNIT
def UNIT12_3 : Nat := 12 * UNIT * UNIT * UNIT

/-- Fast 4096-table lower bound on `UNIT * log(a / b)` parameterized by a precomputed table `tab`. -/
def quicklogLoWith (tab : Array Nat) (a b : Nat) : Int :=
  let la := Nat.log2 a
  let lb := Nat.log2 b
  let k0 : Int := (la : Int) - (lb : Int)
  let a1 : Nat := if la < lb then a <<< (lb - la) else a
  let b1 : Nat := if la < lb then b else b <<< (la - lb)
  let a2 : Nat := if a1 < b1 then a1 <<< 1 else a1
  let k : Int := if a1 < b1 then k0 - 1 else k0
  let a4096 := a2 <<< 12
  let idx : Nat := a4096 / b1
  let v : Nat := idx * b1
  let t : Nat := ((a4096 - v) * UNIT) / v
  let t2 : Nat := (t * t + UNIT2 - 1) / UNIT2
  let corr : Nat := (t * t * t * (UNIT4 - 3 * t)) / UNIT12_3
  let kterm : Int := if 0 ≤ k then k * (LOG2_LO : Int) else k * (LOG2_HI : Int)
  (arrayGetZero tab (idx - 4096) : Int) + kterm + (t : Int) - (t2 : Int) + (corr : Int)

/-- Default 4096-table lower bound using `logTab4096`. -/
def quicklogLo (a b : Nat) : Int := quicklogLoWith logTab4096 a b

/-- Directed binary entropy bounds in units of `1 / (n * UNIT)`. -/
def hbLo (x n : Nat) : Int :=
  if x = 0 ∨ x = n then 0
  else (x : Int) * logLo n x + ((n - x : Nat) : Int) * logLo n (n - x)

def hbHi (x n : Nat) : Int :=
  if x = 0 ∨ x = n then 0
  else -((x : Int) * logLo x n) - ((n - x : Nat) : Int) * logLo (n - x) n

/-- Slow-path binary divergence upper bounds (`logLo`). -/
def binaryPenalty (i d : Nat) : Int × Int :=
  let a := 2 * i + 1
  let b := 2 * d - a
  let p0 : Int :=
    (if i = 0 then 0 else -(i : Int) * logLo a (2 * i)) -
    (if i < d then ((d - i : Nat) : Int) * logLo b (2 * (d - i)) else 0)
  let p1 : Int :=
    -(((i + 1 : Nat) : Int) * logLo a (2 * (i + 1))) -
    (if i + 1 < d then ((d - (i + 1) : Nat) : Int) * logLo b (2 * (d - (i + 1))) else 0)
  (p0, p1)

/-- Fast 4096-table binary divergence upper bounds (`quicklogLoWith`). -/
def binaryPenaltyFast (tab : Array Nat) (i d : Nat) : Int × Int :=
  let a := 2 * i + 1
  let b := 2 * d - a
  let p0 : Int :=
    (if i = 0 then 0 else -(i : Int) * quicklogLoWith tab a (2 * i)) -
    (if i < d then ((d - i : Nat) : Int) * quicklogLoWith tab b (2 * (d - i)) else 0)
  let p1 : Int :=
    -(((i + 1 : Nat) : Int) * quicklogLoWith tab a (2 * (i + 1))) -
    (if i + 1 < d then ((d - (i + 1) : Nat) : Int) * quicklogLoWith tab b (2 * (d - (i + 1))) else 0)
  (p0, p1)

/-! ### 2. Six-Cell Reference Product & Dyadic Segment Checker -/

/-- Integer 6-cell reference product `N_cell R c` matching `products(R)`. -/
def N_cell (R : Fin 6 → Nat) (idx : Fin 6) : Nat :=
  let n := R 0 + R 1 + R 2 + R 3 + R 4 + R 5
  let a := R 0 + R 1
  let b := R 0 + R 2
  let c := R 0 + R 3
  let d := R 0 + R 4
  let e := n - a
  let f := n - b
  let g := n - c
  let h := n - d
  match idx.val with
  | 0 => a * b * c * d
  | 1 => a * f * g * h
  | 2 => e * b * g * h
  | 3 => e * f * c * h
  | 4 => e * f * g * d
  | _ => e * f * g * h

/-- Pure-integer dyadic segment check matching `segment()` in `verify.py`. -/
def segmentInt (tab : Array Nat) (i d w0 w1 w2 w3 w4 w5 a b c e f B T N : Nat) : Bool :=
  if d = 0 ∨ i ≥ d ∨ a = 0 ∨ b = 0 ∨ c = 0 ∨ e = 0 ∨ f = 0 ∨
     w0 = 0 ∨ w1 = 0 ∨ w2 = 0 ∨ w3 = 0 ∨ w4 = 0 ∨ w5 = 0 ∨ N = 0 then
    false
  else
    let r := 2 * i + 1
    let s := 2 * d - r
    let den := a + b + c + e + f
    let z := r * den
    let n := 2 * d * den
    let A := z + s * a
    let C := z + s * b
    let E := z + s * c
    let G := z + s * e
    let H := n - A
    let J := n - C
    let K := n - E
    let L := n - G
    let D := n * n * n * n
    let N4 : Int := (N / 4 : Nat)
    let y : Int := (B : Int) * quicklogLoWith tab (r * D2) (2 * d * w0) + N4 * quicklogLoWith tab D (A * C * E * G)
    let t0 : Int := (T : Int) * quicklogLoWith tab (a * D2) (den * w1) + N4 * quicklogLoWith tab D (A * J * K * L)
    let t1 : Int := (T : Int) * quicklogLoWith tab (b * D2) (den * w2) + N4 * quicklogLoWith tab D (H * C * K * L)
    let t2 : Int := (T : Int) * quicklogLoWith tab (c * D2) (den * w3) + N4 * quicklogLoWith tab D (H * J * E * L)
    let t3 : Int := (T : Int) * quicklogLoWith tab (e * D2) (den * w4) + N4 * quicklogLoWith tab D (H * J * K * G)
    let t4 : Int := (T : Int) * quicklogLoWith tab (f * D2) (den * w5) + N4 * quicklogLoWith tab D (H * J * K * L)
    let t : Int := (B : Int) * quicklogLoWith tab s (2 * d) + min t0 (min t1 (min t2 (min t3 t4)))
    let pq := binaryPenaltyFast tab i d
    let NB : Int := ((N - B : Nat) : Int)
    decide (NB * pq.1 ≤ (i : Int) * y + ((d - i : Nat) : Int) * t ∧
            NB * pq.2 ≤ ((i + 1 : Nat) : Int) * y + ((d - i - 1 : Nat) : Int) * t)

/-- Lazy multi-checkpoint leaf verifier: stops on the first accepted `segmentInt`
or on `none` (oracle abort), avoiding redundant `segmentInt` calls. -/
def check6Try {σ : Type} (tab : Array Nat) (i d w0 w1 w2 w3 w4 w5 B T N : Nat)
    (step : σ → Option ((Nat × Nat × Nat × Nat × Nat) × σ)) : Nat → σ → Bool
  | 0, _ => false
  | rem + 1, st =>
    match step st with
    | none => false
    | some ((a, b, c, e, f), st') =>
      if segmentInt tab i d w0 w1 w2 w3 w4 w5 a b c e f B T N then true
      else check6Try tab i d w0 w1 w2 w3 w4 w5 B T N step rem st'

/-- Recursive dyadic cover checker parameterized by an untrusted lazy proposal oracle. -/
def check6Tree {σ : Type} (tab : Array Nat) (w0 w1 w2 w3 w4 w5 B T N : Nat)
    (init : Nat → Nat → σ)
    (step : Nat → Nat → σ → Option ((Nat × Nat × Nat × Nat × Nat) × σ)) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, i, d =>
    if check6Try tab i d w0 w1 w2 w3 w4 w5 B T N (step i d) 5 (init i d) then true
    else check6Tree tab w0 w1 w2 w3 w4 w5 B T N init step fuel (2 * i) (2 * d) &&
         check6Tree tab w0 w1 w2 w3 w4 w5 B T N init step fuel (2 * i + 1) (2 * d)

/-! ### 3. Band Certificate Scales, Parsing, and Loop Combinators -/

def G_V4 : Nat := 10000000000000
def M_V4 : Nat := 10000000000000000
def M2_V4 : Nat := M_V4 * M_V4
def TICKS_V4 : Nat := 1000000000000
def RHO_DEN : Nat := 10000000000
def KAP_DEN : Nat := 1000000
def KAP_UNIT : Nat := 1000000000000000
def S_GRID_V4 : Nat := 5999890000000
def QDEN_PROP : Nat := DEN

def ceildivNat (a b : Nat) : Nat := (a + b - 1) / b
def ceildivInt (a : Int) (b : Nat) : Int := (a + (b : Int) - 1) / (b : Int)

def allNatAux (P : Nat → Bool) (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    if i < n then
      if P i then allNatAux P n fuel (i + 1) else false
    else true

def allNat (n : Nat) (P : Nat → Bool) : Bool := allNatAux P n n 0

def allRange (lo hi : Nat) (P : Nat → Bool) : Bool :=
  allNatAux P hi (hi - lo) lo

def triIdx (K i j : Nat) : Nat :=
  i * K - i * (i - 1) / 2 + (j - i)

structure BandV4 where
  lo : Nat
  hi : Nat
  isH : Bool
  kap : Nat
  r0 : Nat
  A0 : Nat
  A1 : Nat
  C0 : Nat
  C1 : Nat
  secRhoMix : Array Nat
  secRhoSpec : Array Nat
  nodes : Array Nat
  tangents : Array Nat
  err : Array Nat
  priceA : Array Nat
  priceF : Array Nat
  priceG : Array Nat
  v0 : Array Nat
  v1 : Array Nat
  v2 : Array Nat
  v3 : Array Nat
  mask : Array Bool
  uniqTags : Array Int
  tagIdx : Array Nat
  mixStart : Array Nat
  mixK : Array Nat
  mixW : Array Nat

def parseNatStrAux (bs : ByteArray) : Nat → Nat → Nat → Bool → Array Nat → Array Nat
  | 0, _, acc, inNum, out => if inNum then out.push acc else out
  | fuel + 1, i, acc, inNum, out =>
    if h : i < bs.size then
      let b := bs[i]
      if 48 ≤ b && b ≤ 57 then
        parseNatStrAux bs fuel (i + 1) (acc * 10 + (b.toNat - 48)) true out
      else if inNum then
        parseNatStrAux bs fuel (i + 1) 0 false (out.push acc)
      else
        parseNatStrAux bs fuel (i + 1) 0 false out
    else if inNum then out.push acc else out

def parseNatStr (s : String) : Array Nat :=
  let bs := s.toUTF8
  parseNatStrAux bs bs.size 0 0 false #[]

def parseIntStrAux (bs : ByteArray) : Nat → Nat → Nat → Bool → Bool → Array Int → Array Int
  | 0, _, acc, neg, inNum, out =>
    if inNum then out.push (if neg then -(acc : Int) else (acc : Int)) else out
  | fuel + 1, i, acc, neg, inNum, out =>
    if h : i < bs.size then
      let b := bs[i]
      if b == 45 then
        parseIntStrAux bs fuel (i + 1) 0 true false out
      else if 48 ≤ b && b ≤ 57 then
        parseIntStrAux bs fuel (i + 1) (acc * 10 + (b.toNat - 48)) neg true out
      else if inNum then
        parseIntStrAux bs fuel (i + 1) 0 false false
          (out.push (if neg then -(acc : Int) else (acc : Int)))
      else
        parseIntStrAux bs fuel (i + 1) 0 false false out
    else if inNum then out.push (if neg then -(acc : Int) else (acc : Int)) else out

def parseIntStr (s : String) : Array Int :=
  let bs := s.toUTF8
  parseIntStrAux bs bs.size 0 0 false false #[]

def parseBoolStrAux (bs : ByteArray) : Nat → Nat → Array Bool → Array Bool
  | 0, _, out => out
  | fuel + 1, i, out =>
    if h : i < bs.size then
      let b := bs[i]
      if b == 49 then parseBoolStrAux bs fuel (i + 1) (out.push true)
      else if b == 48 then parseBoolStrAux bs fuel (i + 1) (out.push false)
      else parseBoolStrAux bs fuel (i + 1) out
    else out

def parseBoolStr (s : String) : Array Bool :=
  let bs := s.toUTF8
  parseBoolStrAux bs bs.size 0 #[]

def mkBandV4 (lo hi : Nat) (isH : Bool) (kap r0 A0 A1 C0 C1 : Nat)
    (secRhoMix secRhoSpec nodes tangents err priceA priceF priceG
     v0 v1 v2 v3 mask uniqTags tagIdx mixStart mixK mixW : String) : BandV4 where
  lo := lo; hi := hi; isH := isH; kap := kap; r0 := r0
  A0 := A0; A1 := A1; C0 := C0; C1 := C1
  secRhoMix := parseNatStr secRhoMix
  secRhoSpec := parseNatStr secRhoSpec
  nodes := parseNatStr nodes
  tangents := parseNatStr tangents
  err := parseNatStr err
  priceA := parseNatStr priceA
  priceF := parseNatStr priceF
  priceG := parseNatStr priceG
  v0 := parseNatStr v0
  v1 := parseNatStr v1
  v2 := parseNatStr v2
  v3 := parseNatStr v3
  mask := parseBoolStr mask
  uniqTags := parseIntStr uniqTags
  tagIdx := parseNatStr tagIdx
  mixStart := parseNatStr mixStart
  mixK := parseNatStr mixK
  mixW := parseNatStr mixW

/-! ### 4. Fast Unboxed-Integer (`UInt64`/`Int64`) Untrusted Proposal Oracles -/

def taylorExpNat (scale r : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, k, term, acc =>
    let nextTerm := (term * r) / (scale * k)
    taylorExpNat scale r fuel (k + 1) nextTerm (acc + nextTerm)

def LN2_U : Int := 693147180559945309417

def upperExpPolish (tab : Array Nat) (y : Int) : Nat → Nat → Nat
  | 0, p => p
  | fuel + 1, p =>
    let ql := quicklogLoWith tab p DEN
    if y ≤ ql then p
    else
      let diff := (y - ql).toNat
      let step := (p * diff) / UNIT + 2
      upperExpPolish tab y fuel (p + step)

def upperExpInt (tab : Array Nat) (y : Int) : Nat :=
  if y == 0 then DEN
  else
    let k : Int := y / LN2_U
    let r : Nat := ((y - k * LN2_U) / 100).toNat
    let acc : Nat := taylorExpNat DEN r 18 1 DEN DEN
    let p0 : Nat :=
      if 0 ≤ k then
        if k.toNat ≤ 60 then acc <<< k.toNat else acc <<< 60
      else
        max 1 (acc >>> (-k).toNat)
    let pStart : Nat := if p0 > 12 then p0 - 12 else 1
    upperExpPolish tab y 12 pStart

/-- Pure-integer nonnegative mantissa-exponent number `m * 2^e` with `2^30 ≤ m < 2^31` (or `m = 0`).
Strictly integer arithmetic with zero GMP heap allocations inside the fixed-point oracle! -/
structure Fx64 where
  m : UInt64
  e : Int64

def FX_ONE_M : UInt64 := 1073741824  -- 2^30
def FX_TWO_M : UInt64 := 2147483648  -- 2^31
def LN2_32 : Int64 := 2977044472     -- round(ln 2 * 2^32)
def LN2_32_U : UInt64 := 2977044472
def EXP_STEP_32 : UInt64 := 11629080 -- floor(LN2_32 / 256)

def fxOfNat (n : Nat) : Fx64 :=
  if n == 0 then ⟨0, 0⟩
  else
    let l := Nat.log2 n
    if l ≥ 30 then
      let sh := l - 30
      ⟨(n >>> sh).toUInt64, Int64.ofInt (sh : Int)⟩
    else
      let sh := 30 - l
      ⟨(n <<< sh).toUInt64, Int64.ofInt (-(sh : Int))⟩

def fxOfFrac (a b : Nat) : Fx64 :=
  if a == 0 || b == 0 then ⟨0, 0⟩
  else
    let la := Nat.log2 a
    let lb := Nat.log2 b
    let a1 := if la < lb then a <<< (lb - la) else a
    let b1 := if la < lb then b else b <<< (la - lb)
    let e0 : Int := (la : Int) - (lb : Int)
    let a2 := if a1 < b1 then a1 <<< 1 else a1
    let e1 : Int := if a1 < b1 then e0 - 1 else e0
    let q : Nat := (a2 <<< 30) / b1
    if q ≥ 2147483648 then
      ⟨(q >>> 1).toUInt64, Int64.ofInt (e1 - 29)⟩
    else
      ⟨q.toUInt64, Int64.ofInt (e1 - 30)⟩

def fxAdd (x y : Fx64) : Fx64 :=
  if x.m == 0 then y
  else if y.m == 0 then x
  else if x.e ≥ y.e then
    let diff := (x.e - y.e).toUInt64
    if diff ≥ 33 then x
    else
      let s := x.m + (y.m >>> diff)
      if s ≥ FX_TWO_M then ⟨s >>> 1, x.e + 1⟩ else ⟨s, x.e⟩
  else
    let diff := (y.e - x.e).toUInt64
    if diff ≥ 33 then y
    else
      let s := y.m + (x.m >>> diff)
      if s ≥ FX_TWO_M then ⟨s >>> 1, y.e + 1⟩ else ⟨s, y.e⟩

def fxMul (x y : Fx64) : Fx64 :=
  if x.m == 0 || y.m == 0 then ⟨0, 0⟩
  else
    let p := (x.m * y.m) >>> 30
    if p ≥ FX_TWO_M then ⟨p >>> 1, x.e + y.e + 31⟩ else ⟨p, x.e + y.e + 30⟩

def fxDiv (x y : Fx64) : Fx64 :=
  if x.m == 0 || y.m == 0 then ⟨0, 0⟩
  else
    let q := (x.m <<< 30) / y.m
    if q < FX_ONE_M then ⟨q <<< 1, x.e - y.e - 31⟩ else ⟨q, x.e - y.e - 30⟩

def fxToQden (x : Fx64) : Nat :=
  if x.m == 0 then 1
  else
    let v : Int := x.e.toInt
    let num := x.m.toNat * QDEN_PROP
    if v ≥ 0 then
      max 1 ((num <<< v.toNat) + 1)
    else
      let sh := (-v).toNat
      if sh ≥ 128 then 1
      else max 1 ((num >>> sh) + 1)

/-- 257-entry `Int64` log table `round(log(1 + j/256) * 2^32)`. -/
def logTab256_32 : Array Int64 :=
  Array.ofFn (n := 257) fun j =>
    let v : Nat := (reducedLogLo (256 + j.val) 256 * 4294967296) / UNIT
    Int64.ofInt (v : Int)

/-- 257-entry `UInt64` exp table `floor(exp(j * EXP_STEP_32 / 2^32) * 2^30)`. -/
def expTab256_32 : Array UInt64 :=
  Array.ofFn (n := 257) fun j =>
    let r : Nat := (j.val * EXP_STEP_32.toNat * UNIT) / 4294967296
    let v : Nat := (taylorExpNat UNIT r 16 1 UNIT UNIT * 1073741824) / UNIT
    v.toUInt64

/-- Unboxed `Int64` logarithm `log(x) * 2^32` (9-digit accuracy, ~5ns, zero GMP!). -/
def fxLog32 (lTab : Array Int64) (x : Fx64) : Int64 :=
  if x.m == 0 then -100000000000000
  else
    let idx : Nat := ((x.m - FX_ONE_M) >>> 22).toNat
    let baseM : UInt64 := FX_ONE_M + (idx.toUInt64 <<< 22)
    let remM : UInt64 := x.m - baseM
    let t : UInt64 := (remM <<< 32) / baseM
    let t2 : UInt64 := (t * t) >>> 33
    lTab[idx]! + (x.e + 30) * LN2_32 + t.toInt64 - t2.toInt64

/-- Unboxed `Fx64` exponential `exp(y / 2^32)` (9-digit accuracy, ~6ns, zero GMP!). -/
def fxExp32 (eTab : Array UInt64) (y : Int64) : Fx64 :=
  if y < -600000000000 then ⟨0, 0⟩
  else if y > 600000000000 then ⟨FX_ONE_M, 200⟩
  else
    let k0 : Int64 := y / LN2_32
    let r0 : Int64 := y - k0 * LN2_32
    let k : Int64 := if r0 < 0 then k0 - 1 else k0
    let r : UInt64 := (if r0 < 0 then r0 + LN2_32 else r0).toUInt64
    let idx : Nat := min 256 (r / EXP_STEP_32).toNat
    let dr : UInt64 := r - idx.toUInt64 * EXP_STEP_32
    let base : UInt64 := eTab[idx]!
    let d1 : UInt64 := (base * dr) >>> 32
    let d2 : UInt64 := (d1 * dr) >>> 33
    let m : UInt64 := base + d1 + d2
    if m ≥ FX_TWO_M then ⟨m >>> 1, k - 29⟩ else ⟨m, k - 30⟩

/-- Precomputed 512-entry `Int64` binary penalty table (in `2^32` units) for fast screening. -/
def mkPenTab32 (tab : Array Nat) : Array (Int64 × Int64) :=
  Array.ofFn (n := 512) fun idx =>
    let v := idx.val
    if v == 0 then (0, 0)
    else
      let d := 1 <<< (Nat.log2 v)
      let i := v - d
      let pq := binaryPenaltyFast tab i d
      (Int64.ofInt ((pq.1 * 4294967296) / (UNIT : Int)),
       Int64.ofInt ((pq.2 * 4294967296) / (UNIT : Int)))

/-- Fixed-point proposal state using unboxed `Fx64`. -/
structure PropState where
  stage : Nat
  a : Fx64
  b : Fx64
  c : Fx64
  e : Fx64
  f : Fx64

/-- Unboxed `Fx64` fixed-point iterator (ZERO GMP allocations!). -/
def runFPSteps64 (lTab : Array Int64) (eTab : Array UInt64)
    (T64 N4_64 : Int64) (rFx sFx wt0 wt1 wt2 wt3 wt4 : Fx64) :
    Nat → Fx64 → Fx64 → Fx64 → Fx64 → Fx64 →
    (Fx64 × Fx64 × Fx64 × Fx64 × Fx64 × Fx64 × Fx64 × Fx64 × Fx64 × Fx64 × Fx64 × Fx64 × Fx64 × Fx64 × Fx64 × Fx64 × Fx64 × Fx64 × Fx64)
  | 0, a, b, c, e, f => (a, b, c, e, f, a, b, c, e, f, ⟨0, 0⟩, a, b, c, e, a, b, c, e)
  | rem + 1, a, b, c, e, f =>
    let A := fxAdd rFx (fxMul sFx a)
    let C := fxAdd rFx (fxMul sFx b)
    let E := fxAdd rFx (fxMul sFx c)
    let G := fxAdd rFx (fxMul sFx e)
    let H := fxMul sFx (fxAdd (fxAdd b c) (fxAdd e f))
    let J := fxMul sFx (fxAdd (fxAdd a c) (fxAdd e f))
    let K := fxMul sFx (fxAdd (fxAdd a b) (fxAdd e f))
    let L := fxMul sFx (fxAdd (fxAdd a b) (fxAdd c f))
    let xA : Int64 := ((fxLog32 lTab A - fxLog32 lTab H) * N4_64) / T64
    let xC : Int64 := ((fxLog32 lTab C - fxLog32 lTab J) * N4_64) / T64
    let xE : Int64 := ((fxLog32 lTab E - fxLog32 lTab K) * N4_64) / T64
    let xG : Int64 := ((fxLog32 lTab G - fxLog32 lTab L) * N4_64) / T64
    let aa := fxMul wt0 (fxExp32 eTab xA)
    let bb := fxMul wt1 (fxExp32 eTab xC)
    let cc := fxMul wt2 (fxExp32 eTab xE)
    let ee := fxMul wt3 (fxExp32 eTab xG)
    let ff := wt4
    let Z := fxAdd (fxAdd (fxAdd aa bb) (fxAdd cc ee)) ff
    if Z.m == 0 then (a, b, c, e, f, aa, bb, cc, ee, ff, Z, A, C, E, G, H, J, K, L)
    else
      let na := fxDiv aa Z
      let nb := fxDiv bb Z
      let nc := fxDiv cc Z
      let ne := fxDiv ee Z
      let nf := fxDiv ff Z
      if rem == 0 then
        (na, nb, nc, ne, nf, aa, bb, cc, ee, ff, Z, A, C, E, G, H, J, K, L)
      else
        runFPSteps64 lTab eTab T64 N4_64 rFx sFx wt0 wt1 wt2 wt3 wt4 rem na nb nc ne nf

def S50 : Nat := 100000000000000000000000000000000000000000000000000
def S50_TO_QDEN : Nat := 10000000000000000000000000000000

/-- Fast 16-digit pure-integer exponential (`DEN * exp(y / UNIT)`) for the untrusted Stage-4 polisher. -/
def expApprox18 (y : Int) : Nat :=
  if y == 0 then DEN
  else
    let k : Int := y / LN2_U
    let r : Nat := ((y - k * LN2_U) / 100).toNat
    let acc : Nat := taylorExpNat DEN r 18 1 DEN DEN
    if 0 ≤ k then
      if k.toNat ≤ 60 then acc <<< k.toNat else acc <<< 60
    else
      max 1 (acc >>> (-k).toNat)

/-- 16-digit exact-`Nat` fixed-point polisher (invoked ONLY on Stage-4 razor-thin leaves). -/
def runFPStepsHP (tab : Array Nat) (rNum sNum d2 T N4 : Nat)
    (wt0 wt1 wt2 wt3 wt4 : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → (Nat × Nat × Nat × Nat × Nat)
  | 0, a, b, c, e, f => (a, b, c, e, f)
  | rem + 1, a, b, c, e, f =>
    let den := a + b + c + e + f
    let z := rNum * den
    let n := d2 * den
    let A := z + sNum * a
    let C := z + sNum * b
    let E := z + sNum * c
    let G := z + sNum * e
    let H := n - A
    let J := n - C
    let K := n - E
    let L := n - G
    let xA : Int := (quicklogLoWith tab A H * (N4 : Int)) / (T : Int)
    let xC : Int := (quicklogLoWith tab C J * (N4 : Int)) / (T : Int)
    let xE : Int := (quicklogLoWith tab E K * (N4 : Int)) / (T : Int)
    let xG : Int := (quicklogLoWith tab G L * (N4 : Int)) / (T : Int)
    let aa := (wt0 * expApprox18 xA) / DEN
    let bb := (wt1 * expApprox18 xC) / DEN
    let cc := (wt2 * expApprox18 xE) / DEN
    let ee := (wt3 * expApprox18 xG) / DEN
    let ff := wt4
    let Z := aa + bb + cc + ee + ff
    if Z == 0 then (a, b, c, e, f)
    else
      let na := max 1 ((aa * S50) / Z)
      let nb := max 1 ((bb * S50) / Z)
      let nc := max 1 ((cc * S50) / Z)
      let ne := max 1 ((ee * S50) / Z)
      let nf := max 1 ((ff * S50) / Z)
      runFPStepsHP tab rNum sNum d2 T N4 wt0 wt1 wt2 wt3 wt4 rem na nb nc ne nf

/-- Ultra-fast unboxed `Fx64` lazy stepper with Stage-4 19-digit `Nat` fallback for `check6Tree`. -/
def proposeStep (tab : Array Nat) (lTab : Array Int64) (eTab : Array UInt64) (penTab32 : Array (Int64 × Int64))
    (w0 w1 w2 w3 w4 w5 B T N : Nat) :
    (Nat → Nat → PropState) × (Nat → Nat → PropState → Option ((Nat × Nat × Nat × Nat × Nat) × PropState)) :=
  let tt := w1 + w2 + w3 + w4 + w5
  let lw0 := fxLog32 lTab (fxOfFrac w0 D2)
  let ltt := fxLog32 lTab (fxOfFrac tt D2)
  let wt0 := fxOfFrac w1 tt
  let wt1 := fxOfFrac w2 tt
  let wt2 := fxOfFrac w3 tt
  let wt3 := fxOfFrac w4 tt
  let wt4 := fxOfFrac w5 tt
  let B64 : Int64 := Int64.ofInt (B : Int)
  let T64 : Int64 := Int64.ofInt (T : Int)
  let N4 : Nat := N / 4
  let N4_64 : Int64 := Int64.ofInt (N4 : Int)
  let nbZ : Int := ((N - B : Nat) : Int)
  let init : Nat → Nat → PropState := fun _ _ => ⟨0, wt0, wt1, wt2, wt3, wt4⟩
  let step : Nat → Nat → PropState → Option ((Nat × Nat × Nat × Nat × Nat) × PropState) := fun i d st =>
    if st.stage ≥ 5 then none
    else if st.stage == 4 then
      let rNum := 2 * i + 1
      let d2 := 2 * d
      let sNum := d2 - rNum
      let hp0 := max 1 ((w1 * S50) / tt)
      let hp1 := max 1 ((w2 * S50) / tt)
      let hp2 := max 1 ((w3 * S50) / tt)
      let hp3 := max 1 ((w4 * S50) / tt)
      let hp4 := max 1 ((w5 * S50) / tt)
      let a0 := fxToQden st.a * S50_TO_QDEN
      let b0 := fxToQden st.b * S50_TO_QDEN
      let c0 := fxToQden st.c * S50_TO_QDEN
      let e0 := fxToQden st.e * S50_TO_QDEN
      let f0 := fxToQden st.f * S50_TO_QDEN
      let hp := runFPStepsHP tab rNum sNum d2 T N4 hp0 hp1 hp2 hp3 hp4 14 a0 b0 c0 e0 f0
      let qa := max 1 (hp.1 / S50_TO_QDEN + 1)
      let qb := max 1 (hp.2.1 / S50_TO_QDEN + 1)
      let qc := max 1 (hp.2.2.1 / S50_TO_QDEN + 1)
      let qe := max 1 (hp.2.2.2.1 / S50_TO_QDEN + 1)
      let qf := max 1 (hp.2.2.2.2 / S50_TO_QDEN + 1)
      some ((qa, qb, qc, qe, qf), ⟨5, st.a, st.b, st.c, st.e, st.f⟩)
    else
      let nSteps : Nat :=
        match st.stage with
        | 0 => 2
        | 1 => 3
        | 2 => 5
        | _ => 8
      let rNum := 2 * i + 1
      let d2 := 2 * d
      let sNum := d2 - rNum
      let rFx := fxOfFrac rNum d2
      let sFx := fxOfFrac sNum d2
      let r := runFPSteps64 lTab eTab T64 N4_64 rFx sFx wt0 wt1 wt2 wt3 wt4 nSteps st.a st.b st.c st.e st.f
      let na := r.1; let nb := r.2.1; let nc := r.2.2.1; let ne := r.2.2.2.1; let nf := r.2.2.2.2.1
      let Z := r.2.2.2.2.2.2.2.2.2.2.1
      if Z.m == 0 then none
      else
        let A := r.2.2.2.2.2.2.2.2.2.2.2.1; let C := r.2.2.2.2.2.2.2.2.2.2.2.2.1
        let E := r.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let G := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        let H := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let J := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        let K := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let L := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        let lr := fxLog32 lTab rFx
        let ls := fxLog32 lTab sFx
        let u : Int64 := B64 * (lr - lw0) -
          N4_64 * (fxLog32 lTab A + fxLog32 lTab C + fxLog32 lTab E + fxLog32 lTab G)
        let t : Int64 := B64 * ls - T64 * (fxLog32 lTab Z + ltt) -
          N4_64 * (fxLog32 lTab H + fxLog32 lTab J + fxLog32 lTab K + fxLog32 lTab L)
        let pen12 : Int × Int :=
          if d ≤ 256 then
            let p := penTab32[d + i]!
            (p.1.toInt, p.2.toInt)
          else
            let pq := binaryPenaltyFast tab i d
            ((pq.1 * 4294967296) / (UNIT : Int), (pq.2 * 4294967296) / (UNIT : Int))
        let iZ : Int := (i : Int)
        let dZ : Int := (d : Int)
        let uZ : Int := u.toInt
        let tZ : Int := t.toInt
        let s1 : Int := iZ * uZ + (dZ - iZ) * tZ - nbZ * pen12.1
        let s2 : Int := (iZ + 1) * uZ + (dZ - iZ - 1) * tZ - nbZ * pen12.2
        let mn : Int := if s1 < s2 then s1 else s2
        let negThresh : Int := -(dZ * (N : Int) * (if st.stage == 3 then 400 else 4000))
        if mn < negThresh then none
        else
          let qa := fxToQden na
          let qb := fxToQden nb
          let qc := fxToQden nc
          let qe := fxToQden ne
          let qf := fxToQden nf
          let nextStage : Nat := if st.stage == 3 && d < 65536 && mn < -(dZ * (N : Int) * 100) then 5 else st.stage + 1
          some ((qa, qb, qc, qe, qf), ⟨nextStage, na, nb, nc, ne, nf⟩)
  (init, step)

/-! ### 5. Executable Band Checkers (`checkSecondary`, `checkGrid`, `checkRowPrices`, `checkTableV4`, `checkBandV4`) -/

def checkSixCellWit (w0 w1 w2 w3 w4 w5 D : Nat) (R : Array Nat) : Bool :=
  if R.size == 6 then
    let r0 := R[0]!; let r1 := R[1]!; let r2 := R[2]!
    let r3 := R[3]!; let r4 := R[4]!; let r5 := R[5]!
    let Rf : Fin 6 → Nat := fun idx =>
      match idx.val with
      | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | 4 => r4 | _ => r5
    decide (0 < r0 ∧ 0 < r1 ∧ 0 < r2 ∧ 0 < r3 ∧ 0 < r4 ∧ 0 < r5 ∧
      w0 ^ 4 * N_cell Rf 0 ≤ (r0 * D) ^ 4 ∧
      w1 ^ 4 * N_cell Rf 1 ≤ (r1 * D) ^ 4 ∧
      w2 ^ 4 * N_cell Rf 2 ≤ (r2 * D) ^ 4 ∧
      w3 ^ 4 * N_cell Rf 3 ≤ (r3 * D) ^ 4 ∧
      w4 ^ 4 * N_cell Rf 4 ≤ (r4 * D) ^ 4 ∧
      w5 ^ 4 * N_cell Rf 5 ≤ (r5 * D) ^ 4)
  else false

def checkSecondary (B : BandV4) : Bool :=
  let a0 := B.A0; let a1 := B.A1; let c0 := B.C0; let c1 := B.C1; let r0 := B.r0
  let basic := decide (
    0 < a0 ∧ 0 < a1 ∧ 0 < c0 ∧ 0 < c1 ∧
    0 < r0 ∧ 2 * r0 < RHO_DEN ∧
    a0 ^ 8 + c0 ^ 8 ≤ TICKS_V4 ^ 8 ∧
    c0 * c1 ≤ TICKS_V4 ^ 2)
  if !basic then false
  else
    let Dsec := RHO_DEN + r0
    let Dm := TICKS_V4 * TICKS_V4 * Dsec
    let Ds := Dm * Dsec
    checkSixCellWit
      (a0 * a1 * Dsec) (c0 * c1 * r0) (c0 * c1 * r0) 1 1 (c0 * c1 * (RHO_DEN - r0))
      Dm B.secRhoMix &&
    checkSixCellWit
      (a1 * a1 * Dsec * Dsec) (c1 * c1 * r0 * r0) (c1 * c1 * r0 * r0)
      (c1 * c1 * r0 * r0) (c1 * c1 * r0 * r0)
      (c1 * c1 * (RHO_DEN - r0) * (RHO_DEN + 3 * r0))
      Ds B.secRhoSpec

def checkGrid (B : BandV4) (eLo : Array Int) : Bool :=
  let K := B.nodes.size
  if decide (2 ≤ K ∧ B.tangents.size = K - 1 ∧ B.err.size = K ∧ eLo.size = K ∧
      B.nodes[0]! = 0 ∧ B.nodes[K - 1]! = G_V4) then
    allNat (K - 1) fun j =>
      let x := B.nodes[j]!
      let y := B.nodes[j + 1]!
      let t := B.tangents[j]!
      if decide (x < y ∧ y ≤ G_V4 ∧ 0 < t ∧ t < M_V4) then
        let lt := logLo t M_V4
        let lmt := logLo (M_V4 - t) M_V4
        let g1 : Int := -(x : Int) * lt - ((G_V4 - x : Nat) : Int) * lmt - eLo[j]!
        let g2 : Int := -(y : Int) * lt - ((G_V4 - y : Nat) : Int) * lmt - eLo[j + 1]!
        decide (g1 ≤ (B.err[j]! : Int) ∧ g2 ≤ (B.err[j + 1]! : Int))
      else false
  else false

def orientedVert (B : BandV4) (k : Nat) (s : Fin 4) : Nat :=
  let idx := k / 2
  match s.val with
  | 0 => B.v0[idx]!
  | 1 => if k % 2 == 0 then B.v1[idx]! else B.v2[idx]!
  | 2 => if k % 2 == 0 then B.v2[idx]! else B.v1[idx]!
  | _ => B.v3[idx]!

def mixAccumAux (B : BandV4) (V : Nat) (flg : Bool) (en : Nat) :
    Nat → Nat → Bool → Nat → Nat → Nat → Nat → Nat → Bool × Nat × Nat × Nat × Nat × Nat
  | 0, _, ok, sw, t0, t1, t2, t3 => (ok, sw, t0, t1, t2, t3)
  | fuel + 1, pos, ok, sw, t0, t1, t2, t3 =>
    if pos < en then
      let k := B.mixK[pos]!
      let w := B.mixW[pos]!
      let idx := k / 2
      let ok' := ok && decide (k < 2 * V ∧ B.mask[idx]! = flg)
      let c0 := B.v0[idx]!
      let c1 := if k % 2 == 0 then B.v1[idx]! else B.v2[idx]!
      let c2 := if k % 2 == 0 then B.v2[idx]! else B.v1[idx]!
      let c3 := B.v3[idx]!
      mixAccumAux B V flg en fuel (pos + 1) ok' (sw + w)
        (t0 + c0 * w) (t1 + c1 * w) (t2 + c2 * w) (t3 + c3 * w)
    else (ok, sw, t0, t1, t2, t3)

def checkRowPrices (B : BandV4) (eLo eHi : Array Int) : Bool :=
  let K := B.nodes.size
  let V := B.v0.size
  let U := B.uniqTags.size
  let nPairs := K * (K + 1) / 2
  let headerOk := decide (
    B.lo < B.hi ∧
    B.priceA.size = K ∧ B.priceF.size = K ∧ B.priceG.size = K ∧
    eLo.size = K ∧ eHi.size = K ∧
    0 < V ∧ B.v1.size = V ∧ B.v2.size = V ∧ B.v3.size = V ∧
    B.mask.size = V ∧ B.tagIdx.size = V ∧
    0 < U ∧
    B.mixStart.size = nPairs + 1 ∧ B.mixK.size = B.mixW.size ∧
    (B.isH = false → B.kap = 0))
  if !headerOk then false
  else
    let vertsOk := allNat V fun v =>
      decide (0 < B.v0[v]! ∧ 0 < B.v1[v]! ∧ 0 < B.v2[v]! ∧ 0 < B.v3[v]! ∧
        B.tagIdx[v]! < U ∧ (B.isH = false → B.mask[v]! = false))
    if !vertsOk then false
    else
      let scaleDen : Int := if B.isH then 1000 else 991
      let loTerm : Int := (B.lo : Int) * 10 * (UNIT : Int)
      let hiTerm : Int := (B.hi : Int) * 10 * (UNIT : Int)
      let costInt : Nat → Nat → Int := fun x y =>
        (B.priceA[x]! : Int) * ((B.nodes[y]! : Int) - (S_GRID_V4 : Int)) * (UNIT : Int) +
        (B.priceF[x]! : Int) * (eHi[y]! + (B.err[y]! : Int) - loTerm) +
        (B.priceG[x]! : Int) * (hiTerm - eLo[y]!)
      let hiBase : Int := 4 * (B.hi : Int) * (G_V4 : Int) * (G_V4 : Int) * (UNIT : Int)
      allNat K fun i =>
        let x := B.nodes[i]!
        allRange i K fun j =>
          let y := B.nodes[j]!
          let idx := triIdx K i j
          let st := B.mixStart[idx]!
          let en := B.mixStart[idx + 1]!
          if decide (st < en ∧ en ≤ B.mixK.size) then
            let flg := B.mask[B.mixK[st]! / 2]!
            let res := mixAccumAux B V flg en (en - st) st true 0 0 0 0 0
            let ok := res.1; let sw := res.2.1
            let t0 := res.2.2.1; let t1 := res.2.2.2.1
            let t2 := res.2.2.2.2.1; let t3 := res.2.2.2.2.2
            if ok && decide (sw = M_V4 ∧ 0 < t0 ∧ 0 < t1 ∧ 0 < t2 ∧ 0 < t3) then
              let c0 := x * y
              let c1 := x * (G_V4 - y)
              let c2 := (G_V4 - x) * y
              let c3 := (G_V4 - x) * (G_V4 - y)
              let logsInt : Int :=
                (if c0 == 0 then 0 else (c0 : Int) * logLo t0 M2_V4) +
                (if c1 == 0 then 0 else (c1 : Int) * logLo t1 M2_V4) +
                (if c2 == 0 then 0 else (c2 : Int) * logLo t2 M2_V4) +
                (if c3 == 0 then 0 else (c3 : Int) * logLo t3 M2_V4)
              let lhs : Int := hiBase + 2 * scaleDen * (G_V4 : Int) * (costInt i j + costInt j i)
              let rhs : Int := 4 * 778 * (M_V4 : Int) * logsInt +
                1334 * (G_V4 : Int) * (M_V4 : Int) * (eLo[i]! + eLo[j]!) -
                1778 * (G_V4 : Int) * (M_V4 : Int) * ((B.err[i]! : Int) + (B.err[j]! : Int))
              decide (lhs ≤ rhs)
            else false
          else false

/-- Parametric pass verifier accepting arbitrary untrusted precomputed arrays `(tagMat, F0..F2, f0..f3)`
and an arbitrary untrusted proposal oracle `proposeFn`.
Factoring these out keeps `upperExpInt`, `Array.ofFn`, and `proposeStep`/`Fx64` completely absent from all soundness proofs! -/
def checkPassWith {σ : Type} (tab : Array Nat)
    (proposeFn : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
      (Nat → Nat → σ) × (Nat → Nat → σ → Option ((Nat × Nat × Nat × Nat × Nat) × σ)))
    (B : BandV4) (good : Bool)
    (tagMat : Array Nat) (F0 F1 F2 : Nat) (f0 f1 f2 f3 : Array Nat) : Bool :=
  let V := B.v0.size
  let U := B.uniqTags.size
  let B_n : Nat := if B.isH then 778 else 3112
  let T_n : Nat := if B.isH then (if good then 706 else 778) else 3112
  let N_n : Nat := if B.isH then 1000 else 3964
  let a_s : Nat := B_n / (B_n - 3 * (N_n / 4))
  let b_s : Nat := T_n / (B_n - 3 * (N_n / 4))
  let D2a : Nat := D2 ^ a_s
  let D2ab : Nat := D2 ^ (a_s - b_s)
  let tagMatOk : Bool := allNat (U * U) fun idx =>
    let a := idx / U
    let b := idx % U
    let p := tagMat[idx]!
    let y : Int := ceildivInt ((B_n : Int) * (B.uniqTags[a]! * B.uniqTags[b]!) * (UNIT : Int)) (T_n * M2_V4)
    decide (0 < p ∧ y ≤ quicklogLoWith tab p DEN)
  if !tagMatOk then false
  else
    let xA : Nat := if good then B.A1 else B.A0
    let yC : Nat := if good then B.C1 else B.C0
    let la : Int := if B.isH then quicklogLoWith tab xA TICKS_V4 else 0
    let lc : Int := if B.isH then quicklogLoWith tab yC TICKS_V4 else 0
    let e1 : Int := if B.isH && good then quicklogLoWith tab B.r0 RHO_DEN else 0
    let e3 : Int := if B.isH && good then quicklogLoWith tab (RHO_DEN - 2 * B.r0) RHO_DEN else 0
    let shift : Int := if B.isH then -(36 : Int) * quicklogLoWith tab xA yC else 0
    let kInt : Int := if B.isH && good then (B.kap : Int) * (KAP_UNIT : Int) else 0
    let yF0 : Int := ceildivInt (8 * shift + (N_n : Int) * kInt) (16 * T_n)
    let yF1 : Int := ceildivInt (-(3 * (N_n : Int) * kInt)) (16 * T_n)
    let yF2 : Int := ceildivInt (9 * (N_n : Int) * kInt) (16 * T_n)
    let FOk : Bool :=
      if B.isH then
        decide (0 < F0 ∧ yF0 ≤ quicklogLoWith tab F0 DEN ∧
                0 < F1 ∧ yF1 ≤ quicklogLoWith tab F1 DEN ∧
                0 < F2 ∧ yF2 ≤ quicklogLoWith tab F2 DEN)
      else
        decide (F0 = DEN ∧ F1 = DEN ∧ F2 = DEN)
    if !FOk then false
    else
      let yFac0 : Nat → Int := fun p => ceildivInt (-(B_n : Int) * quicklogLoWith tab M_V4 p - 36 * la) B_n
      let yFac1 : Nat → Int := fun p =>
        ceildivInt (-(B_n : Int) * quicklogLoWith tab M_V4 p - 36 * lc - (if good then 72 * e1 else 0)) T_n
      let yFac3 : Nat → Int := fun p =>
        ceildivInt (-(B_n : Int) * quicklogLoWith tab M_V4 p - 36 * lc - (if good then 72 * e3 else 0)) T_n
      let facOk : Bool :=
        if B.isH then
          allNat V fun v =>
            decide (0 < f0[v]! ∧ yFac0 B.v0[v]! ≤ quicklogLoWith tab f0[v]! DEN ∧
                    0 < f1[v]! ∧ yFac1 B.v1[v]! ≤ quicklogLoWith tab f1[v]! DEN ∧
                    0 < f2[v]! ∧ yFac1 B.v2[v]! ≤ quicklogLoWith tab f2[v]! DEN ∧
                    0 < f3[v]! ∧ yFac3 B.v3[v]! ≤ quicklogLoWith tab f3[v]! DEN)
        else
          allNat V fun v =>
            decide (f0[v]! = B.v0[v]! * 1000 ∧ f1[v]! = B.v1[v]! * 1000 ∧
                    f2[v]! = B.v2[v]! * 1000 ∧ f3[v]! = B.v3[v]! * 1000)
      if !facOk then false
      else
        allNat V fun j =>
          if good && !B.mask[j]! then true
          else
            let x := f0[j]!; let y := f1[j]!; let z := f2[j]!; let t := f3[j]!
            let tjRow := B.tagIdx[j]! * U
            allNat (j + 1) fun k =>
              if (B.mask[j]! && B.mask[k]!) != good then true
              else
                let p := f0[k]!; let q := f1[k]!; let r := f2[k]!; let s := f3[k]!
                let pTag := tagMat[tjRow + B.tagIdx[k]!]!
                let common := pTag * F0
                let last := pTag * (F1 * (t * (q + r) + (y + z) * s) + F2 * (t * s))
                let w0 := x * p
                let w1 := ceildivNat (y * q * common) D2
                let w2 := ceildivNat (y * r * common) D2
                let w3 := ceildivNat (z * q * common) D2
                let w4 := ceildivNat (z * r * common) D2
                let w5 := ceildivNat last D2
                let tt := w1 + w2 + w3 + w4 + w5
                if decide (b_s ≤ a_s ∧ w0 ^ a_s + tt ^ b_s * D2ab ≤ D2a) then true
                else
                  let pr := proposeFn w0 w1 w2 w3 w4 w5 B_n T_n N_n
                  check6Tree tab w0 w1 w2 w3 w4 w5 B_n T_n N_n pr.1 pr.2 41 0 1

/-- Compute untrusted factor arrays via `upperExpInt` and hand them to `checkPassWith`. -/
def checkPass (tab : Array Nat) (lTab : Array Int64) (eTab : Array UInt64) (penTab32 : Array (Int64 × Int64))
    (B : BandV4) (good : Bool) : Bool :=
  let V := B.v0.size
  let U := B.uniqTags.size
  let B_n : Nat := if B.isH then 778 else 3112
  let T_n : Nat := if B.isH then (if good then 706 else 778) else 3112
  let N_n : Nat := if B.isH then 1000 else 3964
  let tagMat : Array Nat := Array.ofFn (n := U * U) fun idx =>
    let a := idx.val / U
    let b := idx.val % U
    upperExpInt tab (ceildivInt ((B_n : Int) * (B.uniqTags[a]! * B.uniqTags[b]!) * (UNIT : Int)) (T_n * M2_V4))
  let xA : Nat := if good then B.A1 else B.A0
  let yC : Nat := if good then B.C1 else B.C0
  let la : Int := if B.isH then quicklogLoWith tab xA TICKS_V4 else 0
  let lc : Int := if B.isH then quicklogLoWith tab yC TICKS_V4 else 0
  let e1 : Int := if B.isH && good then quicklogLoWith tab B.r0 RHO_DEN else 0
  let e3 : Int := if B.isH && good then quicklogLoWith tab (RHO_DEN - 2 * B.r0) RHO_DEN else 0
  let shift : Int := if B.isH then -(36 : Int) * quicklogLoWith tab xA yC else 0
  let kInt : Int := if B.isH && good then (B.kap : Int) * (KAP_UNIT : Int) else 0
  let F0 : Nat := if B.isH then upperExpInt tab (ceildivInt (8 * shift + (N_n : Int) * kInt) (16 * T_n)) else DEN
  let F1 : Nat := if B.isH then upperExpInt tab (ceildivInt (-(3 * (N_n : Int) * kInt)) (16 * T_n)) else DEN
  let F2 : Nat := if B.isH then upperExpInt tab (ceildivInt (9 * (N_n : Int) * kInt) (16 * T_n)) else DEN
  let yFac0 : Nat → Int := fun p => ceildivInt (-(B_n : Int) * quicklogLoWith tab M_V4 p - 36 * la) B_n
  let yFac1 : Nat → Int := fun p =>
    ceildivInt (-(B_n : Int) * quicklogLoWith tab M_V4 p - 36 * lc - (if good then 72 * e1 else 0)) T_n
  let yFac3 : Nat → Int := fun p =>
    ceildivInt (-(B_n : Int) * quicklogLoWith tab M_V4 p - 36 * lc - (if good then 72 * e3 else 0)) T_n
  let f0 : Array Nat := Array.ofFn (n := V) fun v =>
    if B.isH then upperExpInt tab (yFac0 B.v0[v.val]!) else B.v0[v.val]! * 1000
  let f1 : Array Nat := Array.ofFn (n := V) fun v =>
    if B.isH then upperExpInt tab (yFac1 B.v1[v.val]!) else B.v1[v.val]! * 1000
  let f2 : Array Nat := Array.ofFn (n := V) fun v =>
    if B.isH then upperExpInt tab (yFac1 B.v2[v.val]!) else B.v2[v.val]! * 1000
  let f3 : Array Nat := Array.ofFn (n := V) fun v =>
    if B.isH then upperExpInt tab (yFac3 B.v3[v.val]!) else B.v3[v.val]! * 1000
  checkPassWith tab (proposeStep tab lTab eTab penTab32) B good tagMat F0 F1 F2 f0 f1 f2 f3

def checkTableV4 (tab : Array Nat) (B : BandV4) : Bool :=
  let lTab := logTab256_32
  let eTab := expTab256_32
  let penTab32 := mkPenTab32 tab
  checkPass tab lTab eTab penTab32 B false &&
  (if B.isH then checkPass tab lTab eTab penTab32 B true else true)

def checkBandV4 (tab : Array Nat) (B : BandV4) : Bool :=
  let eLo := B.nodes.map (fun x => hbLo x G_V4)
  let eHi := B.nodes.map (fun x => hbHi x G_V4)
  checkGrid B eLo &&
  checkRowPrices B eLo eHi &&
  (if B.isH then checkSecondary B else true) &&
  checkTableV4 tab B

end C6V4
