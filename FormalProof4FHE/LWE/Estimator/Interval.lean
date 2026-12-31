/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import Std

@[expose] public section

/-!
# Certified Rational Interval Arithmetic for LWE Security Estimation

This module implements pure `Std`-only exact rational closed intervals `[lo, hi]`
together with outward dyadic rounding and elementary/transcendental enclosures
(`sqrt`, `exp`, `log`, `log2`, `pow2`, `rpow`, `coth`, `tanh`, `erf`, `ballLogVol`,
`logGH`).

All mathematical soundness theorems linking these rational enclosures to `ℝ`
(`Real.exp`, `Real.log`, `Real.sqrt`, `Real.pi`, `Real.Gamma`, etc.) are proved
in `FormalProof4FHE.LWE.Estimator.IntervalSoundness`.
-/

namespace FormalProof4FHE.LWE.Estimator

/-- Default dyadic rounding precision (bits after the binary point). -/
def defaultPrec : Nat := 40

/-- Closed rational interval `[lo, hi]`. -/
structure Interval where
  lo : Rat
  hi : Rat
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Interval

/-- An interval is valid when `lo ≤ hi`. -/
def Valid (I : Interval) : Prop := I.lo ≤ I.hi

/-- Decidable validity check. -/
def isValid (I : Interval) : Bool := decide (I.lo ≤ I.hi)

/-- Exact singleton interval `[x, x]`. -/
def point (x : Rat) : Interval := ⟨x, x⟩

/-- Natural number as a point interval. -/
def ofNat (n : Nat) : Interval := point (n : Rat)

/-- Integer as a point interval. -/
def ofInt (z : Int) : Interval := point (z : Rat)

/-- Floor of a rational number to an integer via floor division. -/
def ratFloor (q : Rat) : Int := Int.fdiv q.num (q.den : Int)

/-- Ceiling of a rational number to an integer. -/
def ratCeil (q : Rat) : Int := -Int.fdiv (-q.num) (q.den : Int)

/-- Round a rational down to a dyadic with denominator `2^prec`. -/
def floorDyadic (prec : Nat) (q : Rat) : Rat :=
  let s : Nat := 2 ^ prec
  (Int.fdiv (q.num * (s : Int)) (q.den : Int) : Rat) / (s : Rat)

/-- Round a rational up to a dyadic with denominator `2^prec`. -/
def ceilDyadic (prec : Nat) (q : Rat) : Rat :=
  let s : Nat := 2 ^ prec
  (-Int.fdiv (-(q.num * (s : Int))) (q.den : Int) : Rat) / (s : Rat)

/-- Outward rounding of an interval to `prec` binary fractional bits. -/
def roundOut (I : Interval) (prec : Nat := defaultPrec) : Interval :=
  ⟨floorDyadic prec I.lo, ceilDyadic prec I.hi⟩

/-- Midpoint of an interval (useful for display, never used for soundness). -/
def mid (I : Interval) : Rat := (I.lo + I.hi) / 2

/-- Width of an interval. -/
def width (I : Interval) : Rat := I.hi - I.lo

/-- Hull (enclosing interval) of two intervals. -/
def hull (A B : Interval) : Interval :=
  ⟨min A.lo B.lo, max A.hi B.hi⟩

def add (A B : Interval) : Interval :=
  ⟨A.lo + B.lo, A.hi + B.hi⟩

def neg (A : Interval) : Interval :=
  ⟨-A.hi, -A.lo⟩

def sub (A B : Interval) : Interval :=
  ⟨A.lo - B.hi, A.hi - B.lo⟩

def mul (A B : Interval) : Interval :=
  if 0 ≤ A.lo then
    if 0 ≤ B.lo then ⟨A.lo * B.lo, A.hi * B.hi⟩
    else if B.hi ≤ 0 then ⟨A.hi * B.lo, A.lo * B.hi⟩
    else ⟨A.hi * B.lo, A.hi * B.hi⟩
  else if A.hi ≤ 0 then
    if 0 ≤ B.lo then ⟨A.lo * B.hi, A.hi * B.lo⟩
    else if B.hi ≤ 0 then ⟨A.hi * B.hi, A.lo * B.lo⟩
    else ⟨A.lo * B.hi, A.lo * B.lo⟩
  else
    if 0 ≤ B.lo then ⟨A.lo * B.hi, A.hi * B.hi⟩
    else if B.hi ≤ 0 then ⟨A.hi * B.lo, A.lo * B.lo⟩
    else
      let p1 := A.lo * B.hi
      let p2 := A.hi * B.lo
      let p3 := A.lo * B.lo
      let p4 := A.hi * B.hi
      ⟨if p1 ≤ p2 then p1 else p2, if p3 ≤ p4 then p4 else p3⟩

def mulRound (A B : Interval) (prec : Nat := defaultPrec) : Interval :=
  (mul A B).roundOut prec

/-- Exact rational power of 2 for an integer exponent. -/
def twoPowInt (k : Int) : Rat :=
  if 0 ≤ k then
    ((2 : Rat) ^ k.toNat)
  else
    1 / ((2 : Rat) ^ (-k).toNat)

/-- Find integer `k` such that `1 ≤ x / 2^k < 2` for `x > 0`. -/
def frexpExp (x : Rat) : Int :=
  let numBits : Int := (Nat.log2 x.num.toNat : Int)
  let denBits : Int := (Nat.log2 x.den : Int)
  let k0 : Int := numBits - denBits
  let m0 := x * twoPowInt (-k0)
  if m0 < 1 then k0 - 1
  else if 2 ≤ m0 then k0 + 1
  else k0

/-- Reciprocal of a strictly positive interval (`0 < A.lo`), preserving `prec` significant bits
even for very large `A` (e.g. `A ≈ 2^128`) by scaling rounding precision with `frexpExp A.hi`. -/
def invPos (A : Interval) (prec : Nat := defaultPrec) : Interval :=
  if 0 < A.lo then
    let shift : Int := frexpExp A.hi
    let effPrec : Nat := if 0 < shift then prec + shift.toNat else prec
    (⟨1 / A.hi, 1 / A.lo⟩ : Interval).roundOut effPrec
  else
    ⟨0, 0⟩

/-- Division `A / B` assuming `0 < B.lo`. -/
def divPos (A B : Interval) (prec : Nat := defaultPrec) : Interval :=
  mulRound A (invPos B prec) prec

/-- Outward-rounded division `A / n` by a positive natural number `n > 0` (`O(1)` single rounding,
avoiding `invPos` + `frexpExp` + `mulRound` inside inner loops). -/
def divNat (A : Interval) (n : Nat) (prec : Nat := defaultPrec) : Interval :=
  if n == 0 then point 0
  else (⟨A.lo / (n : Rat), A.hi / (n : Rat)⟩ : Interval).roundOut prec

/-- Scale an interval by a nonnegative rational `c ≥ 0`. -/
def scaleNonneg (c : Rat) (A : Interval) : Interval :=
  ⟨c * A.lo, c * A.hi⟩

/-- Natural-number power of a nonnegative interval (`0 ≤ A.lo`). -/
def powNatNonneg (A : Interval) (k : Nat) (prec : Nat := defaultPrec) : Interval :=
  match k with
  | 0 => point 1
  | 1 => A
  | n + 1 =>
    let half := powNatNonneg A ((n + 1) / 2) prec
    let sq := mulRound half half prec
    if (n + 1) % 2 == 0 then sq else mulRound sq A prec
termination_by k
decreasing_by
  omega

/-- Square root enclosure of a single nonnegative rational `x ≥ 0`. -/
def sqrtRat (x : Rat) (prec : Nat := defaultPrec) : Interval :=
  if x ≤ 0 then
    point 0
  else
    let scale : Nat := 2 ^ prec
    let scaled : Nat := (x.num.toNat * (scale * scale)) / x.den
    let r : Nat := Nat.sqrt scaled
    ⟨(r : Rat) / (scale : Rat), ((r + 1 : Nat) : Rat) / (scale : Rat)⟩

/-- Square root enclosure of a nonnegative interval. -/
def sqrt (A : Interval) (prec : Nat := defaultPrec) : Interval :=
  let loI := sqrtRat A.lo prec
  let hiI := sqrtRat A.hi prec
  ⟨loI.lo, hiI.hi⟩

/-! ### Certified fundamental constants -/

/-- Certified bracket for `π` (`Real.pi_gt_d6` / `Real.pi_lt_d6` and tighter `d20` bounds).
We use 15-digit certified rational bounds provable in Mathlib via `Real.pi_gt_d20` / `Real.pi_lt_d20`
(or Machins/d6 fallback if needed; `3.141592653589793 < π < 3.141592653589794`). -/
def pi : Interval :=
  ⟨3141592653589793 / 1000000000000000, 3141592653589794 / 1000000000000000⟩

/-- Certified bracket for `ln 2` (`0.6931471803 < ln 2 < 0.6931471808`, matching Mathlib's
`Real.log_two_gt_d9` and `Real.log_two_lt_d9`). -/
def ln2 : Interval :=
  ⟨6931471803 / 10000000000, 6931471808 / 10000000000⟩

/-- Certified bracket for `e = exp 1` (`2.7182818283 < e < 2.7182818286`, matching Mathlib's
`Real.exp_one_gt_d9` and `Real.exp_one_lt_d9`). -/
def eConst : Interval :=
  ⟨27182818283 / 10000000000, 27182818286 / 10000000000⟩

/-- Certified bracket for `2 * π * e`. -/
def twoPiE : Interval :=
  mulRound (mulRound (ofNat 2) pi) eConst

/-- Certified bracket for `√(2 * π)`. -/
def sqrtTwoPi : Interval :=
  sqrt (mulRound (ofNat 2) pi)

/-! ### Certified `exp` via range reduction by `ln 2` and Taylor series -/

/-- `n!` as a `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Partial sum `∑_{k=0}^{n-1} u^k / k!` for `exp(u)` (structurally recursive on `n`
for clean Lean kernel reduction). -/
def expTaylorSum (u : Rat) (n : Nat) : Rat :=
  let rec go (k : Nat) (term acc : Rat) : Nat → Rat
    | 0 => acc
    | rem + 1 =>
      let nextAcc := acc + term
      let nextTerm := term * u / ((k + 1 : Nat) : Rat)
      go (k + 1) nextTerm nextAcc rem
  go 0 1 0 n

/-- Adaptive Taylor/atanh series order for `expRat` and `logRat`:
- `5` terms for `prec ≤ 18` (remainder `< 1.16 × 10^{-6} < 2^{-19.7} ≪ 2^{-18}`, halving kernel `Rat` denominator bit-lengths at `prec = 16`),
- `8` terms for `prec > 18` (remainder `< 10^{-9}`, matching default `prec = 40..53`). -/
def seriesOrder (prec : Nat) : Nat :=
  if prec ≤ 18 then 5 else 8

/-- Certified enclosure of `exp(u)` for any rational `u` with `|u| ≤ 1`,
using Mathlib's `Real.exp_bound` remainder `|u|^n * (n + 1) / (n! * n)`. -/
def expSmallRat (u : Rat) (n : Nat := 8) (prec : Nat := defaultPrec) : Interval :=
  let s := expTaylorSum u n
  let au := if 0 ≤ u then u else -u
  let rem := (au ^ n) * ((n + 1 : Nat) : Rat) / (((fact n) * n : Nat) : Rat)
  (⟨s - rem, s + rem⟩ : Interval).roundOut prec

/-- Certified enclosure of `exp(x)` for an arbitrary rational `x`.
Reduces `x = k * ln 2 + r` with `|r| ≤ 1`, halves until `|r| ≤ 1/8`,
computes `exp(r)` via `expSmallRat` (`seriesOrder prec` terms), and multiplies by `2^k`. -/
def expRat (x : Rat) (prec : Nat := defaultPrec) : Interval :=
  let k : Int := ratFloor (x / ln2.hi)
  let rI : Interval := sub (point x) (if 0 ≤ k then scaleNonneg (k : Rat) ln2
    else neg (scaleNonneg ((-k : Int) : Rat) ln2))
  let rRounded := rI.roundOut (prec + 4)
  -- Ensure `|a| ≤ 1/8` and `|b| ≤ 1/8` by halving if needed.
  let rec evalReduced (a b : Rat) : Nat → Interval
    | 0 =>
      let nTerms := seriesOrder prec
      let loI := expSmallRat a nTerms prec
      let hiE := if a == b then loI.hi else (expSmallRat b nTerms prec).hi
      ⟨loI.lo, hiE⟩
    | halves + 1 =>
      let ma := if 0 ≤ a then a else -a
      let mb := if 0 ≤ b then b else -b
      if ma ≤ 1 / 8 && mb ≤ 1 / 8 then
        let nTerms := seriesOrder prec
        let loI := expSmallRat a nTerms prec
        let hiE := if a == b then loI.hi else (expSmallRat b nTerms prec).hi
        ⟨loI.lo, hiE⟩
      else
        let subI := evalReduced (a / 2) (b / 2) halves
        mulRound subI subI prec
  let expR := evalReduced rRounded.lo rRounded.hi 20
  let scale := twoPowInt k
  (⟨max 0 (scale * expR.lo), scale * expR.hi⟩ : Interval).roundOut prec

/-- Certified enclosure of `exp(x)` for an interval `I`.
By monotonicity of `exp`, `exp(I) ⊆ [exp(I.lo).lo, exp(I.hi).hi]`. -/
def exp (I : Interval) (prec : Nat := defaultPrec) : Interval :=
  let loI := expRat I.lo prec
  let hiVal := if I.lo == I.hi then loI.hi else (expRat I.hi prec).hi
  ⟨loI.lo, hiVal⟩

/-! ### Certified `log` via base-2 range reduction and `atanh` series -/

/-- Partial sum `2 * ∑_{j=0}^{n-1} t^{2j+1} / (2j + 1)` for `log((1+t)/(1-t))`
(structurally recursive on `n` for clean Lean kernel reduction). -/
def logAtanhSum (t : Rat) (n : Nat) : Rat :=
  let t2 := t * t
  let rec go (j : Nat) (tpow acc : Rat) : Nat → Rat
    | 0 => 2 * acc
    | rem + 1 =>
      let nextAcc := acc + tpow / ((2 * j + 1 : Nat) : Rat)
      go (j + 1) (tpow * t2) nextAcc rem
  go 0 t 0 n

/-- Certified enclosure of `log(m)` for `1 ≤ m ≤ 2` via `t = (m - 1) / (m + 1) ∈ [0, 1/3]`. -/
def logUnitRat (m : Rat) (n : Nat := 8) (prec : Nat := defaultPrec) : Interval :=
  if m == 1 then point 0
  else
    let t := (m - 1) / (m + 1)
    let s := logAtanhSum t n
    let tail := 2 * (t ^ (2 * n + 1)) / (((2 * n + 1 : Nat) : Rat) * (1 - t * t))
    (⟨s, s + tail⟩ : Interval).roundOut prec

/-- Certified enclosure of `log(x)` for a strictly positive rational `x > 0`. -/
def logRat (x : Rat) (prec : Nat := defaultPrec) : Interval :=
  if x ≤ 0 then
    point 0
  else
    let nTerms := seriesOrder prec
    let k := frexpExp x
    let m := x * twoPowInt (-k)
    let mLo := max 1 (floorDyadic (prec + 4) m)
    let mHi := min 2 (ceilDyadic (prec + 4) m)
    let loI := logUnitRat mLo nTerms prec
    let logMHi := if mLo == mHi then loI.hi else (logUnitRat mHi nTerms prec).hi
    let logM : Interval := ⟨loI.lo, logMHi⟩
    let kLn2 := if 0 ≤ k then scaleNonneg (k : Rat) ln2
                else neg (scaleNonneg ((-k : Int) : Rat) ln2)
    (add kLn2 logM).roundOut prec

/-- Certified enclosure of `log(x)` for a strictly positive interval (`0 < I.lo`). -/
def log (I : Interval) (prec : Nat := defaultPrec) : Interval :=
  if I.lo ≤ 0 then
    point 0
  else
    let loI := logRat I.lo prec
    let hiVal := if I.lo == I.hi then loI.hi else (logRat I.hi prec).hi
    ⟨loI.lo, hiVal⟩

/-- Certified enclosure of `log₂(x) = log(x) / ln 2` for `0 < I.lo`. -/
def log2 (I : Interval) (prec : Nat := defaultPrec) : Interval :=
  divPos (log I prec) ln2 prec

/-- Certified enclosure of `2^x = exp(x * ln 2)`. -/
def pow2 (I : Interval) (prec : Nat := defaultPrec) : Interval :=
  exp (mulRound I ln2 prec) prec

/-- Certified enclosure of `a^b = exp(b * log(a))` for `0 < a.lo`. -/
def rpow (A B : Interval) (prec : Nat := defaultPrec) : Interval :=
  exp (mulRound B (log A prec) prec) prec

/-- Certified enclosure of `tanh(x) = (exp(2x) - 1) / (exp(2x) + 1)` for `x ≥ 0`.
For large `x` (e.g. `x ≥ 30`), uses `1 - 2 * exp(-2x) ≤ tanh(x) ≤ 1` to avoid huge rationals. -/
def tanhNonneg (I : Interval) (prec : Nat := defaultPrec) : Interval :=
  let evalPt (x : Rat) : Interval :=
    if x ≤ 0 then point 0
    else if 30 ≤ x then
      let eNeg := expRat (-2 * x) prec
      (⟨max 0 (1 - 2 * eNeg.hi), 1⟩ : Interval).roundOut prec
    else
      let e2 := expRat (2 * x) prec
      -- `t ↦ (t - 1) / (t + 1)` is strictly increasing on `(0, ∞)`, and `exp(2x) > 1` for `x > 0`.
      let e2Lo := max 1 e2.lo
      let e2Hi := max 1 e2.hi
      let loVal := (e2Lo - 1) / (e2Lo + 1)
      let hiVal := (e2Hi - 1) / (e2Hi + 1)
      (⟨loVal, hiVal⟩ : Interval).roundOut prec
  let a := evalPt I.lo
  let b := evalPt I.hi
  ⟨a.lo, b.hi⟩

/-- Certified enclosure of `coth(x) = (exp(2x) + 1) / (exp(2x) - 1)` for `x > 0`.
Decreasing in `x`: `coth(I.hi) ≤ coth(x) ≤ coth(I.lo)`. -/
def cothPos (I : Interval) (prec : Nat := defaultPrec) : Interval :=
  let evalPt (x : Rat) : Interval :=
    if x ≤ 0 then point 1
    else if 30 ≤ x then
      let eNeg := expRat (-2 * x) prec
      -- `1 < coth(x) = 1 + 2 / (exp(2x) - 1) ≤ 1 + 3 * exp(-2x)` for `x ≥ 30`.
      (⟨1, 1 + 3 * eNeg.hi⟩ : Interval).roundOut prec
    else
      let e2 := expRat (2 * x) prec
      -- `t ↦ (t + 1) / (t - 1)` is strictly decreasing on `(1, ∞)`.
      if e2.lo ≤ 1 then
        -- Since `exp(2x) - 1 ≥ 2x`, `1 ≤ coth(x) ≤ (e2.hi + 1) / (2x)`.
        (⟨1, (max 1 e2.hi + 1) / (2 * x)⟩ : Interval).roundOut prec
      else
        let loVal := (e2.hi + 1) / (e2.hi - 1)
        let hiVal := (e2.lo + 1) / (e2.lo - 1)
        (⟨loVal, hiVal⟩ : Interval).roundOut prec
  let a := evalPt I.hi
  let b := evalPt I.lo
  ⟨a.lo, b.hi⟩

/-! ### Certified `erf` for nonnegative arguments -/

/-- Alternating Taylor partial sum for `(√π / 2) * erf(x) = ∑_{k=0}^{n-1} (-1)^k x^{2k+1} / (k!(2k+1))`. -/
def erfTaylorRaw (x : Rat) (n : Nat) : Rat :=
  let x2 := x * x
  let rec go (k : Nat) (xpow : Rat) (kf : Nat) (acc : Rat) : Rat :=
    if k ≥ n then acc
    else
      let term := xpow / (((kf * (2 * k + 1)) : Nat) : Rat)
      let nextAcc := if k % 2 == 0 then acc + term else acc - term
      go (k + 1) (xpow * x2) (kf * (k + 1)) nextAcc
  termination_by n - k
  go 0 x 1 0

/-- Certified enclosure of `erf(x)` for a single rational `x ≥ 0`.
For `0 ≤ x ≤ 3`, uses alternating Taylor series with `n = 28` (even) and `n = 29` (odd)
terms (since `x^2 ≤ 9 < 28`, terms are strictly decreasing after `k = 9`).
For `x > 3`, uses certified Mills-ratio bounds on `erfc(x)`:
`(2x / (2x^2 + 1)) * e^{-x^2} / √π ≤ erfc(x) ≤ e^{-x^2} / (x √π)`. -/
def erfRat (x : Rat) (prec : Nat := defaultPrec) : Interval :=
  if x ≤ 0 then point 0
  else if x ≤ 3 then
    let sLo := erfTaylorRaw x 28
    let sHi := erfTaylorRaw x 29
    let scale := divPos (ofNat 2) (sqrt pi prec) prec
    let raw := mulRound scale ⟨sLo, sHi⟩ prec
    ⟨max 0 raw.lo, min 1 raw.hi⟩
  else
    let eNeg := expRat (-(x * x)) prec
    let sqrtPi := sqrt pi prec
    let erfcHi := divPos eNeg (mulRound (point x) sqrtPi prec) prec
    let erfcLo := divPos (mulRound (point (2 * x / (2 * x * x + 1))) eNeg prec) sqrtPi prec
    let lo := max 0 (1 - erfcHi.hi)
    let hi := min 1 (1 - erfcLo.lo)
    (⟨lo, hi⟩ : Interval).roundOut prec

/-- Certified enclosure of `erf(x)` for a nonnegative interval `I`. -/
def erf (I : Interval) (prec : Nat := defaultPrec) : Interval :=
  let a := erfRat I.lo prec
  let b := erfRat I.hi prec
  ⟨a.lo, b.hi⟩

/-! ### Certified `log Γ(d/2 + 1)`, `ballLogVol`, and `logGH` -/

/-- Exact `log Γ(d/2 + 1)` enclosed by intervals.
- For even `d = 2k`: `Γ(k + 1) = k!`, so `log Γ(k + 1) = ∑_{j=1}^k log(j)`.
- For odd `d = 2k + 1`: `Γ(k + 3/2) = √π * ∏_{j=0}^k (j + 1/2)`, so
  `log Γ(k + 3/2) = (1/2) log π + ∑_{j=0}^k log((2j + 1) / 2)`. -/
def logGammaHalfPlusOne (d : Nat) (prec : Nat := defaultPrec) : Interval :=
  if d % 2 == 0 then
    let k := d / 2
    let rec goEven (j : Nat) (acc : Interval) : Interval :=
      if j > k then acc
      else goEven (j + 1) (add acc (logRat (j : Rat) prec)).roundOut
    termination_by k + 1 - j
    goEven 1 (point 0)
  else
    let k := d / 2
    let init := scaleNonneg (1 / 2) (log pi prec)
    let rec goOdd (j : Nat) (acc : Interval) : Interval :=
      if j > k then acc
      else goOdd (j + 1) (add acc (logRat (((2 * j + 1 : Nat) : Rat) / 2) prec)).roundOut
    termination_by k + 1 - j
    goOdd 0 init

/-- Natural log of volume of the `d`-dimensional unit ball:
`ballLogVol(d) = (d / 2) * log(π) - log Γ(d / 2 + 1)`. -/
def ballLogVol (d : Nat) (prec : Nat := defaultPrec) : Interval :=
  let term1 := scaleNonneg ((d : Rat) / 2) (log pi prec)
  let term2 := logGammaHalfPlusOne d prec
  (sub term1 term2).roundOut prec

/-- Low-dimension Gaussian Heuristic constants (`d < 49`), matching `lattice-estimator/estimator/util.py`. -/
def ghConstant : Nat → Rat
  | 1 => 0
  | 2 => -50511 / 100000
  | 3 => -46488 / 100000
  | 4 => -39100 / 100000
  | 5 => -29759 / 100000
  | 6 => -24880 / 100000
  | 7 => -21970 / 100000
  | 8 => -15748 / 100000
  | 9 => -14673 / 100000
  | 10 => -7541 / 100000
  | 11 => -4870 / 100000
  | 12 => -1045 / 100000
  | 13 => 2298 / 100000
  | 14 => 4212 / 100000
  | 15 => 7014 / 100000
  | 16 => 9205 / 100000
  | 17 => 12004 / 100000
  | 18 => 14988 / 100000
  | 19 => 17351 / 100000
  | 20 => 18659 / 100000
  | 21 => 20971 / 100000
  | 22 => 22728 / 100000
  | 23 => 24951 / 100000
  | 24 => 26313 / 100000
  | 25 => 27662 / 100000
  | 26 => 29430 / 100000
  | 27 => 31399 / 100000
  | 28 => 32494 / 100000
  | 29 => 34796 / 100000
  | 30 => 36118 / 100000
  | 31 => 37531 / 100000
  | 32 => 39056 / 100000
  | 33 => 39958 / 100000
  | 34 => 41473 / 100000
  | 35 => 42560 / 100000
  | 36 => 44222 / 100000
  | 37 => 45396 / 100000
  | 38 => 46275 / 100000
  | 39 => 47550 / 100000
  | 40 => 48889 / 100000
  | 41 => 50009 / 100000
  | 42 => 51312 / 100000
  | 43 => 52463 / 100000
  | 44 => 52903 / 100000
  | 45 => 53930 / 100000
  | 46 => 55289 / 100000
  | 47 => 56343 / 100000
  | 48 => 57204 / 100000
  | 49 => 58184 / 100000
  | 50 => 58852 / 100000
  | _ => 0

/-- Certified enclosure of `log_gh(d, logvol)`. -/
def logGH (d : Nat) (logvol : Interval) (prec : Nat := defaultPrec) : Interval :=
  if d == 0 then point 0
  else if d < 49 then
    (add (point (ghConstant d)) (divPos logvol (ofNat d) prec)).roundOut prec
  else
    divPos (sub logvol (ballLogVol d prec)) (ofNat d) prec

/-! ### Formatting helper for human-readable decimal output -/

/-- Format a rational number to `digits` decimal places (for CLI reporting only). -/
def formatRat (q : Rat) (digits : Nat := 1) : String :=
  let neg := q < 0
  let aq := if neg then -q else q
  let scale : Nat := 10 ^ digits
  let scaled := (aq.num.toNat * scale * 2 + aq.den) / (2 * aq.den)
  let intPart := scaled / scale
  let fracPart := scaled % scale
  let fracStr := toString fracPart
  let padded := String.ofList (List.replicate (digits - fracStr.length) '0') ++ fracStr
  let prefix_ := if neg then "-" else ""
  if digits == 0 then s!"{prefix_}{intPart}"
  else s!"{prefix_}{intPart}.{padded}"

end Interval

end FormalProof4FHE.LWE.Estimator
