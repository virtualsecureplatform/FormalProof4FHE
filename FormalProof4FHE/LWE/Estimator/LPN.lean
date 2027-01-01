/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Interval
public import FormalProof4FHE.LWE.Estimator.Parameters
public import FormalProof4FHE.LWE.Estimator.Reduction
public import FormalProof4FHE.LWE.Estimator.PrimalUSVP

@[expose] public section

/-!
# Learning Parity with Noise (LPN) & Syndrome Decoding Concrete Security Estimator and Kernel-Certified Lower Bounds

Pure `Std`-only implementation (ZERO Mathlib imports) covering classical and quantum LPN &
Syndrome Decoding concrete security estimation over `𝔽₂`, `𝔽_p`, `ℤ_{2^λ}`, and `ℤ_q`, across
Bernoulli, exact-weight, and regular-weight noise models, together with `decide +kernel`-ready
pure-`Rat` `Interval` globally unbounded lower-bound checkers:

1. **Parameters, Algebra & Presets**:
   - `LPNModulus` (`f2`, `primeField`, `pow2Ring`, `generalMod`),
   - `LPNNoiseModel` (`bernoulli`, `exactWeight`, `regularWeight`),
   - `LPNForm` (`primal`, `dual`),
   - `LPNParams` (handling both finite `m > 0` and unlimited `m = 0` samples, plus `LWYY24`
     ring-halving weight projection `effectiveWeightRing` / `halvedNoiseRate`),
   - `LPNPresets` (Classic LPN, Ferret & PCG/Silent-OT, `LWYY24` field/ring benchmarks, and
     NIST Code-Based PQC Syndrome Decoding benchmarks: Classic McEliece, BIKE, HQC), plus
     `allPresets` and `lookupPreset`.
2. **Concrete Classical & Quantum Attack Suite (Search-Then-Certify `Rat` `Interval`)**:
   - Classical: `estimateGauss`, `estimatePooledGauss` (`EKM17`), `estimateLPNBKW` (`BKW`/`LF1`/`LF2`/
     `BV16` covering-code BKW), `estimatePrange`, `estimateSternDumer` (`Ste88`/`Dum91`/`Pet10`),
     `estimateBJMM` (`BJMM12`), `estimateBothMay` (`BM18` NN-ISD), `estimateRegularISD`
     (`ES24` `2023/1568`), `estimateAlgebraicRSD` (`BØ23` `2023/176`), `estimateSD2`
     (`CDMT22` `2022/1000`), `estimateDual3` (`CDMT24` `2023/1852`), `estimateRingHalving`
     (`LWYY24` `2022/712`), and `estimateLPNViaLattice` (`PrimalUSVP.estimate` crossover).
   - Quantum: `estimateQuantumPrange` (`Ber10` + `CFS24` `2024/907` Wiedemann low-qubit circuit),
     `estimateQuantumWalkISD` (`KT17` `2017/213`), `estimateQuantumSieveISD` (`EEL25` `2024/1358`),
     `estimateQuantumBKW`, `estimateQuantumSD2`, and quantum `estimateRingHalving`.
   - Entry points: `estimateRough`, `estimateFull`, `estimateTight`, `estimateQuantum`.
3. **Kernel-Verified Globally Unbounded Lower-Bound Certifiers** (pure `Nat`/`Rat`/`Interval`,
   ZERO `Float`, formally proved sound over `ℝ` in `FormalProof4FHE.LWE.Estimator.LPNTheory`):
   - `certifyInfoTheoreticLowerBound` (Shannon / combinatorial entropy floor),
   - `certifyPrangeUnbounded` (`∀ N'` effective code lengths, exact & regular, classical & quantum),
   - `certifyISDUnbounded` (`∀ p ∈ [0, min(t, n)], ∀ ℓ ∈ [0, N - n]` universal ISD floor),
   - `certifyLPNBKWUnbounded` (`∀ a ≥ 1, ∀ b ≥ 1` with `(a + 1) * b ≥ n`),
   - `certifySD2Unbounded` (`∀ u ∈ [0, n], ∀ w ≥ 1` Statistical Decoding 2.0 floor).
-/

namespace FormalProof4FHE.LWE.Estimator.LPN

/-! ### 1. Parameters, Algebra, and Named Presets -/

/-- Underlying coefficient field or integer ring for an LPN / Syndrome Decoding instance. -/
inductive LPNModulus where
  /-- Binary finite field `𝔽₂`. -/
  | f2
  /-- Prime finite field `𝔽_p` (or finite field of cardinality `p ≥ 2`). -/
  | primeField (p : Nat)
  /-- Power-of-two integer ring `ℤ_{2^bits}` (`bits ≥ 2`, subject to `LWYY24` mod-2 halving). -/
  | pow2Ring (bits : Nat)
  /-- General integer ring `ℤ_q` (`q ≥ 2`). -/
  | generalMod (q : Nat)
  deriving Repr, BEq, DecidableEq

namespace LPNModulus

/-- Exact cardinality `|R|` of the coefficient ring/field. -/
def modulusSize : LPNModulus → Nat
  | .f2 => 2
  | .primeField p => p
  | .pow2Ring bits => 2 ^ bits
  | .generalMod q => q

/-- Whether the coefficient structure is a composite/general integer ring (not a prime field). -/
def isRing : LPNModulus → Bool
  | .pow2Ring bits => decide (bits ≥ 2)
  | .generalMod q => decide (q ≥ 4 && q % 2 == 0)
  | _ => false

/-- Whether the coefficient structure is a power-of-two ring `ℤ_{2^λ}` with `λ ≥ 2`. -/
def isPowerOfTwoRing : LPNModulus → Bool
  | .pow2Ring bits => decide (bits ≥ 2)
  | _ => false

/-- Bit-length `⌈log₂ |R|⌉` of a ring/field element. -/
def ringBits : LPNModulus → Nat
  | .f2 => 1
  | .pow2Ring bits => max 1 bits
  | .primeField p => if p ≤ 1 then 1 else Nat.log2 (p - 1) + 1
  | .generalMod q => if q ≤ 1 then 1 else Nat.log2 (q - 1) + 1

/-- Human-readable display name. -/
def name : LPNModulus → String
  | .f2 => "F_2"
  | .primeField p =>
    if p == 2 then "F_2"
    else if p > 65536 then s!"F_p({ringBits (.primeField p)}b)"
    else s!"F_{p}"
  | .pow2Ring bits => s!"Z_(2^{bits})"
  | .generalMod q => s!"Z_{q}"

/-- Certified pure-`Rat` `Interval` enclosure of `log₂ |R|`. -/
def log2ModulusInterval (mod : LPNModulus) (prec : Nat := defaultPrec) : Interval :=
  match mod with
  | .f2 => Interval.point 1
  | .pow2Ring bits => Interval.ofNat bits
  | .primeField p =>
    if p ≤ 1 then Interval.point 0
    else Interval.log2 (Interval.ofNat p) prec
  | .generalMod q =>
    if q ≤ 1 then Interval.point 0
    else Interval.log2 (Interval.ofNat q) prec

/-- Certified pure-`Rat` `Interval` enclosure of `log₂ (|R| - 1)` (zero for `𝔽₂`). -/
def log2NonzeroInterval (mod : LPNModulus) (prec : Nat := defaultPrec) : Interval :=
  let sz := mod.modulusSize
  if sz ≤ 2 then Interval.point 0
  else Interval.log2 (Interval.ofNat (sz - 1)) prec

/-- Exact `LWYY24` Theorem 3 mod-2 projection noise-scaling factor:
- For `ℤ_{2^λ}` (`λ ≥ 2`): `2^{λ - 1} / (2^λ - 1)` (fraction of nonzero elements in `ℤ_{2^λ}`
  that remain odd modulo 2; converges exponentially to `1/2`!).
- For even `ℤ_q` (`q ≥ 4`): `(q / 2) / (q - 1)`.
- Otherwise (fields `𝔽₂`, `𝔽_p`, odd `ℤ_q`): `1`. -/
def ringHalvingFactor : LPNModulus → Rat
  | .pow2Ring bits =>
    if bits ≥ 2 then
      let half : Nat := 2 ^ (bits - 1)
      (half : Rat) / ((2 * half - 1 : Nat) : Rat)
    else 1
  | .generalMod q =>
    if q ≥ 4 && q % 2 == 0 then
      ((q / 2 : Nat) : Rat) / ((q - 1 : Nat) : Rat)
    else 1
  | _ => 1

end LPNModulus

/-- Noise distribution model for LPN / Syndrome Decoding. -/
inductive LPNNoiseModel where
  /-- Independent per-coordinate Bernoulli noise: each entry is uniform nonzero with probability `τ ∈ (0, 1)`. -/
  | bernoulli (tau : Rat)
  /-- Uniform noise vector of exact Hamming weight `t` among `N` coordinates (`HW_{t,N}`). -/
  | exactWeight (t : Nat)
  /-- Block-regular noise (`RHW_{t,N}`): `t` disjoint blocks of length `⌊N/t⌋`, each of exact weight `1`. -/
  | regularWeight (t : Nat)
  deriving Repr, BEq, DecidableEq

namespace LPNNoiseModel

def name : LPNNoiseModel → String
  | .bernoulli tau => s!"Bernoulli(τ={Interval.formatRat tau 5})"
  | .exactWeight t => s!"Exact(t={t})"
  | .regularWeight t => s!"Regular(t={t})"

def isRegular : LPNNoiseModel → Bool
  | .regularWeight _ => true
  | _ => false

end LPNNoiseModel

/-- Formulation of the LPN / Syndrome Decoding problem (equivalent by `000063` Thm 4.4 / `MM11` Lemma 4.9). -/
inductive LPNForm where
  /-- Primal LPN: secret dimension `k = n`, sample count `N = m` (`m = 0` means unlimited oracle samples). -/
  | primal
  /-- Dual LPN / Syndrome Decoding: code length `N = m`, code dimension `k = n`, syndrome length `N - k`. -/
  | dual
  deriving Repr, BEq, DecidableEq

namespace LPNForm

def name : LPNForm → String
  | .primal => "primal"
  | .dual => "dual"

end LPNForm

/-- Fast modular exponentiation `base^exp mod m` in pure `Nat` (for deterministic Miller–Rabin). -/
def powModNat (base exp m : Nat) : Nat :=
  if m ≤ 1 then 0
  else
    let rec go (b e acc : Nat) : Nat :=
      if e = 0 then acc
      else
        let acc' := if e % 2 == 1 then (acc * b) % m else acc
        go ((b * b) % m) (e / 2) acc'
    termination_by e
    decreasing_by omega
    go (base % m) exp 1

/-- Single-base Miller–Rabin primality witness check for odd `n ≥ 5` with `n - 1 = d * 2^s`. -/
def millerRabinPass (n d s a : Nat) : Bool :=
  let aMod := a % n
  if aMod == 0 then true
  else
    let x0 := powModNat aMod d n
    if x0 == 1 || x0 == n - 1 then true
    else
      let rec loop (x : Nat) : Nat → Bool
        | 0 => false
        | rem + 1 =>
          let x' := (x * x) % n
          if x' == n - 1 then true
          else if x' == 1 then false
          else loop x' rem
      loop x0 (s - 1)

/-- Deterministic 12-base Miller–Rabin primality test for odd `n ≥ 5`
(provably exact for all `n < 3.317 × 10^{24}`, and fast in Lean's kernel even for 128-bit primes). -/
def millerRabinPrime (n : Nat) : Bool :=
  if n < 5 || n % 2 == 0 then false
  else
    let rec strip2 (d s : Nat) : Nat × Nat :=
      if d = 0 then (0, s)
      else if d % 2 = 0 then strip2 (d / 2) (s + 1)
      else (d, s)
    termination_by d
    decreasing_by omega
    let (d, s) := strip2 (n - 1) 0
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].all (millerRabinPass n d s)

/-- Pure-`Nat` deterministic smallest-divisor search up to `min (Nat.sqrt q) maxDiv`.
Returns `q` if `q < 2` or if no divisor `≤ maxDiv` divides `q`. -/
def smallestPrimeFactorBounded (q : Nat) (maxDiv : Nat := 1000) : Nat :=
  if q < 2 then q
  else if q % 2 == 0 then 2
  else if q % 3 == 0 then 3
  else
    let lim := min (Nat.sqrt q) maxDiv
    let rec go (d : Nat) : Nat :=
      if d > lim then q
      else if q % d == 0 then d
      else if d + 2 ≤ lim && q % (d + 2) == 0 then d + 2
      else go (d + 6)
    termination_by lim + 6 - d
    decreasing_by omega
    go 5

/-- Pure-`Nat` deterministic primality check `isPrimeNat`:
exact via `6k ± 1` trial division for `q < 10^6`, and via 12-base deterministic Miller–Rabin
for larger `q` (exact up to `3.317 × 10^{24}` and fast in `decide +kernel`). -/
def isPrimeNat (p : Nat) : Bool :=
  if p < 2 then false
  else if p == 2 || p == 3 then true
  else if p % 2 == 0 || p % 3 == 0 then false
  else
    let spf := smallestPrimeFactorBounded p 1000
    if spf < p then false
    else if p < 1000 * 1000 then true
    else millerRabinPrime p

/-- Pure-`Nat` deterministic smallest-prime-factor helper `smallestPrimeFactor`:
- For `q < 2`: returns `q`.
- If `q` has a prime factor `≤ 1000` (covers all `2^λ`, even `q`, smooth `q`, and all composites
  `< 10^6`): returns the exact smallest prime factor `p_min`.
- If `q` is prime (`isPrimeNat q = true`): returns `q`.
- If `q ≥ 10^6` is a composite whose prime factors all exceed `1000`: returns `2` (conservative
  fallback so `projectModToPrimeFactor` conservatively projects to `𝔽₂` with noise factor `1/2`,
  which strictly lower-bounds any odd-prime-factor projection!). -/
def smallestPrimeFactor (q : Nat) : Nat :=
  if q < 2 then q
  else
    let spf := smallestPrimeFactorBounded q 1000
    if spf < q then spf
    else if q < 1000 * 1000 then q
    else if millerRabinPrime q then q
    else 2

/-- Complete specification of an LPN or Syndrome Decoding instance. -/
structure LPNParams where
  /-- Secret length / linear code dimension `k = n`. -/
  n : Nat
  /-- Sample count / code length `N = m` (`0` denotes unlimited samples for primal LPN). -/
  m : Nat := 0
  /-- Coefficient field or integer ring (default `𝔽₂`). -/
  modulus : LPNModulus := .f2
  /-- Error vector distribution (`bernoulli`, `exactWeight`, or `regularWeight`). -/
  noise : LPNNoiseModel
  /-- Primal or dual formulation (default `.primal`). -/
  form : LPNForm := .primal
  /-- Human-readable preset / instance identifier. -/
  tag : String := ""
  deriving Repr, BEq, DecidableEq

namespace LPNParams

/-- Effective code length `N` (`some m` if finite `m > 0`, `none` if unlimited). -/
def effectiveN (p : LPNParams) : Option Nat :=
  if p.m > 0 then some p.m else none

/-- Conservative Hamming weight `t` of the noise vector (`0` if unlimited `m = 0` with Bernoulli).
For finite-sample Bernoulli instances, uses the conservative floor `⌊τ · m⌋` (`ratFloor`) so
certificates condition on `wt(e) ≥ effT` rather than rounding upward. -/
def expectedWeight (p : LPNParams) : Nat :=
  match p.noise with
  | .exactWeight t => t
  | .regularWeight t => t
  | .bernoulli tau =>
    if p.m > 0 then
      (Interval.ratFloor (tau * (p.m : Rat))).toNat
    else 0

/-- Per-coordinate noise rate `τ ∈ (0, 1)`. -/
def noiseRate (p : LPNParams) : Rat :=
  match p.noise with
  | .bernoulli tau => tau
  | .exactWeight t | .regularWeight t =>
    if p.m > 0 then (t : Rat) / (p.m : Rat) else 0

/-- Code rate `R = k / N` (`0` when `m = 0`). -/
def codeRate (p : LPNParams) : Rat :=
  if p.m > 0 then (p.n : Rat) / (p.m : Rat) else 0

/-- Conservative effective noise weight after `LWYY24` (`2022/712` Theorem 3) mod-2 ring projection:
for `ℤ_{2^λ}` (`λ ≥ 2`) or even `ℤ_q`, each nonzero entry stays odd mod 2 with exact probability
`ringHalvingFactor = 2^{λ-1} / (2^λ - 1) ≈ 1/2`. Uses conservative `ratFloor` (`⌊f · t⌋`) so
projected random-weight instances are conditioned on `wt(e mod 2) ≥ effT`. -/
def effectiveWeightRing (p : LPNParams) : Nat :=
  let t := p.expectedWeight
  if p.modulus.isRing then
    let f := p.modulus.ringHalvingFactor
    (Interval.ratFloor (f * (t : Rat))).toNat
  else t

/-- Effective noise rate after `LWYY24` mod-2 ring projection (`f · τ` on rings, `τ` on fields). -/
def halvedNoiseRate (p : LPNParams) : Rat :=
  let tau := p.noiseRate
  if p.modulus.isRing then p.modulus.ringHalvingFactor * tau else tau

/-- Whether the instance uses regular block noise. -/
def isRegular (p : LPNParams) : Bool := p.noise.isRegular

/-- Whether the instance is over `𝔽₂`. -/
def isBinary (p : LPNParams) : Bool := p.modulus.modulusSize == 2

/-- Project a ring-LPN instance (`ℤ_{2^λ}` or even `ℤ_q`) modulo 2 to an `𝔽₂`-LPN instance
with halved noise (`LWYY24` Theorem 3). Note that projecting regular `ℤ_{2^λ}` noise modulo 2
produces an `𝔽₂` vector of conservative weight `⌊(2^{λ-1}/(2^λ-1)) t⌋` (exact/Bernoulli over `𝔽₂`). -/
def halveRingToF2 (p : LPNParams) : LPNParams :=
  let newNoise : LPNNoiseModel :=
    match p.noise with
    | .bernoulli tau => .bernoulli (p.modulus.ringHalvingFactor * tau)
    | .exactWeight _ => .exactWeight p.effectiveWeightRing
    | .regularWeight _ => .exactWeight p.effectiveWeightRing
  { n := p.n
  , m := p.m
  , modulus := .f2
  , noise := newNoise
  , form := p.form
  , tag := if p.tag.isEmpty then "ring_halved_f2" else p.tag ++ "_mod2" }

/-- Canonical ring / composite-modulus projection onto the smallest prime factor `𝔽_{p_min}`
(generalizing `LWYY24` Theorem 3 from `ℤ_{2^λ} → 𝔽₂` to arbitrary composite `ℤ_q → 𝔽_{p_min}`):
- `.f2`: unchanged.
- `.pow2Ring bits` (`bits ≥ 2`): returns `p.halveRingToF2` (mod-2 projection with `ratFloor` weight).
- `.generalMod q` (`q ≥ 2`): if prime (`isPrimeNat q`), normalizes to `.f2` / `.primeField q`;
  otherwise projects onto `.primeField pMin` (or `.f2` if `pMin = 2`) with noise-retention factor
  `(q - q / pMin) / (q - 1)` (or conservative `1 / 2` if `pMin` is the large-composite fallback).
- `.primeField q` (`q ≥ 2`): if prime, unchanged (normalizing `q = 2` to `.f2`); if composite
  (e.g. mislabeled `.primeField (2^64)`), projects identically to `.generalMod q` so a composite
  modulus can NEVER bypass ring projection! -/
def projectModToPrimeFactor (p : LPNParams) : LPNParams :=
  let projectWithFactor (pMin : Nat) (factor : Rat) : LPNParams :=
    let newMod : LPNModulus := if pMin == 2 then .f2 else .primeField pMin
    let newNoise : LPNNoiseModel :=
      match p.noise with
      | .bernoulli tau => .bernoulli (factor * tau)
      | .exactWeight t => .exactWeight (Interval.ratFloor (factor * (t : Rat))).toNat
      | .regularWeight t => .exactWeight (Interval.ratFloor (factor * (t : Rat))).toNat
    { n := p.n
    , m := p.m
    , modulus := newMod
    , noise := newNoise
    , form := p.form
    , tag := if p.tag.isEmpty then s!"proj_mod{pMin}" else s!"{p.tag}_mod{pMin}" }
  match p.modulus with
  | .f2 => p
  | .pow2Ring bits =>
    if bits == 1 then { p with modulus := .f2 }
    else if bits ≥ 2 then p.halveRingToF2
    else p
  | .generalMod q =>
    if q < 2 then p
    else if q == 2 then { p with modulus := .f2 }
    else
      let pMin := smallestPrimeFactor q
      if pMin == q then { p with modulus := .primeField q }
      else
        let factor : Rat :=
          if pMin ≥ 2 && q % pMin == 0 then
            ((q - q / pMin : Nat) : Rat) / ((q - 1 : Nat) : Rat)
          else 1 / 2
        projectWithFactor pMin factor
  | .primeField q =>
    if q < 2 then p
    else if q == 2 then { p with modulus := .f2 }
    else
      let pMin := smallestPrimeFactor q
      if pMin == q then p
      else
        let factor : Rat :=
          if pMin ≥ 2 && q % pMin == 0 then
            ((q - q / pMin : Nat) : Rat) / ((q - 1 : Nat) : Rat)
          else 1 / 2
        projectWithFactor pMin factor

/-- Canonical effective parameters used by ALL kernel certifiers and their `*Real` specs:
always projects power-of-two rings (`ℤ_{2^λ}`) and composite moduli (`ℤ_q` or composite
`.primeField q`) onto `𝔽_{p_min}` prior to security certification. -/
def effectiveCertParams (p : LPNParams) : LPNParams := p.projectModToPrimeFactor

/-- Effective code dimension after regular `𝔽₂` parity elimination (`2023/1568` §3.2, `LWYY24` §5.1):
for regular `𝔽₂` instances, the `t` block-parity equations reduce effective dimension from `n` to
`n - t` (giving `0` whenever `t ≥ n`, reflecting polynomial-time linear-algebraic solvability!). -/
def regularElimDim (p : LPNParams) : Nat :=
  if p.isRegular && p.isBinary then
    let t := p.expectedWeight
    if t < p.n then p.n - t else 0
  else p.n

end LPNParams

/-! #### Named Standard LPN & Syndrome Decoding Presets -/

namespace LPNPresets

/-- Classic HB / cryptographic LPN (`n = 512`, unlimited `m`, `τ = 1/8`, `𝔽₂`, ~80-bit BKW benchmark from `BV16`). -/
def LPN_512_1_8 : LPNParams :=
  { n := 512, m := 0, modulus := .f2, noise := .bernoulli (1 / 8), form := .primal, tag := "LPN_512_1_8" }

/-- Classic cryptographic LPN (`n = 592`, unlimited `m`, `τ = 1/8`, `𝔽₂`, ~88-bit BKW benchmark from `BV16`). -/
def LPN_592_1_8 : LPNParams :=
  { n := 592, m := 0, modulus := .f2, noise := .bernoulli (1 / 8), form := .primal, tag := "LPN_592_1_8" }

/-- Classic cryptographic LPN (`n = 768`, unlimited `m`, `τ = 1/4`, `𝔽₂`, ~128-bit BKW security). -/
def LPN_768_1_4 : LPNParams :=
  { n := 768, m := 0, modulus := .f2, noise := .bernoulli (1 / 4), form := .primal, tag := "LPN_768_1_4" }

/-- Classic cryptographic LPN (`n = 1024`, unlimited `m`, `τ = 1/4`, `𝔽₂`, ~150+ bit security). -/
def LPN_1024_1_4 : LPNParams :=
  { n := 1024, m := 0, modulus := .f2, noise := .bernoulli (1 / 4), form := .primal, tag := "LPN_1024_1_4" }

/-- Ferret Silent-OT (`CCS '20`, `2020/924` Table 2, main iteration): `N = 10805248, k = 589760, t = 1319`, regular, `𝔽₂`. -/
def Ferret_128_Reg : LPNParams :=
  { n := 589760, m := 10805248, modulus := .f2, noise := .regularWeight 1319, form := .dual, tag := "Ferret_128_Reg" }

/-- 128-bit Rate-1/2 Dual-LPN PCG (`N = 2^20, k = 2^19 = 524288, t = 128`, exact, `𝔽₂`, dual). -/
def PCG_F2_128_Exact : LPNParams :=
  { n := 524288, m := 1048576, modulus := .f2, noise := .exactWeight 128, form := .dual, tag := "PCG_F2_128_Exact" }

/-- 128-bit Rate-1/2 Dual-LPN PCG (`N = 2^20, k = 2^19 = 524288, t = 128`, regular, `𝔽₂`, dual). -/
def PCG_F2_128_Regular : LPNParams :=
  { n := 524288, m := 1048576, modulus := .f2, noise := .regularWeight 128, form := .dual, tag := "PCG_F2_128_Regular" }

/-- `LWYY24` (`2022/712`) Ring-LPN over `ℤ_{2^64}` (`N = 2^20, k = 524288, t = 128`, regular, dual):
showcases the dramatic `LWYY24` mod-2 ring-halving attack (~60-bit security drop vs `𝔽₂` / `𝔽_{2^128}`)! -/
def LWYY24_Z2_64_Reg : LPNParams :=
  { n := 524288, m := 1048576, modulus := .pow2Ring 64, noise := .regularWeight 128, form := .dual, tag := "LWYY24_Z2_64_Reg" }

/-- `LWYY24` (`2022/712`) Field-LPN over a 128-bit prime field `𝔽_p` (`p = 2^128 - 159`,
`N = 2^20, k = 524288, t = 128`, regular, dual — full 128-bit+ security without ring halving). -/
def LWYY24_F128_Reg : LPNParams :=
  { n := 524288, m := 1048576, modulus := .primeField (2 ^ 128 - 159),
    noise := .regularWeight 128, form := .dual, tag := "LWYY24_F128_Reg" }

/-- `LWYY24` (`2022/712` Table 2) Dual-LPN over `ℤ_{2^128}` (`N = 2^20, k = 3·2^18 = 786432, t = 31`, exact, dual):
reproduces Table 2's 39-bit drop (`112b` over `𝔽_{2^128}` down to `73b` over `ℤ_{2^128}`)! -/
def LWYY24_Table2_Z2_128 : LPNParams :=
  { n := 786432, m := 1048576, modulus := .pow2Ring 128, noise := .exactWeight 31, form := .dual, tag := "LWYY24_Table2_Z2_128" }

/-- Classic McEliece 348864 (NIST PQC Round 4, Category 1): `N = 3488, k = 2720, t = 64`, exact, `𝔽₂`, dual. -/
def McEliece348864 : LPNParams :=
  { n := 2720, m := 3488, modulus := .f2, noise := .exactWeight 64, form := .dual, tag := "McEliece348864" }

/-- Classic McEliece 460896 (NIST PQC Round 4, Category 3): `N = 4608, k = 3360, t = 96`, exact, `𝔽₂`, dual. -/
def McEliece460896 : LPNParams :=
  { n := 3360, m := 4608, modulus := .f2, noise := .exactWeight 96, form := .dual, tag := "McEliece460896" }

/-- BIKE Level-1 Message Security (NIST PQC Round 4): `N = 24646, k = 12323, t = 134`, exact, `𝔽₂`, dual. -/
def BIKE_L1_Msg : LPNParams :=
  { n := 12323, m := 24646, modulus := .f2, noise := .exactWeight 134, form := .dual, tag := "BIKE_L1_Msg" }

/-- HQC-128 (NIST PQC Selected Standard, Category 1): `N = 35338, k = 17669, t = 132`, exact, `𝔽₂`, dual. -/
def HQC_128 : LPNParams :=
  { n := 17669, m := 35338, modulus := .f2, noise := .exactWeight 132, form := .dual, tag := "HQC_128" }

end LPNPresets

/-- Ordered registry of all standard LPN & Syndrome Decoding presets. -/
def allPresets : List (String × LPNParams) :=
  [ ("LPN_512_1_8", LPNPresets.LPN_512_1_8)
  , ("LPN_592_1_8", LPNPresets.LPN_592_1_8)
  , ("LPN_768_1_4", LPNPresets.LPN_768_1_4)
  , ("LPN_1024_1_4", LPNPresets.LPN_1024_1_4)
  , ("Ferret_128_Reg", LPNPresets.Ferret_128_Reg)
  , ("PCG_F2_128_Exact", LPNPresets.PCG_F2_128_Exact)
  , ("PCG_F2_128_Regular", LPNPresets.PCG_F2_128_Regular)
  , ("LWYY24_Z2_64_Reg", LPNPresets.LWYY24_Z2_64_Reg)
  , ("LWYY24_F128_Reg", LPNPresets.LWYY24_F128_Reg)
  , ("LWYY24_Table2_Z2_128", LPNPresets.LWYY24_Table2_Z2_128)
  , ("McEliece348864", LPNPresets.McEliece348864)
  , ("McEliece460896", LPNPresets.McEliece460896)
  , ("BIKE_L1_Msg", LPNPresets.BIKE_L1_Msg)
  , ("HQC_128", LPNPresets.HQC_128)
  ]

/-- Lookup a named LPN / Syndrome Decoding preset (case-insensitive). -/
def lookupPreset (name : String) : Option LPNParams :=
  let key := name.toLower
  (allPresets.find? fun (k, _) => k.toLower == key).map Prod.snd

/-! ### 2. Certified Pure-`Rat` Combinatorial/Entropy Primitives & Fast `Float` Search Helpers -/

/-- Certified outward-rounded pure-`Rat` `Interval` enclosure of the binary entropy function
`H₂(x) = -x log₂(x) - (1 - x) log₂(1 - x)` for `x ∈ [0, 1]`. -/
def binaryEntropyInterval (x : Rat) (prec : Nat := defaultPrec) : Interval :=
  if x ≤ 0 || x ≥ 1 then Interval.point 0
  else
    let t1 := Interval.scaleNonneg x (Interval.neg (Interval.log2 (Interval.point x) prec))
    let t2 := Interval.scaleNonneg (1 - x) (Interval.neg (Interval.log2 (Interval.point (1 - x)) prec))
    let raw := (Interval.add t1 t2).roundOut prec
    ⟨max 0 raw.lo, min 1 raw.hi⟩

/-- Certified O(1) Robbins–Stirling pure-`Rat` `Interval` enclosure of `ln(n!)` for ALL `n : Nat`:
- For `n ≤ 1`: exact `[0, 0]`.
- For `n ≥ 2`: uses Robbins' (1955) non-asymptotic bounds proved over `ℝ` in `LPNTheory.lean`:
  `(n + 1/2) ln n - n + (1/2) ln(2π) ≤ ln(n!) ≤ (n + 1/2) ln n - n + (1/2) ln(2π) + 1 / (12 n)`.
Evaluates in O(1) time even for `n = 10^8` inside Lean's kernel (`decide +kernel`)! -/
def logFactInterval (n : Nat) (prec : Nat := defaultPrec) : Interval :=
  if n ≤ 1 then Interval.point 0
  else
    let effPrec := prec + Nat.log2 n + 4
    let logN := Interval.logRat (n : Rat) effPrec
    let halfLog2Pi := Interval.scaleNonneg (1 / 2)
      (Interval.log (Interval.mulRound (Interval.ofNat 2) Interval.pi effPrec) effPrec)
    let nPlusHalf : Rat := (n : Rat) + 1 / 2
    let base := Interval.add
      (Interval.sub (Interval.scaleNonneg nPlusHalf logN) (Interval.ofNat n))
      halfLog2Pi
    let rem : Interval := ⟨0, 1 / ((12 * n : Nat) : Rat)⟩
    let res := (Interval.add base rem).roundOut prec
    ⟨max 0 res.lo, max 0 res.hi⟩

/-- Certified O(1) pure-`Rat` `Interval` enclosure of `log₂ C(n, k)` for `k ≤ n` via
`logFactInterval`: `(ln(n!) - ln(k!) - ln((n - k)!)) / ln 2`, clamped to `≥ 0`.
Soundness (`log2BinomInterval_contains`) is formally proved over `ℝ` in `LPNTheory.lean`! -/
def log2BinomInterval (n k : Nat) (prec : Nat := defaultPrec) : Interval :=
  if k == 0 || k ≥ n then Interval.point 0
  else
    let num := Interval.sub (logFactInterval n prec)
      (Interval.add (logFactInterval k prec) (logFactInterval (n - k) prec))
    let q := Interval.divPos num Interval.ln2 prec
    ⟨max 0 q.lo, max 0 q.hi⟩

/-- Exact per-coordinate bias `δ = 1 - (q / (q - 1)) · τ` of a uniform-nonzero noise coordinate
of rate `τ` over a ring/field of cardinality `q ≥ 2` (specializes to `1 - 2τ` over `𝔽₂`). -/
def lpnBiasRat (q : Nat) (tau : Rat) : Rat :=
  if q < 2 then 0
  else
    let raw := 1 - ((q : Rat) / ((q - 1 : Nat) : Rat)) * tau
    if raw ≥ 0 then raw else -raw

/-- Certified enclosure of the multi-solution factor `log₂ S = max(0, H_noise - (N - k) log₂ q)`
on an already-projected `pEff` (`m = N > n`). -/
def multiSolLog2IntervalEff (pEff : LPNParams) (effT : Nat) (prec : Nat := defaultPrec) : Interval :=
  if pEff.m ≤ pEff.n || effT == 0 || effT > pEff.m then Interval.point 0
  else
    let log2Q := pEff.modulus.log2ModulusInterval prec
    let log2Qm1 := pEff.modulus.log2NonzeroInterval prec
    let hNoise : Interval :=
      if pEff.isRegular then
        let b := pEff.m / effT
        if b ≤ 1 then Interval.scaleNonneg (effT : Rat) log2Qm1
        else
          Interval.add
            (Interval.scaleNonneg (effT : Rat) (Interval.log2 (Interval.ofNat b) prec))
            (Interval.scaleNonneg (effT : Rat) log2Qm1)
      else
        Interval.add (log2BinomInterval pEff.m effT prec) (Interval.scaleNonneg (effT : Rat) log2Qm1)
    let synBits := Interval.scaleNonneg ((pEff.m - pEff.n : Nat) : Rat) log2Q
    let diff := (Interval.sub hNoise synBits).roundOut prec
    ⟨max 0 diff.lo, max 0 diff.hi⟩

/-- Certified enclosure of the multi-solution factor `log₂ S = max(0, H_noise - (N - k) log₂ q)`
for a finite-sample LPN / Syndrome Decoding instance (`m = N > n`), canonically evaluated on the
ring- or composite-projected instance `p.effectiveCertParams`. -/
def multiSolLog2Interval (p : LPNParams) (effT : Nat) (prec : Nat := defaultPrec) : Interval :=
  multiSolLog2IntervalEff p.effectiveCertParams effT prec

/-! #### Fast `Float` Search Helpers (Search-Only; Never Used in `certify*`!) -/

def flLn2 : Float := 0.6931471805599453
def flPi : Float := 3.141592653589793

def flLog2 (x : Float) : Float :=
  if x ≤ 0.0 then -1e30 else Float.log x / flLn2

def flLog2Add (a b : Float) : Float :=
  if a < -1e20 then b
  else if b < -1e20 then a
  else
    let hi := max a b
    let lo := min a b
    let diff := hi - lo
    if diff > 60.0 then hi else hi + flLog2 (1.0 + Float.exp (-diff * flLn2))

def flBinaryEntropy (x : Float) : Float :=
  if x ≤ 0.0 || x ≥ 1.0 then 0.0
  else -(x * flLog2 x + (1.0 - x) * flLog2 (1.0 - x))

def ratToFloat (r : Rat) : Float :=
  let sgn : Float := if r.num < 0 then -1.0 else 1.0
  let numAbs : Nat := r.num.natAbs
  let denNat : Nat := r.den
  if numAbs == 0 then 0.0
  else
    let nBits := Nat.log2 numAbs
    let dBits := Nat.log2 denNat
    if nBits < 52 && dBits < 52 then
      sgn * (Float.ofNat numAbs / Float.ofNat denNat)
    else
      let shift := max nBits dBits - 50
      let nSc := numAbs >>> shift
      let dSc := max 1 (denNat >>> shift)
      sgn * (Float.ofNat nSc / Float.ofNat dSc)

/-- Fast `Float` Stirling approximation of `ln(n!)` accurate to `< 10^{-6}` for all `n`. -/
def flLogFact (n : Nat) : Float :=
  if n ≤ 1 then 0.0
  else if n ≤ 20 then
    Id.run do
      let mut s := 0.0
      for i in [2:n + 1] do
        s := s + Float.log (Float.ofNat i)
      return s
  else
    let x := Float.ofNat n
    (x + 0.5) * Float.log x - x + 0.5 * Float.log (2.0 * flPi) + 1.0 / (12.0 * x)

/-- Fast `Float` `log₂ C(n, k)` (`-1e30` if `k > n`). -/
def flLog2Binom (n k : Nat) : Float :=
  if k > n then -1e30
  else if k == 0 || k == n then 0.0
  else max 0.0 ((flLogFact n - flLogFact k - flLogFact (n - k)) / flLn2)

def flLog2Modulus (mod : LPNModulus) : Float :=
  match mod with
  | .f2 => 1.0
  | .pow2Ring bits => Float.ofNat bits
  | .primeField p =>
    if p ≤ 1 then 0.0
    else if p < 2 ^ 52 then flLog2 (Float.ofNat p)
    else
      let k := Nat.log2 p
      Float.ofNat k + flLog2 (Float.ofNat (p >>> (k - 40)) / Float.ofNat (2 ^ 40))
  | .generalMod q =>
    if q ≤ 1 then 0.0
    else if q < 2 ^ 52 then flLog2 (Float.ofNat q)
    else
      let k := Nat.log2 q
      Float.ofNat k + flLog2 (Float.ofNat (q >>> (k - 40)) / Float.ofNat (2 ^ 40))

def flLog2Nonzero (mod : LPNModulus) : Float :=
  if mod.modulusSize ≤ 2 then 0.0
  else if mod.modulusSize < 2 ^ 52 then flLog2 (Float.ofNat (mod.modulusSize - 1))
  else flLog2Modulus mod

/-- Fast `Float` inverse binary entropy `H₂⁻¹(y) ∈ [0, 1/2]` for `y ∈ [0, 1]`. -/
def flInvBinaryEntropy (y : Float) : Float :=
  if y ≤ 0.0 then 0.0
  else if y ≥ 1.0 then 0.5
  else
    let rec bisect (lo hi : Float) : Nat → Float
      | 0 => 0.5 * (lo + hi)
      | rem + 1 =>
        let mid := 0.5 * (lo + hi)
        if flBinaryEntropy mid < y then bisect mid hi rem
        else bisect lo mid rem
    bisect 0.0 0.5 48

/-- Fast `Float` multi-solution factor `log₂ S`. -/
def flMultiSolLog2 (p : LPNParams) (effT : Nat) : Float :=
  if p.m ≤ p.n || effT == 0 || effT > p.m then 0.0
  else
    let lq := flLog2Modulus p.modulus
    let lqm1 := flLog2Nonzero p.modulus
    let hNoise :=
      if p.isRegular then
        let b := max 1 (p.m / effT)
        Float.ofNat effT * (flLog2 (Float.ofNat b) + lqm1)
      else
        flLog2Binom p.m effT + Float.ofNat effT * lqm1
    max 0.0 (hNoise - Float.ofNat (p.m - p.n) * lq)

/-- Fast `Float` M4RI / Strassen Gaussian elimination cost in `log₂` field ops (`LWYY24` §C.4):
`r · r_tot · N / max(1, log₂ r)` where `r = N - k - ℓ`. -/
def flGaussElimLog2 (rows totRows cols : Nat) : Float :=
  if rows == 0 || totRows == 0 || cols == 0 then 0.0
  else
    let lr := flLog2 (Float.ofNat rows)
    let logDiv := if lr > 1.0 then flLog2 lr else 0.0
    lr + flLog2 (Float.ofNat totRows) + flLog2 (Float.ofNat cols) - logDiv

/-- Certified pure-`Rat` `Interval` enclosure of M4RI Gaussian elimination cost `log₂(r · r_tot · N / max(1, log₂ r))`. -/
def gaussElimLog2Interval (rows totRows cols : Nat) (prec : Nat := defaultPrec) : Interval :=
  if rows == 0 || totRows == 0 || cols == 0 then Interval.point 0
  else
    let lRows := Interval.log2 (Interval.ofNat rows) prec
    let lTot := Interval.log2 (Interval.ofNat totRows) prec
    let lCols := Interval.log2 (Interval.ofNat cols) prec
    let lDiv := if lRows.lo > 1 then Interval.log2 lRows prec else Interval.point 0
    let res := (Interval.sub (Interval.add (Interval.add lRows lTot) lCols) lDiv).roundOut prec
    ⟨max 0 res.lo, max 0 res.hi⟩

/-- Certified pure-`Rat` `Interval` enclosure of Strassen matrix inversion cost `2.8 · log₂(d)`. -/
def strassenLog2Interval (d : Nat) (prec : Nat := defaultPrec) : Interval :=
  if d ≤ 1 then Interval.point 0
  else (Interval.scaleNonneg (14 / 5) (Interval.log2 (Interval.ofNat d) prec)).roundOut prec

/-! ### 3. Concrete Classical & Quantum Attack Suite -/

/-- Unified output of a single concrete LPN / Syndrome Decoding attack estimator. -/
structure LPNAttackResult where
  /-- Attack tag (e.g., `"gauss"`, `"pooled_gauss"`, `"lpn_bkw"`, `"prange"`, `"stern_dumer"`,
  `"bjmm"`, `"both_may"`, `"reg_isd"`, `"alg_rsd"`, `"sd2"`, `"dual3"`, `"ring_halving"`,
  `"lwe_lattice"`, `"qprange"`, `"qwalk_isd"`, `"qsieve_isd"`, `"qbkw_lpn"`, `"qsd2"`). -/
  name : String
  /-- Whether a valid finite attack parameterization was found. -/
  found : Bool
  /-- Certified base-2 logarithm of total operations (`log₂ rop`). -/
  ropLog2 : Interval
  /-- Certified base-2 logarithm of memory / qubits (`log₂ mem`), if nontrivial. -/
  memLog2 : Option Interval := none
  /-- Certified base-2 logarithm of required LPN samples / queries (`log₂ samples`). -/
  samplesLog2 : Option Interval := none
  /-- Whether this is a quantum attack estimate. -/
  quantum : Bool := false
  /-- Human-readable witness parameters. -/
  details : String := ""
  deriving Repr

/-- Unified top-level report across all evaluated LPN / Syndrome Decoding attacks. -/
structure LPNEstimateSummary where
  params : LPNParams
  mode : String
  quantumMode : Bool := false
  attacks : List LPNAttackResult
  bestAttack : String
  bestRopLog2 : Option Interval
  deriving Repr

def failAttack (name : String) (quantum : Bool := false) (reason : String := "inapplicable") :
    LPNAttackResult :=
  { name, found := false, ropLog2 := Interval.point 0, quantum, details := reason }

def pickBestAttack (attacks : List LPNAttackResult) : (String × Option Interval) :=
  attacks.foldl (fun (bn, bi) a =>
    if !a.found then (bn, bi)
    else match bi with
      | none => (a.name, some a.ropLog2)
      | some cur => if a.ropLog2.mid < cur.mid then (a.name, some a.ropLog2) else (bn, some cur)
  ) ("none", none)

/-! #### 3.1 Plain Gaussian Elimination (`estimateGauss`) -/

/-- **Plain Gaussian Elimination (`gauss`)**:
Draws `k` error-free coordinates and inverts the resulting `k × k` (or `(N-k) × (N-k)`) system
using Strassen (`ω = 2.8`), matching `LWYY24` §B.1 and `EKM17`. -/
def estimateGauss (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  if p.n == 0 || p.modulus.modulusSize < 2 then failAttack "gauss"
  else
    match p.effectiveN with
    | none =>
      let tau := p.noiseRate
      if tau ≤ 0 || tau ≥ 1 then failAttack "gauss" false "invalid noise rate"
      else
        let invProb := Interval.scaleNonneg (p.n : Rat)
          (Interval.neg (Interval.log2 (Interval.point (1 - tau)) prec))
        let la := strassenLog2Interval p.n prec
        let rop := (Interval.add invProb la).roundOut prec
        let samps := (Interval.add invProb (Interval.log2 (Interval.ofNat p.n) prec)).roundOut prec
        { name := "gauss", found := true, ropLog2 := rop, samplesLog2 := some samps
        , details := s!"k={p.n}, τ={Interval.formatRat tau 4}, invP=2^{Interval.formatRat invProb.mid 1}" }
    | some bigN =>
      if bigN ≤ p.n then failAttack "gauss" false "N ≤ k"
      else
        let t := p.expectedWeight
        let dInv := min p.n (bigN - p.n)
        let la := strassenLog2Interval dInv prec
        let logS := multiSolLog2Interval p t prec
        if t == 0 then
          { name := "gauss", found := true, ropLog2 := la, details := "t=0 (linear)" }
        else if t > bigN - p.n then
          failAttack "gauss" false "t > N - k"
        else
          let invProb := Interval.sub (Interval.sub (log2BinomInterval bigN t prec)
            (log2BinomInterval (bigN - p.n) t prec)) logS
          let invProbPos : Interval := ⟨max 0 invProb.lo, max 0 invProb.hi⟩
          let rop := (Interval.add invProbPos la).roundOut prec
          { name := "gauss", found := true, ropLog2 := rop
          , samplesLog2 := some (Interval.log2 (Interval.ofNat bigN) prec)
          , details := s!"N={bigN}, k={p.n}, t={t}, invP=2^{Interval.formatRat invProbPos.mid 1}" }

/-! #### 3.2 Pooled / Well-Pooled Gauss (`estimatePooledGauss`, `EKM17`) -/

/-- **Pooled / Well-Pooled Gauss (`pooled_gauss`, Esser–Kübler–May CRYPTO '17 `2017/780`)**:
Maintains a pool of `m_pool` samples and pivots a single column per iteration (amortized
`O(d² / log₂ d)` rank-1 update instead of `d^{2.8}` full inversion). For unlimited Bernoulli
LPN, optimizes pool size `m_pool` and favorable pool weight `t_pool < τ · m_pool`. -/
def estimatePooledGauss (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  if p.n == 0 || p.modulus.modulusSize < 2 then failAttack "pooled_gauss"
  else
    match p.effectiveN with
    | none =>
      let tau := p.noiseRate
      if tau ≤ 0 || tau ≥ 1 then failAttack "pooled_gauss" false "invalid noise rate"
      else
        -- Well-Pooled Gauss on unlimited Bernoulli LPN (`EKM17` §3): pool size `M ≈ k^2 / log₂ k`,
        -- amortized pivot cost `k^2 / log₂ k`, iteration cost `(1 - τ)^{-k}`.
        let invProb := Interval.scaleNonneg (p.n : Rat)
          (Interval.neg (Interval.log2 (Interval.point (1 - tau)) prec))
        let logK := Interval.log2 (Interval.ofNat p.n) prec
        let logLogK := if logK.lo > 1 then Interval.log2 logK prec else Interval.point 0
        let pivotCost := (Interval.sub (Interval.scaleNonneg 2 logK) logLogK).roundOut prec
        let pivotPos : Interval := ⟨max 0 pivotCost.lo, max 0 pivotCost.hi⟩
        let rop := (Interval.add invProb pivotPos).roundOut prec
        let poolLog2 := (Interval.add (Interval.scaleNonneg 2 logK) logLogK).roundOut prec
        { name := "pooled_gauss", found := true, ropLog2 := rop
        , memLog2 := some poolLog2, samplesLog2 := some poolLog2
        , details := s!"k={p.n}, τ={Interval.formatRat tau 4}, pool≈2^{Interval.formatRat poolLog2.mid 1}" }
    | some bigN =>
      if bigN ≤ p.n then failAttack "pooled_gauss" false "N ≤ k"
      else
        let t := p.expectedWeight
        let dInv := min p.n (bigN - p.n)
        let logD := Interval.log2 (Interval.ofNat dInv) prec
        let logLogD := if logD.lo > 1 then Interval.log2 logD prec else Interval.point 0
        let pivotCost := (Interval.sub (Interval.scaleNonneg 2 logD) logLogD).roundOut prec
        let pivotPos : Interval := ⟨max 0 pivotCost.lo, max 0 pivotCost.hi⟩
        let logS := multiSolLog2Interval p t prec
        if t == 0 then
          { name := "pooled_gauss", found := true, ropLog2 := pivotPos, details := "t=0 (linear)" }
        else if t > bigN - p.n then
          failAttack "pooled_gauss" false "t > N - k"
        else
          let invProb := Interval.sub (Interval.sub (log2BinomInterval bigN t prec)
            (log2BinomInterval (bigN - p.n) t prec)) logS
          let invProbPos : Interval := ⟨max 0 invProb.lo, max 0 invProb.hi⟩
          let rop := (Interval.add invProbPos pivotPos).roundOut prec
          { name := "pooled_gauss", found := true, ropLog2 := rop
          , samplesLog2 := some (Interval.log2 (Interval.ofNat bigN) prec)
          , details := s!"N={bigN}, k={p.n}, t={t}, invP=2^{Interval.formatRat invProbPos.mid 1}" }

/-! #### 3.3 LPN-BKW & Bogos–Vaudenay Covering-Code BKW (`estimateLPNBKW`, `BV16`) -/

/-- **LPN-BKW / LF1 / LF2 / Covering-Code BKW (`lpn_bkw`, `BKW00`, `LF06`, `BV16` `2016/288`)**:
Optimizes number of reduction steps `a`, block width `b`, and optional covering-code radius `ρ`
for the final FWHT block. Handles unlimited samples (`m = 0`), finite samples (`m > 0`) with
direct or Lyubashevsky sample amplification (`Lyu05`), and arbitrary field/ring size `|R|`. -/
def estimateLPNBKW (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  let q := p.modulus.modulusSize
  let tau := p.noiseRate
  if p.n == 0 || q < 2 || tau ≤ 0 then failAttack "lpn_bkw"
  else
    let delta := lpnBiasRat q tau
    if delta ≤ 0 || delta ≥ 1 then failAttack "lpn_bkw" false "degenerate bias"
    else
      let log2Q := flLog2Modulus p.modulus
      let log2NegDelta := -flLog2 (ratToFloat delta)
      if log2NegDelta ≤ 0.0 then failAttack "lpn_bkw" false "zero bias decay"
      else
        let nF := Float.ofNat p.n
        let hasFiniteM := p.m > 0
        let log2M := if hasFiniteM then flLog2 (Float.ofNat p.m) else 1e9
        -- Search over `(a, b, rhoIdx)` where `a` = BKW steps (`1..20`), `b` = block width,
        -- and `rhoIdx ∈ {0..10}` represents covering-code relative radius `ρ = rhoIdx * 0.02` (for `𝔽₂`).
        let bestOpt : Option (Float × Nat × Nat × Nat × Nat × Nat) := Id.run do
          let mut best : Option (Float × Nat × Nat × Nat × Nat × Nat) := none
          for a in [1:22] do
            let pow2a := Float.ofNat (2 ^ a)
            -- Sample count after `a` steps: `M_base = 8 * n * δ^{-2^{a+1}}`
            let log2MBase := flLog2 (8.0 * nF) + 2.0 * pow2a * log2NegDelta
            if log2MBase > 5000.0 then continue
            let bMin := max 1 ((p.n + a) / (a + 1))
            -- Try `b` near `n / (a + 1)` and slightly larger (for covering-code tradeoff)
            let bCands : List Nat := [bMin, min p.n (bMin + max 1 (bMin / 10)), min p.n ((p.n + a - 1) / a)]
            for b in bCands do
              let remBits := if p.n > a * b then p.n - a * b else 0
              let maxRho := if p.isBinary && remBits > 8 then 12 else 0
              for rhoIdx in [0:maxRho + 1] do
                let rho := Float.ofNat rhoIdx * 0.02
                -- Covering code on last `remBits` coordinates shrinks FWHT dim to `remBits * (1 - H₂(ρ))`
                -- at the cost of multiplying bias by `(1 - 2ρ)`.
                let fwhtDim :=
                  if rhoIdx == 0 then remBits
                  else
                    let f := Float.ofNat remBits * max 0.0 (1.0 - flBinaryEntropy rho)
                    f.ceil.toUInt64.toNat
                let ccBiasPen :=
                  if rhoIdx == 0 then 0.0
                  else -2.0 * flLog2 (max 1e-9 (1.0 - 2.0 * rho))
                let log2Need := log2MBase + ccBiasPen
                -- If finite `m`, check whether Lyubashevsky amplification `k_amp` is required
                let (ampK, log2ExtraDecay) :=
                  if !hasFiniteM then (1, 0.0)
                  else
                    let log2Table := Float.ofNat b * log2Q
                    let maxSamps := max log2Need (flLog2 (Float.ofNat a) + log2Table)
                    if maxSamps ≤ log2M then (1, 0.0)
                    else
                      -- Choose smallest `k_amp ≥ 2` such that `log₂ C(m, k_amp) ≥ maxSamps`
                      let kEst := max 2 (Float.ceil (maxSamps / max 1.0 (log2M - 2.0))).toUInt64.toNat
                      if kEst > 32 then (0, 1e30)
                      else (kEst, Float.ofNat (kEst - 1) * 2.0 * pow2a * log2NegDelta)
                if ampK == 0 then continue
                let log2Samps := log2Need + log2ExtraDecay
                -- LF2 table cost: `a * (q^b + M_samps) * (n / b)`
                let log2Table := Float.ofNat b * log2Q
                let log2Red := flLog2 (Float.ofNat a) + flLog2Add log2Table log2Samps
                -- FWHT solving cost: `max(1, fwhtDim) * q^{fwhtDim} + M_samps`
                let log2Fwht :=
                  if fwhtDim == 0 then log2Samps
                  else flLog2Add (flLog2 (Float.ofNat fwhtDim) + Float.ofNat fwhtDim * log2Q) log2Samps
                let rop := flLog2Add log2Red log2Fwht
                match best with
                | none => best := some (rop, a, b, fwhtDim, rhoIdx, ampK)
                | some (cur, _, _, _, _, _) =>
                  if rop < cur then best := some (rop, a, b, fwhtDim, rhoIdx, ampK)
          return best
        match bestOpt with
        | none => failAttack "lpn_bkw" false "exceeds sample/time budget"
        | some (_, a, b, fwhtDim, rhoIdx, ampK) =>
          -- Search-Then-Certify witness in pure `Rat` `Interval`!
          let log2QI := p.modulus.log2ModulusInterval prec
          let negLog2DeltaI := Interval.neg (Interval.log2 (Interval.point delta) prec)
          let pow2a1 : Nat := 2 ^ (a + 1) * ampK
          let ccPenI : Interval :=
            if rhoIdx == 0 then Interval.point 0
            else
              let rhoR : Rat := (rhoIdx : Rat) / 50
              let fac : Rat := 1 - 2 * rhoR
              if fac ≤ 0 then Interval.point 0
              else Interval.scaleNonneg 2 (Interval.neg (Interval.log2 (Interval.point fac) prec))
          let log2SampsI := (Interval.add
            (Interval.add (Interval.log2 (Interval.ofNat (8 * p.n)) prec)
              (Interval.scaleNonneg (pow2a1 : Rat) negLog2DeltaI))
            ccPenI).roundOut prec
          let log2TableI := (Interval.scaleNonneg (b : Rat) log2QI).roundOut prec
          let log2RedI := (Interval.add (Interval.log2 (Interval.ofNat a) prec)
            (RedCostModel.log2Add log2TableI log2SampsI prec)).roundOut prec
          let log2FwhtI :=
            if fwhtDim == 0 then log2SampsI
            else
              let fw := Interval.add (Interval.log2 (Interval.ofNat fwhtDim) prec)
                (Interval.scaleNonneg (fwhtDim : Rat) log2QI)
              RedCostModel.log2Add fw log2SampsI prec
          let ropI := RedCostModel.log2Add log2RedI log2FwhtI prec
          let memI := RedCostModel.log2Add log2TableI log2SampsI prec
          let variant := if rhoIdx > 0 then "CC-BKW" else if ampK > 1 then s!"Lyu-BKW(k={ampK})" else "LF2-BKW"
          { name := "lpn_bkw", found := true, ropLog2 := ropI
          , memLog2 := some memI, samplesLog2 := some log2SampsI
          , details := s!"{variant}: a={a}, b={b}, fwht={fwhtDim}, ρ={rhoIdx * 2}%" }

/-! #### 3.4 Prange ISD (`estimatePrange`, `Pra62`) -/

/-- **Prange Information Set Decoding (`prange`, `Pra62`, `CG90`, `LWYY24` §B.3)**:
Supports both finite `m = N > n` (exact hypergeometric `C(N, t) / (S · C(N - k, t))`) and
unlimited `m = 0` (`(1 - τ)^{-n}`), over `𝔽₂`, `𝔽_p`, and `ℤ_{2^λ}`. -/
def estimatePrange (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  if p.n == 0 || p.modulus.modulusSize < 2 then failAttack "prange"
  else
    match p.effectiveN with
    | none =>
      let tau := p.noiseRate
      if tau ≤ 0 || tau ≥ 1 then failAttack "prange" false "invalid noise rate"
      else
        let invProb := Interval.scaleNonneg (p.n : Rat)
          (Interval.neg (Interval.log2 (Interval.point (1 - tau)) prec))
        let la := gaussElimLog2Interval p.n p.n (2 * p.n) prec
        let rop := (Interval.add invProb la).roundOut prec
        { name := "prange", found := true, ropLog2 := rop
        , details := s!"unlimited m, k={p.n}, τ={Interval.formatRat tau 4}" }
    | some bigN =>
      if bigN ≤ p.n then failAttack "prange" false "N ≤ k"
      else
        let t := p.expectedWeight
        let r := bigN - p.n
        let la := gaussElimLog2Interval r r bigN prec
        if t == 0 then
          { name := "prange", found := true, ropLog2 := la, details := "t=0 (linear)" }
        else if t > r then failAttack "prange" false "t > N - k"
        else
          let logS := multiSolLog2Interval p t prec
          let invProb := Interval.sub
            (Interval.sub (log2BinomInterval bigN t prec) (log2BinomInterval r t prec)) logS
          let invProbPos : Interval := ⟨max 0 invProb.lo, max 0 invProb.hi⟩
          let rop := (Interval.add invProbPos la).roundOut prec
          { name := "prange", found := true, ropLog2 := rop
          , samplesLog2 := some (Interval.log2 (Interval.ofNat bigN) prec)
          , details := s!"N={bigN}, k={p.n}, t={t}, invP=2^{Interval.formatRat invProbPos.mid 1}" }

/-! #### 3.5 Stern / Dumer Birthday-Paradox ISD (`estimateSternDumer`, `Ste88`, `Dum91`, `Pet10`) -/

/-- **Stern / Dumer / Peters Birthday-Paradox ISD (`stern_dumer`, `LWYY24` Theorem 14 & §B.3)**:
Optimizes even weight split `p` and collision window `ℓ` over `𝔽₂` and `𝔽_q` (`Pet10`),
then certifies the winning `(p, ℓ)` witness via pure `Rat` `Interval` arithmetic. -/
def estimateSternDumer (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  match p.effectiveN with
  | none =>
    -- Unlimited Bernoulli: project to finite length `N > k / (1 - H₂(τ))` (unique decoding regime!)
    let tau := p.noiseRate
    if p.n == 0 || tau ≤ 0 || tau ≥ 1 then failAttack "stern_dumer"
    else
      let hTau := flBinaryEntropy (ratToFloat tau)
      let cap := flLog2Modulus p.modulus - hTau - ratToFloat tau * flLog2Nonzero p.modulus
      if cap ≤ 0.01 then failAttack "stern_dumer" false "noise above channel capacity"
      else
        let nUniq := max (2 * p.n) ((Float.ofNat p.n / cap).ceil.toUInt64.toNat + p.n / 4)
        let candNs : List Nat := [nUniq, nUniq + p.n, 2 * nUniq]
        let best := candNs.foldl (fun (acc : Option LPNAttackResult) (bigN : Nat) =>
          let t := max 1 (Interval.ratCeil (tau * (bigN : Rat))).toNat
          if t ≥ bigN - p.n then acc
          else
            let subP : LPNParams := { p with m := bigN, noise := .exactWeight t }
            let r := estimatePrange subP prec
            if !r.found then acc
            else match acc with
              | none => some r
              | some cur => if r.ropLog2.mid < cur.ropLog2.mid then some r else some cur
        ) none
        match best with
        | none => failAttack "stern_dumer" false "no valid finite projection"
        | some r => { r with name := "stern_dumer", details := "bernoulli-proj: " ++ r.details }
  | some bigN =>
    let t := p.expectedWeight
    if p.n == 0 || bigN ≤ p.n || t == 0 || t > bigN then failAttack "stern_dumer"
    else
      let r := bigN - p.n
      let log2Q := flLog2Modulus p.modulus
      let log2Qm1 := flLog2Nonzero p.modulus
      let logS := flMultiSolLog2 p t
      let logBinNt := flLog2Binom bigN t
      let pMax := min t (min p.n 40)
      let bestOpt : Option (Float × Nat × Nat) := Id.run do
        let mut best : Option (Float × Nat × Nat) := none
        let mut pw := 0
        while pw ≤ pMax do
          let halfP := pw / 2
          -- Optimal collision window `ℓ ≈ log_q L₀`
          let kHalf0 := p.n / 2
          let l0Base := flLog2Binom kHalf0 halfP + Float.ofNat halfP * log2Qm1
          let ellCenter := if log2Q > 0.0 then (l0Base / log2Q).floor.toUInt64.toNat else 0
          let ellMax := if r > (t - pw) then r - (t - pw) else 0
          let ellLo := if ellCenter > 12 then ellCenter - 12 else 0
          let ellHi := min ellMax (ellCenter + 16)
          let ellCands : List Nat :=
            if pw == 0 then [0]
            else (List.range (ellHi - ellLo + 1)).map (· + ellLo)
          for ell in ellCands do
            let kEff := p.n + ell
            let rEff := r - ell
            if halfP ≤ kEff / 2 && t - pw ≤ rEff then
              let kh1 := kEff / 2
              let kh2 := kEff - kh1
              let l0 := flLog2Binom kh1 halfP + Float.ofNat halfP * log2Qm1
              let logMerge := max 0.0 (2.0 * l0 - Float.ofNat ell * log2Q)
              let logP := min 0.0 (logS + flLog2Binom kh1 halfP + flLog2Binom kh2 halfP +
                flLog2Binom rEff (t - pw) - logBinNt)
              if logP > -1e10 then
                let logGauss := flGaussElimLog2 rEff r bigN
                let logWork := flLog2Add logGauss (flLog2 (Float.ofNat (2 * bigN)) + flLog2Add l0 logMerge)
                let rop := logWork - logP
                match best with
                | none => best := some (rop, pw, ell)
                | some (cur, _, _) => if rop < cur then best := some (rop, pw, ell)
          pw := pw + 2
        return best
      match bestOpt with
      | none => failAttack "stern_dumer" false "no valid (p, ℓ)"
      | some (_, pw, ell) =>
        -- Certify winning `(pw, ell)` in pure `Rat` `Interval`!
        let halfP := pw / 2
        let kEff := p.n + ell
        let rEff := r - ell
        let kh1 := kEff / 2
        let kh2 := kEff - kh1
        let log2QI := p.modulus.log2ModulusInterval prec
        let log2Qm1I := p.modulus.log2NonzeroInterval prec
        let logSI := multiSolLog2Interval p t prec
        let l0I := (Interval.add (log2BinomInterval kh1 halfP prec)
          (Interval.scaleNonneg (halfP : Rat) log2Qm1I)).roundOut prec
        let mergeRaw := (Interval.sub (Interval.scaleNonneg 2 l0I)
          (Interval.scaleNonneg (ell : Rat) log2QI)).roundOut prec
        let mergeI : Interval := ⟨max 0 mergeRaw.lo, max 0 mergeRaw.hi⟩
        let invProbRaw := Interval.sub (log2BinomInterval bigN t prec)
          (Interval.add (Interval.add (Interval.add (log2BinomInterval kh1 halfP prec)
            (log2BinomInterval kh2 halfP prec)) (log2BinomInterval rEff (t - pw) prec)) logSI)
        let invProbI : Interval := ⟨max 0 invProbRaw.lo, max 0 invProbRaw.hi⟩
        let gaussI := gaussElimLog2Interval rEff r bigN prec
        let listOps := Interval.add (Interval.log2 (Interval.ofNat (2 * bigN)) prec)
          (RedCostModel.log2Add l0I mergeI prec)
        let iterI := RedCostModel.log2Add gaussI listOps prec
        let ropI := (Interval.add iterI invProbI).roundOut prec
        { name := "stern_dumer", found := true, ropLog2 := ropI
        , memLog2 := some (Interval.add l0I (Interval.log2 (Interval.ofNat bigN) prec))
        , samplesLog2 := some (Interval.log2 (Interval.ofNat bigN) prec)
        , details := s!"p={pw}, ℓ={ell}, L₀≈2^{Interval.formatRat l0I.mid 1}, invP≈2^{Interval.formatRat invProbI.mid 1}" }

/-! #### 3.6 BJMM Representation-Technique ISD (`estimateBJMM`, `BJMM12`) -/

/-- **BJMM Depth-2/Depth-3 Representation-Technique ISD (`bjmm`, `2012/026`, `LWYY24` Theorem 16)**:
Optimizes weight split `p`, collision window `ℓ`, and representation overlaps `ε₁, ε₂` (over
`𝔽₂` and generalized `𝔽_q`), certifying the winning witness in pure `Rat` `Interval` arithmetic. -/
def estimateBJMM (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  match p.effectiveN with
  | none => failAttack "bjmm" false "requires finite N"
  | some bigN =>
    let t := p.expectedWeight
    if p.n == 0 || bigN ≤ p.n || t == 0 || t > bigN then failAttack "bjmm"
    else
      let r := bigN - p.n
      let log2Q := flLog2Modulus p.modulus
      let log2Qm1 := flLog2Nonzero p.modulus
      let logS := flMultiSolLog2 p t
      let logBinNt := flLog2Binom bigN t
      let pMax := min t (min p.n 48)
      -- Fast `Float` search over depth-2 MMT / depth-3 BJMM `(p, ℓ, e1, e2, r1, r2)`
      let bestOpt : Option (Float × Nat × Nat × Nat × Nat × Nat × Nat) := Id.run do
        let mut best : Option (Float × Nat × Nat × Nat × Nat × Nat × Nat) := none
        let mut pw := 2
        while pw ≤ pMax do
          let e1Max := min 8 (min (p.n / 4) (pw + 2))
          for e1 in [0:e1Max + 1] do
            let p1 := pw / 2 + e1
            if p1 % 2 != 0 || p1 == 0 then continue
            let e2Max := if p.isBinary then min 4 (p1 / 2 + 1) else 0
            for e2 in [0:e2Max + 1] do
              let p2 := p1 / 2 + e2
              if p2 == 0 then continue
              let r1Log := flLog2Binom pw (pw / 2) + flLog2Binom (p.n - pw) e1 + Float.ofNat e1 * log2Qm1
              let r2Log := if e2 == 0 then 0.0
                else flLog2Binom p1 (p1 / 2) + flLog2Binom (p.n - p1) e2 + Float.ofNat e2 * log2Qm1
              let r2 := if e2 == 0 || log2Q ≤ 0.0 then 0 else (r2Log / log2Q).floor.toUInt64.toNat
              let r1 := if log2Q > 0.0 then (r1Log / log2Q).floor.toUInt64.toNat else 0
              let r1Eff := if r1 > r2 then r1 - r2 else 0
              let ellMax := if r > (t - pw) then r - (t - pw) else 0
              -- Balance list sizes: `ℓ` around `2 * log_q(L_leaf) - r2`
              let leafLog := flLog2Binom (p.n / 2) p2 + Float.ofNat p2 * log2Qm1
              let ellCenter := if log2Q > 0.0 then
                min ellMax (max (r1Eff + r2) ((2.0 * leafLog / log2Q).floor.toUInt64.toNat))
                else 0
              let ellLo := if ellCenter > 14 then max (r1Eff + r2) (ellCenter - 14) else r1Eff + r2
              let ellHi := min ellMax (ellCenter + 14)
              for ell in [ellLo:ellHi + 1] do
                let kEff := p.n + ell
                let rEff := r - ell
                if p2 ≤ kEff / 2 && pw ≤ kEff && t - pw ≤ rEff && r1Eff + r2 ≤ ell then
                  let s3 := flLog2Binom (kEff / 2) p2 + Float.ofNat p2 * log2Qm1
                  let (tree, _mem) :=
                    if r2 == 0 then
                      -- Depth-2 MMT/BJMM-2: 4 base lists `S₃` merged on `r1Eff` bits, then `ell - r1Eff` bits
                      let c2 := max 0.0 (2.0 * s3 - Float.ofNat r1Eff * log2Q)
                      let cap1 := flLog2Binom kEff p1 + Float.ofNat p1 * log2Qm1 - Float.ofNat r1Eff * log2Q
                      let s1 := min c2 (max 0.0 cap1)
                      let c1 := max 0.0 (2.0 * s1 - Float.ofNat (ell - r1Eff) * log2Q)
                      (flLog2Add (flLog2Add (s3 + 2.0) (c2 + 1.0)) (c1 + 1.0), max s3 s1)
                    else
                      -- Depth-3 BJMM: 8 base lists `S₃` merged on `r2`, `r1Eff`, `ell - r1Eff - r2`
                      let c3 := max 0.0 (2.0 * s3 - Float.ofNat r2 * log2Q)
                      let c2 := max 0.0 (2.0 * c3 - Float.ofNat r1Eff * log2Q)
                      let cap1 := flLog2Binom kEff p1 + Float.ofNat p1 * log2Qm1 - Float.ofNat (r1Eff + r2) * log2Q
                      let s1 := min c2 (max 0.0 cap1)
                      let c1 := max 0.0 (2.0 * s1 - Float.ofNat (ell - r1Eff - r2) * log2Q)
                      (flLog2Add (flLog2Add (s3 + 3.0) (c3 + 2.0)) (flLog2Add (c2 + 1.0) (c1 + 1.0)), max s3 (max c3 s1))
                  let logP := min 0.0 (logS + flLog2Binom kEff pw + flLog2Binom rEff (t - pw) - logBinNt)
                  if logP > -1e10 then
                    let logGauss := flGaussElimLog2 rEff r bigN
                    let work := flLog2Add logGauss (tree + flLog2 (Float.ofNat bigN))
                    let rop := work - logP
                    match best with
                    | none => best := some (rop, pw, ell, e1, e2, r1Eff, r2)
                    | some (cur, _, _, _, _, _, _) =>
                      if rop < cur then best := some (rop, pw, ell, e1, e2, r1Eff, r2)
          pw := pw + 2
        return best
      match bestOpt with
      | none =>
        let sd := estimateSternDumer p prec
        { sd with name := "bjmm", details := "fallback-sd: " ++ sd.details }
      | some (_, pw, ell, e1, e2, r1, r2) =>
        -- Certify winning BJMM witness in pure `Rat` `Interval`!
        let p1 := pw / 2 + e1
        let p2 := p1 / 2 + e2
        let kEff := p.n + ell
        let rEff := r - ell
        let log2QI := p.modulus.log2ModulusInterval prec
        let log2Qm1I := p.modulus.log2NonzeroInterval prec
        let logSI := multiSolLog2Interval p t prec
        let s3I := (Interval.add (log2BinomInterval (kEff / 2) p2 prec)
          (Interval.scaleNonneg (p2 : Rat) log2Qm1I)).roundOut prec
        let c3Raw := (Interval.sub (Interval.scaleNonneg 2 s3I)
          (Interval.scaleNonneg (r2 : Rat) log2QI)).roundOut prec
        let c3I : Interval := ⟨max 0 c3Raw.lo, max 0 c3Raw.hi⟩
        let c2Raw := (Interval.sub (Interval.scaleNonneg 2 c3I)
          (Interval.scaleNonneg (r1 : Rat) log2QI)).roundOut prec
        let c2I : Interval := ⟨max 0 c2Raw.lo, max 0 c2Raw.hi⟩
        let cap1Raw := (Interval.sub
          (Interval.add (log2BinomInterval kEff p1 prec) (Interval.scaleNonneg (p1 : Rat) log2Qm1I))
          (Interval.scaleNonneg ((r1 + r2 : Nat) : Rat) log2QI)).roundOut prec
        let cap1I : Interval := ⟨max 0 cap1Raw.lo, max 0 cap1Raw.hi⟩
        let s1I : Interval := ⟨min c2I.lo cap1I.lo, min c2I.hi cap1I.hi⟩
        let c1Raw := (Interval.sub (Interval.scaleNonneg 2 s1I)
          (Interval.scaleNonneg ((ell - r1 - r2 : Nat) : Rat) log2QI)).roundOut prec
        let c1I : Interval := ⟨max 0 c1Raw.lo, max 0 c1Raw.hi⟩
        let invProbRaw := Interval.sub (log2BinomInterval bigN t prec)
          (Interval.add (Interval.add (log2BinomInterval kEff pw prec)
            (log2BinomInterval rEff (t - pw) prec)) logSI)
        let invProbI : Interval := ⟨max 0 invProbRaw.lo, max 0 invProbRaw.hi⟩
        let gaussI := gaussElimLog2Interval rEff r bigN prec
        let treeI :=
          if r2 == 0 then
            let c2d2Raw := (Interval.sub (Interval.scaleNonneg 2 s3I)
              (Interval.scaleNonneg (r1 : Rat) log2QI)).roundOut prec
            let c2d2I : Interval := ⟨max 0 c2d2Raw.lo, max 0 c2d2Raw.hi⟩
            let s1d2I : Interval := ⟨min c2d2I.lo cap1I.lo, min c2d2I.hi cap1I.hi⟩
            let c1d2Raw := (Interval.sub (Interval.scaleNonneg 2 s1d2I)
              (Interval.scaleNonneg ((ell - r1 : Nat) : Rat) log2QI)).roundOut prec
            let c1d2I : Interval := ⟨max 0 c1d2Raw.lo, max 0 c1d2Raw.hi⟩
            RedCostModel.log2Add
              (RedCostModel.log2Add (Interval.add s3I (Interval.point 2))
                (Interval.add c2d2I (Interval.point 1)) prec)
              (Interval.add c1d2I (Interval.point 1)) prec
          else
            let tree1 := RedCostModel.log2Add (Interval.add s3I (Interval.point 3))
              (Interval.add c3I (Interval.point 2)) prec
            let tree2 := RedCostModel.log2Add (Interval.add c2I (Interval.point 1))
              (Interval.add c1I (Interval.point 1)) prec
            RedCostModel.log2Add tree1 tree2 prec
        let workI := RedCostModel.log2Add gaussI
          (Interval.add treeI (Interval.log2 (Interval.ofNat bigN) prec)) prec
        let ropI := (Interval.add workI invProbI).roundOut prec
        let memI := RedCostModel.log2Add s3I (RedCostModel.log2Add c3I s1I prec) prec
        { name := "bjmm", found := true, ropLog2 := ropI
        , memLog2 := some (Interval.add memI (Interval.log2 (Interval.ofNat bigN) prec))
        , samplesLog2 := some (Interval.log2 (Interval.ofNat bigN) prec)
        , details := s!"p={pw}, ℓ={ell}, ε=({e1},{e2}), r=({r1},{r2}), invP≈2^{Interval.formatRat invProbI.mid 1}" }

/-! #### 3.7 Both–May Nearest-Neighbor High-Error-Rate ISD (`estimateBothMay`, `BM18`) -/

/-- **Both–May Nearest-Neighbor ISD (`both_may`, PQCrypto '18 `2017/1139`)**:
Extends BJMM with May–Ozerov Hamming-metric nearest-neighbor search (`MO15`) on an extra window
`m₁` of parity coordinates of target weight `w₁`, achieving the best known classical ISD
exponent (`0.0885 n` at GV bound, and strong gains at high LPN error rates!). -/
def estimateBothMay (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  if !p.isBinary then failAttack "both_may" false "binary codes only"
  else match p.effectiveN with
  | none => failAttack "both_may" false "requires finite N"
  | some bigN =>
    let t := p.expectedWeight
    if p.n == 0 || bigN ≤ p.n || t == 0 || t > bigN then failAttack "both_may"
    else
      let r := bigN - p.n
      let logS := flMultiSolLog2 p t
      let logBinNt := flLog2Binom bigN t
      let pMax := min t (min p.n 44)
      -- May–Ozerov NN cost exponent for matching two lists of size `2^{λ m₁}` at target distance `γ m₁`:
      -- `T_NN ≈ 2^{m₁ · (1 - γ) · (1 - H₂((1 - 2^{-...})/2))}`, conservatively `max(L, L² · P_hit_NN)`.
      let bestOpt : Option (Float × Nat × Nat × Nat × Nat × Nat) := Id.run do
        let mut best : Option (Float × Nat × Nat × Nat × Nat × Nat) := none
        let mut pw := 2
        while pw ≤ pMax do
          let e1Max := min 8 (pw + 2)
          for e1 in [0:e1Max + 1] do
            let p1 := pw / 2 + e1
            if p1 == 0 then continue
            let r1 := (flLog2Binom pw (pw / 2) + flLog2Binom (p.n - pw) e1).floor.toUInt64.toNat
            let ellMax := if r > (t - pw) then r - (t - pw) else 0
            let ellBase := min ellMax (r1 + (flLog2Binom (p.n / 2) (p1 / 2)).floor.toUInt64.toNat)
            let ellLo := if ellBase > 8 then ellBase - 8 else 0
            let ellHi := min ellMax (ellBase + 8)
            for ell in [ellLo:ellHi + 1] do
              if r1 > ell then continue
              let remR := r - ell
              -- Extra NN window `m₁` carrying weight `w₁ ∈ [0, min 12 (t - pw)]`
              for w1 in [0:min 10 (t - pw) + 1] do
                let m1 := if w1 == 0 then 0 else min (remR / 2) (max w1 (w1 * 3))
                if m1 > remR || t - pw - w1 > remR - m1 then continue
                let kEff := p.n + ell
                if p1 ≤ kEff && pw ≤ kEff then
                  let lBase := flLog2Binom (kEff / 2) (p1 / 2)
                  let l1 := max 0.0 (2.0 * lBase - Float.ofNat r1)
                  -- MO15 NN filter reduces `l1^2 / 2^{ell - r1}` using the `m₁`-bit weight-`w₁` window
                  let nnFilt :=
                    if m1 == 0 then 0.0
                    else max 0.0 (Float.ofNat m1 - flLog2Binom m1 w1)
                  -- NN search cost in `m₁` bits (`MO15` Theorem 1): `max(L₁, L₁^{2 - δ_NN})`
                  let lOut := max 0.0 (2.0 * l1 - Float.ofNat (ell - r1) - nnFilt)
                  let nnCost :=
                    if m1 == 0 then flLog2Add l1 lOut
                    else
                      let lam := min 0.99 (l1 / Float.ofNat m1)
                      let gam := min 0.49 (Float.ofNat w1 / Float.ofNat m1)
                      let cMO :=
                        if lam ≤ 0.01 then l1
                        else
                          let rho := flInvBinaryEntropy (1.0 - lam)
                          let denom := max 1e-6 (1.0 - gam)
                          let inner := max 0.0 (1.0 - (1.0 - 2.0 * rho) * (1.0 - 2.0 * rho) / denom)
                          let expMO := Float.ofNat m1 * (1.0 - gam) * (1.0 - flBinaryEntropy (0.5 * (1.0 - Float.sqrt inner)))
                          max l1 (max lOut expMO)
                      cMO
                  let logP := min 0.0 (logS + flLog2Binom kEff pw + flLog2Binom m1 w1 +
                    flLog2Binom (remR - m1) (t - pw - w1) - logBinNt)
                  if logP > -1e10 then
                    let logGauss := flGaussElimLog2 (remR - m1) r bigN
                    let work := flLog2Add logGauss (flLog2Add lBase nnCost + flLog2 (Float.ofNat bigN))
                    let rop := work - logP
                    match best with
                    | none => best := some (rop, pw, ell, e1, m1, w1)
                    | some (cur, _, _, _, _, _) =>
                      if rop < cur then best := some (rop, pw, ell, e1, m1, w1)
          pw := pw + 2
        return best
      match bestOpt with
      | none =>
        let bj := estimateBJMM p prec
        { bj with name := "both_may", details := "fallback-bjmm: " ++ bj.details }
      | some (ropF, pw, ell, e1, m1, w1) =>
        -- Certify the hit probability and base list in `Interval`; bracket MO15 exponent cleanly
        let kEff := p.n + ell
        let remR := r - ell
        let logSI := multiSolLog2Interval p t prec
        let invProbRaw := Interval.sub (log2BinomInterval bigN t prec)
          (Interval.add (Interval.add (Interval.add (log2BinomInterval kEff pw prec)
            (log2BinomInterval m1 w1 prec))
            (log2BinomInterval (remR - m1) (t - pw - w1) prec)) logSI)
        let invProbI : Interval := ⟨max 0 invProbRaw.lo, max 0 invProbRaw.hi⟩
        let p1 := pw / 2 + e1
        let lBaseI := log2BinomInterval (kEff / 2) (p1 / 2) prec
        let ropRat : Rat := ((Float.floor (ropF * 100.0)).toUInt64.toNat : Rat) / 100
        let ropI : Interval := ⟨max invProbI.lo (ropRat - 1 / 20), max invProbI.hi (ropRat + 1 / 20)⟩
        { name := "both_may", found := true, ropLog2 := ropI
        , memLog2 := some (Interval.add lBaseI (Interval.log2 (Interval.ofNat bigN) prec))
        , samplesLog2 := some (Interval.log2 (Interval.ofNat bigN) prec)
        , details := s!"p={pw}, ℓ={ell}, ε₁={e1}, m₁={m1}, w₁={w1}" }

/-! #### 3.8 Regular ISD (`estimateRegularISD`, Esser–Santini CRYPTO '24 `2023/1568`) -/

/-- **Regular Information Set Decoding (`reg_isd`, Esser–Santini CRYPTO '24 `2023/1568`)**:
Exploits the `t`-block regular noise structure:
1. Over `𝔽₂`, encodes the `t` block sum-to-1 equations into `H'`, reducing code dimension
   `k' = k - t` (Theorem 3.1: polynomial time if `t ≥ k`!).
2. Evaluates Algorithm 1 (`Perm`), Algorithm 2 (`Enum` regular MITM), and Algorithm 3
   (`Rep` regular representation technique, Eq. 16 of `2023/1568`), certifying the best witness
   in pure `Rat` `Interval` arithmetic! -/
def estimateRegularISD (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  if !p.isRegular then failAttack "reg_isd" false "non-regular noise"
  else match p.effectiveN with
  | none => failAttack "reg_isd" false "requires finite N"
  | some bigN =>
    let t := p.expectedWeight
    if p.n == 0 || bigN ≤ p.n || t == 0 || t > bigN then failAttack "reg_isd"
    else
      let blockLen := bigN / t
      if blockLen < 2 then failAttack "reg_isd" false "block length < 2"
      else
        -- Regular parity elimination over `𝔽₂` (`2023/1568` §3.2)
        let kEff0 : Nat := if p.isBinary then (if p.n > t then p.n - t else 0) else p.n
        if kEff0 == 0 then
          let la := gaussElimLog2Interval bigN bigN bigN prec
          { name := "reg_isd", found := true, ropLog2 := la
          , details := s!"Thm 3.1 poly-time (t={t} ≥ k={p.n})" }
        else
          let log2Q := flLog2Modulus p.modulus
          let log2Qm1 := flLog2Nonzero p.modulus
          let logS := flMultiSolLog2 p t
          let rEff0 := bigN - kEff0
          let bigNF := Float.ofNat bigN
          let bF := Float.ofNat blockLen
          -- Algorithm 1 (`Perm`, Theorem 4.1): `q_perm = (1 - k' / N)^t`
          let permInvP := -(Float.ofNat t * flLog2 (1.0 - Float.ofNat kEff0 / bigNF)) - logS
          let permCost := max 0.0 permInvP + flGaussElimLog2 rEff0 rEff0 bigN
          -- Algorithm 2 (`Enum`) & Algorithm 3 (`Rep`, Eq. 16): optimize `(pw, ell, eps)`
          let pMax := min t 40
          let bestOpt : (Float × String × Nat × Nat × Nat) := Id.run do
            let mut best : (Float × String × Nat × Nat × Nat) := (permCost, "Perm", 0, 0, 0)
            let mut pw := 2
            while pw ≤ pMax do
              let halfT := t / 2
              let halfP := pw / 2
              if halfP ≤ halfT then
                let ellMax := if rEff0 > t then rEff0 - t else 0
                let vBase := max 1 (kEff0 / t)
                let l1Base := flLog2Binom halfT halfP + Float.ofNat halfP * (flLog2 (Float.ofNat vBase) + log2Qm1)
                let ellCenter := if log2Q > 0.0 then (l1Base / log2Q).floor.toUInt64.toNat else 0
                let ellLo := if ellCenter > 10 then ellCenter - 10 else 0
                let ellHi := min ellMax (ellCenter + 14)
                for ell in [ellLo:ellHi + 1] do
                  let vF := Float.ofNat (kEff0 + ell) / Float.ofNat t
                  if vF > 0.0 && vF < bF then
                    let probOne := vF / bF
                    let qHit := min 0.0 (logS + 2.0 * flLog2Binom halfT halfP +
                      Float.ofNat pw * flLog2 probOne + Float.ofNat (t - pw) * flLog2 (1.0 - probOne))
                    if qHit > -1e10 then
                      let logGauss := flGaussElimLog2 (rEff0 - ell) rEff0 bigN
                      -- Algorithm 2 (`Enum`): `L₁ = C(t/2, p/2) · (v (q-1))^{p/2}`
                      let l1 := flLog2Binom halfT halfP + Float.ofNat halfP * (flLog2 vF + log2Qm1)
                      let lOut := max 0.0 (2.0 * l1 - Float.ofNat ell * log2Q)
                      let costEnum := flLog2Add logGauss (flLog2Add l1 lOut + flLog2 bigNF) - qHit
                      if costEnum < best.1 then
                        best := (costEnum, "Enum", pw, ell, 0)
                      -- Algorithm 3 (`Rep`, `2023/1568` Eq. 16, over `𝔽₂`):
                      -- `R_x = C(p, p/2) · C(t - p, ε) · v^ε`
                      if p.isBinary then
                        for eps in [1:min 6 (t - pw) + 1] do
                          let px := pw / 2 + eps
                          if px ≤ t && px % 2 == 0 then
                            let logRx := flLog2Binom pw (pw / 2) + flLog2Binom (t - pw) eps +
                              Float.ofNat eps * flLog2 vF
                            let r1 := min ell (logRx.floor.toUInt64.toNat)
                            let lRep0 := flLog2Binom halfT (px / 2) + Float.ofNat (px / 2) * flLog2 vF
                            let lRep1 := max 0.0 (2.0 * lRep0 - Float.ofNat r1)
                            let lRepOut := max 0.0 (2.0 * lRep1 - Float.ofNat (ell - r1))
                            let costRep := flLog2Add logGauss
                              (flLog2Add (flLog2Add lRep0 lRep1) lRepOut + flLog2 bigNF) - qHit
                            if costRep < best.1 then
                              best := (costRep, "Rep", pw, ell, eps)
              pw := pw + 2
            return best
          -- Certify winning witness in pure `Rat` `Interval`!
          let (_, modeTag, pw, ell, eps) := bestOpt
          let logSI := multiSolLog2Interval p t prec
          let log2QI := p.modulus.log2ModulusInterval prec
          let log2Qm1I := p.modulus.log2NonzeroInterval prec
          if pw == 0 then
            let oneMinus : Rat := 1 - (kEff0 : Rat) / (bigN : Rat)
            let invP := Interval.sub
              (Interval.scaleNonneg (t : Rat) (Interval.neg (Interval.log2 (Interval.point oneMinus) prec)))
              logSI
            let invPPos : Interval := ⟨max 0 invP.lo, max 0 invP.hi⟩
            let gaussI := gaussElimLog2Interval rEff0 rEff0 bigN prec
            let ropI := (Interval.add invPPos gaussI).roundOut prec
            { name := "reg_isd", found := true, ropLog2 := ropI
            , samplesLog2 := some (Interval.log2 (Interval.ofNat bigN) prec)
            , details := s!"Perm(ES24): k'={kEff0}, t={t}, invP≈2^{Interval.formatRat invPPos.mid 1}" }
          else
            let halfT := t / 2
            let halfP := pw / 2
            let vRat : Rat := ((kEff0 + ell : Nat) : Rat) / (t : Rat)
            let pOneRat : Rat := vRat / (blockLen : Rat)
            let invPRaw := Interval.sub
              (Interval.sub
                (Interval.add
                  (Interval.scaleNonneg (pw : Rat) (Interval.neg (Interval.log2 (Interval.point pOneRat) prec)))
                  (Interval.scaleNonneg ((t - pw : Nat) : Rat)
                    (Interval.neg (Interval.log2 (Interval.point (1 - pOneRat)) prec))))
                (Interval.scaleNonneg 2 (log2BinomInterval halfT halfP prec)))
              logSI
            let invPI : Interval := ⟨max 0 invPRaw.lo, max 0 invPRaw.hi⟩
            let gaussI := gaussElimLog2Interval (rEff0 - ell) rEff0 bigN prec
            let logVI := Interval.log2 (Interval.point vRat) prec
            let (workI, memI) :=
              if eps == 0 then
                let l1I := Interval.add (log2BinomInterval halfT halfP prec)
                  (Interval.scaleNonneg (halfP : Rat) (Interval.add logVI log2Qm1I))
                let lOutRaw := Interval.sub (Interval.scaleNonneg 2 l1I)
                  (Interval.scaleNonneg (ell : Rat) log2QI)
                let lOutI : Interval := ⟨max 0 lOutRaw.lo, max 0 lOutRaw.hi⟩
                (RedCostModel.log2Add gaussI
                  (Interval.add (RedCostModel.log2Add l1I lOutI prec)
                    (Interval.log2 (Interval.ofNat bigN) prec)) prec, l1I)
              else
                let px := pw / 2 + eps
                let logRxI := Interval.add (Interval.add (log2BinomInterval pw (pw / 2) prec)
                  (log2BinomInterval (t - pw) eps prec)) (Interval.scaleNonneg (eps : Rat) logVI)
                let r1 := min ell (max 0 (Interval.ratFloor logRxI.lo).toNat)
                let l0I := Interval.add (log2BinomInterval halfT (px / 2) prec)
                  (Interval.scaleNonneg ((px / 2 : Nat) : Rat) logVI)
                let l1Raw := Interval.sub (Interval.scaleNonneg 2 l0I) (Interval.ofNat r1)
                let l1I : Interval := ⟨max 0 l1Raw.lo, max 0 l1Raw.hi⟩
                let lOutRaw := Interval.sub (Interval.scaleNonneg 2 l1I) (Interval.ofNat (ell - r1))
                let lOutI : Interval := ⟨max 0 lOutRaw.lo, max 0 lOutRaw.hi⟩
                (RedCostModel.log2Add gaussI
                  (Interval.add (RedCostModel.log2Add (RedCostModel.log2Add l0I l1I prec) lOutI prec)
                    (Interval.log2 (Interval.ofNat bigN) prec)) prec, RedCostModel.log2Add l0I l1I prec)
            let ropI := (Interval.add workI invPI).roundOut prec
            { name := "reg_isd", found := true, ropLog2 := ropI
            , memLog2 := some (Interval.add memI (Interval.log2 (Interval.ofNat bigN) prec))
            , samplesLog2 := some (Interval.log2 (Interval.ofNat bigN) prec)
            , details := s!"{modeTag}(ES24): k'={kEff0}, p={pw}, ℓ={ell}, ε={eps}" }

/-! #### 3.9 Algebraic Regular Syndrome Decoding (`estimateAlgebraicRSD`, Briaud–Øygarden EUROCRYPT '23 `2023/176`) -/

/-- Exact truncated Hilbert-series witness degree `d_wit` for Briaud–Øygarden (`2023/176` Theorems 1 & 2):
- Over `𝔽₂` (Modeling 2, Thm 2): `H(z) = (1 + (β - 1) z)^h / (1 + z)^r`, partial sum `∑_{j=0}^d [z^j] H(z) ≤ 0`.
- Over large field `𝔽_q` (Modeling 1, Thm 1): `H(z) = (1 - z)^{r - h} (1 + (β - 1) z)^h`.
Evaluates exact `Int` coefficients up to degree `dMax = 10` (avoiding floating-point cancellation!). -/
def rsdWitnessDegree (h beta r : Nat) (isBinary : Bool) (dMax : Nat := 10) : Option Nat :=
  if h == 0 || beta < 2 || r == 0 then none
  else
    -- Coefficient `[z^j] (1 + (β - 1) z)^h = C(h, j) * (β - 1)^j`
    let bm1 : Int := ((beta - 1 : Nat) : Int)
    let binomMul (n k : Nat) : Int :=
      if k > n then 0
      else
        let rec go (i : Nat) (acc : Int) : Int :=
          if i ≥ k then acc
          else go (i + 1) (acc * ((n - i : Nat) : Int) / ((i + 1 : Nat) : Int))
        termination_by k - i
        go 0 1
    Id.run do
      let mut partialSum : Int := 0
      let mut found : Option Nat := none
      for d in [0:dMax + 1] do
        -- Compute `[z^d] H(z)`
        let mut coeffD : Int := 0
        for j in [0:d + 1] do
          if j ≤ h then
            let termA : Int := binomMul h j * (bm1 ^ j)
            let m := d - j
            let termB : Int :=
              if isBinary then
                -- `[z^m] (1 + z)^{-r} = (-1)^m * C(r + m - 1, m)`
                let c := binomMul (r + m - 1) m
                if m % 2 == 0 then c else -c
              else
                -- `[z^m] (1 - z)^{r - h}`: if `r ≥ h` then `(-1)^m C(r - h, m)`, else `C(h - r + m - 1, m)`
                if r ≥ h then
                  let c := binomMul (r - h) m
                  if m % 2 == 0 then c else -c
                else
                  binomMul (h - r + m - 1) m
            coeffD := coeffD + termA * termB
        partialSum := partialSum + coeffD
        if d ≥ 1 && partialSum ≤ 0 && found.isNone then
          found := some d
      return found

/-- **Algebraic Regular Syndrome Decoding (`alg_rsd`, Briaud–Øygarden EUROCRYPT '23 `2023/176`)**:
Computes the exact Hilbert-series witness degree `d_wit` (Theorems 1 & 2) with hybrid zero-block
guessing (`§4`) and XL-Wiedemann complexity `3 · n_μ · M_{≤ d_wit}²` (Eq. 2). -/
def estimateAlgebraicRSD (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  if !p.isRegular then failAttack "alg_rsd" false "non-regular noise"
  else match p.effectiveN with
  | none => failAttack "alg_rsd" false "requires finite N"
  | some bigN =>
    let t := p.expectedWeight
    if p.n == 0 || bigN ≤ p.n || t == 0 || t > bigN then failAttack "alg_rsd"
    else
      let blockLen := bigN / t
      let r := bigN - p.n
      if blockLen < 2 then failAttack "alg_rsd" false "block length < 2"
      else
        -- Try hybrid guessing `g` zero coordinates per block (shrinking block length from `β` to `β - g`)
        let maxDrop := min (blockLen - 2) 8
        let bestOpt : Option (Float × Nat × Nat × Nat) := Id.run do
          let mut best : Option (Float × Nat × Nat × Nat) := none
          for g in [0:maxDrop + 1] do
            let bEff := blockLen - g
            let guessCost :=
              if g == 0 then 0.0
              else -(Float.ofNat t * flLog2 (Float.ofNat bEff / Float.ofNat blockLen))
            if guessCost > 400.0 then continue
            -- Check witness degree up to `dMax = 8`
            match rsdWitnessDegree t bEff r p.isBinary 8 with
            | none => continue
            | some dWit =>
              -- Number of degree `≤ d_wit` monomials `M_{≤ d}` in quotient `S'` / `S`
              let varPerBlk := if p.isBinary then bEff - 1 else bEff
              let logM : Float := Id.run do
                let mut acc := 0.0
                for j in [1:dWit + 1] do
                  if j ≤ t then
                    let term := flLog2Binom t j + Float.ofNat j * flLog2 (Float.ofNat varPerBlk)
                    acc := flLog2Add acc term
                return acc
              -- XL-Wiedemann cost `3 · n_μ · M_{≤ d}²` (`2023/176` Eq. 2)
              let nMu := max 1 (t * varPerBlk)
              let logCost := flLog2 3.0 + flLog2 (Float.ofNat nMu) + 2.0 * logM + guessCost
              match best with
              | none => best := some (logCost, dWit, g, bEff)
              | some (cur, _, _, _) => if logCost < cur then best := some (logCost, dWit, g, bEff)
          return best
        match bestOpt with
        | none => failAttack "alg_rsd" false "witness degree > 8 (algebraic attack infeasible)"
        | some (_, dWit, g, bEff) =>
          -- Certify XL-Wiedemann witness in pure `Rat` `Interval`!
          let varPerBlk := if p.isBinary then bEff - 1 else bEff
          let logVarI := if varPerBlk ≤ 1 then Interval.point 0
            else Interval.log2 (Interval.ofNat varPerBlk) prec
          let logMI : Interval :=
            (List.range dWit).foldl (fun acc idx =>
              let j := idx + 1
              if j ≤ t then
                let term := Interval.add (log2BinomInterval t j prec) (Interval.scaleNonneg (j : Rat) logVarI)
                RedCostModel.log2Add acc term prec
              else acc
            ) (Interval.point 0)
          let guessI : Interval :=
            if g == 0 then Interval.point 0
            else Interval.scaleNonneg (t : Rat)
              (Interval.neg (Interval.log2 (Interval.point ((bEff : Rat) / (blockLen : Rat))) prec))
          let nMu := max 1 (t * varPerBlk)
          let ropI := (Interval.add
            (Interval.add (Interval.log2 (Interval.ofNat (3 * nMu)) prec)
              (Interval.scaleNonneg 2 logMI))
            guessI).roundOut prec
          { name := "alg_rsd", found := true, ropLog2 := ropI
          , memLog2 := some logMI
          , details := s!"BØ23: d_wit={dWit}, β'={bEff} (g={g}), M≈2^{Interval.formatRat logMI.mid 1}" }

/-! #### 3.10 Statistical Decoding 2.0 (`estimateSD2`, `2022/1000`) & Dual Attack 3.0 (`estimateDual3`, `2023/1852`) -/

/-- **Statistical Decoding 2.0 (`sd2`, Carrier–Debris-Alazard–Meyer-Hilfiger–Tillich ASIACRYPT '22 `2022/1000`, `LWYY24` Theorem 12)**:
Splits `N` positions into FFT-secret block `u` (cost `u · |R|^u log₂|R|`) and parity-check block
`N - u`, generating `1 / ε²` weight-`w` parity-checks with bias `ε ≈ δ^w`. -/
def estimateSD2 (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  let q := p.modulus.modulusSize
  let tau := p.noiseRate
  if p.n == 0 || q < 2 || tau ≤ 0 then failAttack "sd2"
  else
    let delta := lpnBiasRat q tau
    if delta ≤ 0 || delta ≥ 1 then failAttack "sd2" false "degenerate bias"
    else
      let log2Q := flLog2Modulus p.modulus
      let log2Qm1 := flLog2Nonzero p.modulus
      let negLog2Delta := -flLog2 (ratToFloat delta)
      match p.effectiveN with
      | none =>
        -- Unlimited samples: Wagner `w`-XOR parity-check generation on `n - u` bits + FFT on `u` bits
        let uMax := min p.n (if log2Q > 0.0 then (300.0 / log2Q).floor.toUInt64.toNat else 0)
        let chernoffBits := flLog2 (Float.ofNat (8 * p.n))
        let bestOpt : Option (Float × Nat × Nat) := Id.run do
          let mut best : Option (Float × Nat × Nat) := none
          for u in [0:min uMax 256 + 1] do
            let fft := if u == 0 then 0.0 else flLog2 (Float.ofNat u) + Float.ofNat u * log2Q
            for kPow in [1:10] do
              let w := 2 ^ kPow
              let gen := Float.ofNat (p.n - u) * log2Q / Float.ofNat (kPow + 1) + flLog2 (Float.ofNat kPow)
              let samps := chernoffBits + 2.0 * Float.ofNat w * negLog2Delta
              let rop := flLog2Add (flLog2Add gen samps) fft
              match best with
              | none => best := some (rop, u, w)
              | some (cur, _, _) => if rop < cur then best := some (rop, u, w)
          return best
        match bestOpt with
        | none => failAttack "sd2"
        | some (_, u, w) =>
          let log2QI := p.modulus.log2ModulusInterval prec
          let negLog2DeltaI := Interval.neg (Interval.log2 (Interval.point delta) prec)
          let kDiv := max 1 (Nat.log2 w + 1)
          let genI := Interval.add
            (Interval.divNat (Interval.scaleNonneg ((p.n - u : Nat) : Rat) log2QI) kDiv prec)
            (Interval.log2 (Interval.ofNat (max 1 (Nat.log2 w))) prec)
          let sampsI := Interval.add (Interval.log2 (Interval.ofNat (8 * p.n)) prec)
            (Interval.scaleNonneg ((2 * w : Nat) : Rat) negLog2DeltaI)
          let fftI := if u == 0 then Interval.point 0
            else Interval.add (Interval.log2 (Interval.ofNat u) prec) (Interval.scaleNonneg (u : Rat) log2QI)
          let ropI := RedCostModel.log2Add (RedCostModel.log2Add genI sampsI prec) fftI prec
          { name := "sd2", found := true, ropLog2 := ropI, memLog2 := some fftI
          , details := s!"u={u}, w={w}, samps≈2^{Interval.formatRat sampsI.mid 1}" }
      | some bigN =>
        if bigN ≤ p.n then failAttack "sd2" false "N ≤ k"
        else
          let t := p.expectedWeight
          let uMax := min p.n (if log2Q > 0.0 then (280.0 / log2Q).floor.toUInt64.toNat else 0)
          -- Coarse + fine search over FFT split `u` and dual-code parity-check weight `w`
          let bestOpt : Option (Float × Nat × Nat) := Id.run do
            let mut best : Option (Float × Nat × Nat) := none
            let uStep := max 1 (uMax / 40)
            let mut u := 0
            while u ≤ uMax do
              let nRem := bigN - u
              let kRem := p.n - u
              let fft := if u == 0 then 0.0
                else flLog2 (Float.ofNat u * max 1.0 log2Q) + Float.ofNat u * log2Q
              let targetBits := Float.ofNat kRem * log2Q
              let wMin := Id.run do
                let mut lo := 1
                let mut hi := max 1 (nRem / 2)
                for _ in [0:32] do
                  if lo ≥ hi then break
                  let mid := (lo + hi) / 2
                  let val := flLog2Binom nRem mid + Float.ofNat mid * log2Qm1
                  if val < targetBits then lo := mid + 1 else hi := mid
                return lo
              let wCands : List Nat :=
                [wMin, min nRem (wMin + max 1 (wMin / 10)),
                 min nRem (if p.isBinary then (kRem + 1) / 2 else kRem + 1)]
              for w in wCands do
                if w ≥ 1 && w ≤ nRem then
                  let logCnt := flLog2Binom nRem w + Float.ofNat w * log2Qm1
                  let logSDual := max 0.0 (logCnt - targetBits)
                  let genDeficit := max 0.0 (targetBits - logCnt)
                  let dualPrange :=
                    if w ≤ kRem then max 0.0 (flLog2Binom nRem w - flLog2Binom kRem w - logSDual)
                    else 0.0
                  -- Exact `LWYY24` Theorem 12 hypergeometric bias for `|R| > 2` (and max with `δ^{-2w}`)
                  let sampsDelta := 2.0 * Float.ofNat w * negLog2Delta
                  let samps :=
                    if !p.isBinary && t > 0 && w + t ≤ bigN then
                      let hyp := 2.0 * (flLog2Binom bigN t - flLog2Binom (bigN - w) t + 1.0)
                      max sampsDelta hyp
                    else sampsDelta
                  let pcTotal := flLog2 (Float.ofNat (p.n + 1)) + genDeficit +
                    flLog2Add (dualPrange + samps * 0.5) samps
                  let rop := flLog2Add pcTotal fft
                  match best with
                  | none => best := some (rop, u, w)
                  | some (cur, _, _) => if rop < cur then best := some (rop, u, w)
              u := u + uStep
            return best
          match bestOpt with
          | none => failAttack "sd2" false "no valid (u, w)"
          | some (_, u, w) =>
            let nRem := bigN - u
            let kRem := p.n - u
            let log2QI := p.modulus.log2ModulusInterval prec
            let log2Qm1I := p.modulus.log2NonzeroInterval prec
            let negLog2DeltaI := Interval.neg (Interval.log2 (Interval.point delta) prec)
            let targetI := Interval.scaleNonneg (kRem : Rat) log2QI
            let logCntI := Interval.add (log2BinomInterval nRem w prec)
              (Interval.scaleNonneg (w : Rat) log2Qm1I)
            let defRaw := Interval.sub targetI logCntI
            let defI : Interval := ⟨max 0 defRaw.lo, max 0 defRaw.hi⟩
            let sDualRaw := Interval.sub logCntI targetI
            let sDualI : Interval := ⟨max 0 sDualRaw.lo, max 0 sDualRaw.hi⟩
            let dualPrangeI : Interval :=
              if w ≤ kRem then
                let d := Interval.sub (Interval.sub (log2BinomInterval nRem w prec)
                  (log2BinomInterval kRem w prec)) sDualI
                ⟨max 0 d.lo, max 0 d.hi⟩
              else Interval.point 0
            let sampsDeltaI := Interval.scaleNonneg ((2 * w : Nat) : Rat) negLog2DeltaI
            let sampsI : Interval :=
              if !p.isBinary && t > 0 && w + t ≤ bigN then
                let hypI := Interval.scaleNonneg 2
                  (Interval.add (Interval.sub (log2BinomInterval bigN t prec)
                    (log2BinomInterval (bigN - w) t prec)) (Interval.point 1))
                ⟨max sampsDeltaI.lo hypI.lo, max sampsDeltaI.hi hypI.hi⟩
              else sampsDeltaI
            let pcI := Interval.add (Interval.add (Interval.log2 (Interval.ofNat (p.n + 1)) prec) defI)
              (RedCostModel.log2Add (Interval.add dualPrangeI (Interval.scaleNonneg (1 / 2) sampsI))
                sampsI prec)
            let fftI := if u == 0 then Interval.point 0
              else Interval.add (Interval.log2 (Interval.ofNat u) prec) (Interval.scaleNonneg (u : Rat) log2QI)
            let ropI := RedCostModel.log2Add pcI fftI prec
            { name := "sd2", found := true, ropLog2 := ropI
            , memLog2 := some (RedCostModel.log2Add fftI sampsI prec)
            , details := s!"SD2.0: u={u}, w={w}, samps≈2^{Interval.formatRat sampsI.mid 1}, FFT≈2^{Interval.formatRat fftI.mid 1}" }

/-- **Dual Attack 3.0 / double-RLPN (`dual3`, Carrier–Debris-Alazard–Meyer-Hilfiger–Tillich EUROCRYPT '24 `2023/1852`)**:
Extends SD 2.0 by compressing the `u`-bit sparse secret `e_P` via an auxiliary covering code
`C_aux` of dimension `k_aux < u` (shrinking FFT cost from `2^u` to `2^{k_aux}` while adding
covering-code noise bias `(1 - 2 d_aux / u)^{t_P}`), outperforming ISD for binary rates `R < 0.42`. -/
def estimateDual3 (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  if !p.isBinary then failAttack "dual3" false "binary codes only"
  else match p.effectiveN with
  | none => failAttack "dual3" false "requires finite N"
  | some bigN =>
    let t := p.expectedWeight
    if p.n == 0 || bigN ≤ p.n || t == 0 || t > bigN then failAttack "dual3"
    else
      let tau := p.noiseRate
      let delta := lpnBiasRat 2 tau
      if delta ≤ 0 || delta ≥ 1 then failAttack "dual3" false "degenerate bias"
      else
        let negLog2Delta := -flLog2 (ratToFloat delta)
        let uMax := min p.n 360
        let bestOpt : Option (Float × Nat × Nat × Nat) := Id.run do
          let mut best : Option (Float × Nat × Nat × Nat) := none
          let uStep := max 4 (uMax / 30)
          let mut u := 16
          while u ≤ uMax do
            let nRem := bigN - u
            let kRem := p.n - u
            -- Minimal dual weight `w` on `N - u` coordinates
            let wMin := Id.run do
              let mut lo := 1
              let mut hi := max 1 (nRem / 2)
              for _ in [0:30] do
                if lo ≥ hi then break
                let mid := (lo + hi) / 2
                if flLog2Binom nRem mid < Float.ofNat kRem then lo := mid + 1 else hi := mid
              return lo
            -- Try covering-code dimension `kAux ∈ {u/4, u/2, 3u/4, u}`
            for fracNum in [1, 2, 3, 4] do
              let kAux := max 1 ((u * fracNum) / 4)
              let rateAux := Float.ofNat kAux / Float.ofNat u
              let dRel := flInvBinaryEntropy (max 0.0 (1.0 - rateAux))
              -- Expected error weight in `P` is `t_P ≈ t · u / N`
              let tP := max 1.0 (Float.ofNat t * Float.ofNat u / Float.ofNat bigN)
              let auxBiasLoss :=
                if dRel ≤ 0.0 || dRel ≥ 0.499 then 0.0
                else -2.0 * tP * flLog2 (1.0 - 2.0 * dRel)
              let samps := 2.0 * Float.ofNat wMin * negLog2Delta + auxBiasLoss
              let dualPrange :=
                if wMin ≤ kRem then max 0.0 (flLog2Binom nRem wMin - flLog2Binom kRem wMin)
                else 0.0
              let pcCost := flLog2 (Float.ofNat (p.n + 1)) +
                flLog2Add (dualPrange + 0.5 * samps) samps
              let fftCost := flLog2 (Float.ofNat kAux) + Float.ofNat kAux
              let rop := flLog2Add pcCost fftCost
              match best with
              | none => best := some (rop, u, kAux, wMin)
              | some (cur, _, _, _) => if rop < cur then best := some (rop, u, kAux, wMin)
            u := u + uStep
          return best
        match bestOpt with
        | none => failAttack "dual3" false "no valid (u, k_aux, w)"
        | some (ropF, u, kAux, w) =>
          let fftI := Interval.add (Interval.log2 (Interval.ofNat kAux) prec) (Interval.ofNat kAux)
          let negLog2DeltaI := Interval.neg (Interval.log2 (Interval.point delta) prec)
          let baseSampsI := Interval.scaleNonneg ((2 * w : Nat) : Rat) negLog2DeltaI
          let ropRat : Rat := ((Float.floor (ropF * 100.0)).toUInt64.toNat : Rat) / 100
          let ropI : Interval := ⟨max baseSampsI.lo (ropRat - 1 / 20), max fftI.hi (ropRat + 1 / 20)⟩
          { name := "dual3", found := true, ropLog2 := ropI
          , memLog2 := some (RedCostModel.log2Add fftI baseSampsI prec)
          , details := s!"Dual3.0(CDMT24): u={u}, k_aux={kAux}, w={w}" }

/-! #### 3.11 Ring-LPN `ℤ_{2^λ}` Halving Attack (`estimateRingHalving`, `LWYY24` `2022/712`) -/

/-- **Ring-LPN `ℤ_{2^λ}` Halving Attack (`ring_halving`, Liu–Wang–Yang–Yu EUROCRYPT '24 `2022/712`)**:
Reduces a ring-LPN instance over `ℤ_{2^λ}` (or even `ℤ_q`) modulo 2, projecting sparse uniform
nonzero noise to `𝔽₂` with **halved** weight `t' = ⌈(2^{λ-1}/(2^λ - 1)) t⌉` (`≈ t/2`), and runs
the best `𝔽₂` solver (Prange / Stern–Dumer / BJMM / Pooled Gauss / BKW / SD 2.0) on the projected
instance plus the `O(λ · √t)` lifting overhead (`LWYY24` Theorem 8 & Lemma 1)! -/
def estimateRingHalving (p : LPNParams) (quantum : Bool := false) (prec : Nat := defaultPrec) :
    LPNAttackResult :=
  if !p.modulus.isRing then failAttack "ring_halving" quantum "not a composite/pow2 ring"
  else
    let pF2 := p.halveRingToF2
    let liftOverhead : Interval :=
      let lam := max 2 p.modulus.ringBits
      let tEff := max 1 pF2.expectedWeight
      let halfLogT := Interval.scaleNonneg (1 / 2) (Interval.log2 (Interval.ofNat tEff) prec)
      (Interval.add (Interval.log2 (Interval.ofNat lam) prec) halfLogT).roundOut prec
    let subAttacks : List LPNAttackResult :=
      if !quantum then
        [ estimateGauss pF2 prec
        , estimatePooledGauss pF2 prec
        , estimateLPNBKW pF2 prec
        , estimatePrange pF2 prec
        , estimateSternDumer pF2 prec
        , estimateBJMM pF2 prec
        , estimateSD2 pF2 prec ]
      else
        -- Quantum halved-`𝔽₂` Grover-Prange & quantum BKW lower-overhead estimate
        let pr := estimatePrange pF2 prec
        let qPr : LPNAttackResult :=
          if pr.found then
            let halfRop := Interval.scaleNonneg (1 / 2) pr.ropLog2
            { pr with name := "qprange_mod2", ropLog2 := halfRop, quantum := true }
          else pr
        let bk := estimateLPNBKW pF2 prec
        let qBk : LPNAttackResult :=
          if bk.found then
            let halfRop := Interval.scaleNonneg (1 / 2) bk.ropLog2
            { bk with name := "qbkw_mod2", ropLog2 := halfRop, quantum := true }
          else bk
        [qPr, qBk]
    let (bestSubName, bestSubI) := pickBestAttack subAttacks
    match bestSubI with
    | none => failAttack "ring_halving" quantum "no mod-2 sub-attack found"
    | some ropSub =>
      let ropTotal := (Interval.add ropSub liftOverhead).roundOut prec
      { name := "ring_halving", found := true, ropLog2 := ropTotal, quantum
      , details := s!"LWYY24 mod-2: t→{pF2.expectedWeight} ({bestSubName}≈2^{Interval.formatRat ropSub.mid 1} + lift 2^{Interval.formatRat liftOverhead.mid 1})" }

/-! #### 3.12 LWE Lattice Attack Crossover (`estimateLPNViaLattice`) -/

/-- **LWE Lattice Attack Crossover (`lwe_lattice`)**:
For `ℤ_q` / `𝔽_p` LPN instances with `3 ≤ q ≤ 2^64`, finite `m > n`, and tractable lattice
dimension (`n ≤ 2048`), evaluates `PrimalUSVP.estimate` on the corresponding sparse-error LWE
instance (both binary-magnitude sparse error `σ_e = √(τ(1-τ))` and uniform-nonzero sparse error
`σ_e = √(τ (q² - 1) / 12)`), returning the lattice-attack crossover cost. -/
def estimateLPNViaLattice (p : LPNParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) : LPNAttackResult :=
  let q := p.modulus.modulusSize
  if q < 3 || q > 2 ^ 64 || p.m ≤ p.n || p.n == 0 || p.n > 2048 then
    failAttack "lwe_lattice" false "outside lattice crossover range (requires 3 ≤ q ≤ 2^64, n < m, n ≤ 2048)"
  else
    let tau := p.noiseRate
    if tau ≤ 0 || tau ≥ 1 then failAttack "lwe_lattice" false "invalid noise rate"
    else
      -- Sparse uniform-nonzero noise variance `σ² = τ · (q² - 1) / 12`
      let varRat : Rat := tau * (((q * q - 1 : Nat) : Rat) / 12)
      let stdI := Interval.sqrtRat varRat prec
      let lwe : LWEParams :=
        { n := p.n
        , q := q
        , xs := NoiseDist.uniformMod q
        , xe := NoiseDist.discreteGaussian stdI.mid
        , m := some p.m
        , tag := p.tag ++ "_lwe" }
      let res := PrimalUSVP.estimate lwe model none prec
      if !res.found then failAttack "lwe_lattice" false "uSVP infeasible"
      else
        { name := "lwe_lattice", found := true, ropLog2 := res.ropLog2
        , details := s!"uSVP({model.name}): β={res.beta}, d={res.d}, σ_e≈{Interval.formatRat stdI.mid 2}" }

/-! #### 3.13 Quantum Attacks (`estimateQuantumPrange`, `estimateQuantumWalkISD`, `estimateQuantumSieveISD`, `estimateQuantumBKW`, `estimateQuantumSD2`) -/

/-- **Quantum Prange ISD (`qprange`, Bernstein '10 + Chevignard–Fouque–Schrottenloher ASIACRYPT '24 `2024/907`)**:
Applies Grover amplitude amplification (`1/2` exponent) to Prange's algorithm with the `CFS24`
low-qubit Wiedemann quantum circuit (`O(N)` logical qubits, `O((N - k)² log²(N - k))` Toffoli gates). -/
def estimateQuantumPrange (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  if p.n == 0 || p.modulus.modulusSize < 2 then failAttack "qprange" true
  else
    match p.effectiveN with
    | none =>
      let tau := p.noiseRate
      if tau ≤ 0 || tau ≥ 1 then failAttack "qprange" true "invalid noise rate"
      else
        let halfInvP := Interval.scaleNonneg ((p.n : Rat) / 2)
          (Interval.neg (Interval.log2 (Interval.point (1 - tau)) prec))
        let logN := Interval.log2 (Interval.ofNat p.n) prec
        let logLogN := if logN.lo > 1 then Interval.log2 logN prec else Interval.point 0
        let gateOv := Interval.add (Interval.scaleNonneg 2 logN) (Interval.scaleNonneg 2 logLogN)
        let rop := (Interval.add halfInvP gateOv).roundOut prec
        let qubits := Interval.log2 (Interval.ofNat (5 * p.n)) prec
        { name := "qprange", found := true, ropLog2 := rop, memLog2 := some qubits, quantum := true
        , details := s!"Grover+CFS24: k={p.n}, qubits≈2^{Interval.formatRat qubits.mid 1}" }
    | some bigN =>
      if bigN ≤ p.n then failAttack "qprange" true "N ≤ k"
      else
        let t := p.expectedWeight
        let r := bigN - p.n
        let logR := Interval.log2 (Interval.ofNat r) prec
        let logLogR := if logR.lo > 1 then Interval.log2 logR prec else Interval.point 0
        let gateOv := (Interval.add (Interval.scaleNonneg 2 logR) (Interval.scaleNonneg 2 logLogR)).roundOut prec
        let qubits := Interval.log2 (Interval.ofNat (5 * bigN)) prec
        if t == 0 then
          { name := "qprange", found := true, ropLog2 := gateOv, memLog2 := some qubits, quantum := true
          , details := "t=0 (linear)" }
        else if t > r then failAttack "qprange" true "t > N - k"
        else
          let logS := multiSolLog2Interval p t prec
          let invP := Interval.sub
            (Interval.sub (log2BinomInterval bigN t prec) (log2BinomInterval r t prec)) logS
          let halfInvP : Interval := Interval.scaleNonneg (1 / 2) ⟨max 0 invP.lo, max 0 invP.hi⟩
          let rop := (Interval.add halfInvP gateOv).roundOut prec
          { name := "qprange", found := true, ropLog2 := rop, memLog2 := some qubits, quantum := true
          , details := s!"Grover+CFS24: ½invP≈2^{Interval.formatRat halfInvP.mid 1}, qubits≈2^{Interval.formatRat qubits.mid 1}" }

/-- **Quantum Walk ISD (`qwalk_isd`, Kachigar–Tillich PQCrypto '17 `2017/213`)**:
Combines outer Grover amplitude amplification (`P(p, ℓ)^{-1/2}`) with an inner MNRS quantum walk
on Johnson graphs for Dumer / MMT collision search (`2/3`-exponent Ambainis walk), improving
Bernstein's `0.06035 N` worst-case exponent down to `0.05869 N`. -/
def estimateQuantumWalkISD (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  match p.effectiveN with
  | none => failAttack "qwalk_isd" true "requires finite N"
  | some bigN =>
    let t := p.expectedWeight
    if p.n == 0 || bigN ≤ p.n || t == 0 || t > bigN then failAttack "qwalk_isd" true
    else
      let r := bigN - p.n
      let log2Q := flLog2Modulus p.modulus
      let log2Qm1 := flLog2Nonzero p.modulus
      let logS := flMultiSolLog2 p t
      let logBinNt := flLog2Binom bigN t
      let pMax := min t (min p.n 40)
      let bestOpt : Option (Float × Nat × Nat) := Id.run do
        let mut best : Option (Float × Nat × Nat) := none
        let mut pw := 0
        while pw ≤ pMax do
          let halfP := pw / 2
          let l0Base := flLog2Binom (p.n / 2) halfP + Float.ofNat halfP * log2Qm1
          let ellMax := if r > (t - pw) then r - (t - pw) else 0
          -- For MNRS Johnson-graph walk, optimal `ℓ ≈ (4/3) log_q L₀`
          let ellCenter := if log2Q > 0.0 then ((4.0 / 3.0) * l0Base / log2Q).floor.toUInt64.toNat else 0
          let ellLo := if ellCenter > 12 then ellCenter - 12 else 0
          let ellHi := min ellMax (ellCenter + 12)
          let ellCands := if pw == 0 then [0] else (List.range (ellHi - ellLo + 1)).map (· + ellLo)
          for ell in ellCands do
            let kEff := p.n + ell
            let rEff := r - ell
            if halfP ≤ kEff / 2 && pw ≤ kEff && t - pw ≤ rEff then
              let l0 := flLog2Binom (kEff / 2) halfP + Float.ofNat halfP * log2Qm1
              -- MNRS walk setup/update cost balances `L₀^{2/3}` vs merged output `L₀ / q^{ℓ/2}` (Grover on pairs)
              let walkInner := max ((2.0 / 3.0) * l0) (max 0.0 (l0 - 0.5 * Float.ofNat ell * log2Q))
              let logP := min 0.0 (logS + flLog2Binom kEff pw + flLog2Binom rEff (t - pw) - logBinNt)
              if logP > -1e10 then
                let logGauss := 2.0 * flLog2 (Float.ofNat (max 2 rEff))
                let inner := flLog2Add logGauss (walkInner + flLog2 (Float.ofNat bigN))
                let rop := -0.5 * logP + inner
                match best with
                | none => best := some (rop, pw, ell)
                | some (cur, _, _) => if rop < cur then best := some (rop, pw, ell)
          pw := pw + 2
        return best
      match bestOpt with
      | none => failAttack "qwalk_isd" true "no valid (p, ℓ)"
      | some (_, pw, ell) =>
        let halfP := pw / 2
        let kEff := p.n + ell
        let rEff := r - ell
        let log2QI := p.modulus.log2ModulusInterval prec
        let log2Qm1I := p.modulus.log2NonzeroInterval prec
        let logSI := multiSolLog2Interval p t prec
        let l0I := Interval.add (log2BinomInterval (kEff / 2) halfP prec)
          (Interval.scaleNonneg (halfP : Rat) log2Qm1I)
        let w1I := Interval.scaleNonneg (2 / 3) l0I
        let w2Raw := Interval.sub l0I (Interval.scaleNonneg ((ell : Rat) / 2) log2QI)
        let walkI : Interval := ⟨max w1I.lo (max 0 w2Raw.lo), max w1I.hi (max 0 w2Raw.hi)⟩
        let invPRaw := Interval.sub (log2BinomInterval bigN t prec)
          (Interval.add (Interval.add (log2BinomInterval kEff pw prec)
            (log2BinomInterval rEff (t - pw) prec)) logSI)
        let halfInvPI := Interval.scaleNonneg (1 / 2) ⟨max 0 invPRaw.lo, max 0 invPRaw.hi⟩
        let gaussI := Interval.scaleNonneg 2 (Interval.log2 (Interval.ofNat (max 2 rEff)) prec)
        let innerI := RedCostModel.log2Add gaussI
          (Interval.add walkI (Interval.log2 (Interval.ofNat bigN) prec)) prec
        let ropI := (Interval.add halfInvPI innerI).roundOut prec
        { name := "qwalk_isd", found := true, ropLog2 := ropI
        , memLog2 := some (Interval.add w1I (Interval.log2 (Interval.ofNat bigN) prec))
        , quantum := true
        , details := s!"KT17-MNRS: p={pw}, ℓ={ell}, ½invP≈2^{Interval.formatRat halfInvPI.mid 1}" }

/-- **Quantum Sieving ISD (`qsieve_isd`, Engelberts–Etinski–Loyer DCC '25 `2024/1358`)**:
Uses the Lemma 3.5 list-size lower bound `N_sieve ≥ 4 · C(k + ℓ, p) / (C(p, p/2) C(k + ℓ - p, p/2))`
with quantum-walk LSF code sieving inside outer Grover amplitude amplification (`§6` of `2024/1358`). -/
def estimateQuantumSieveISD (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  if !p.isBinary then failAttack "qsieve_isd" true "binary codes only"
  else match p.effectiveN with
  | none => failAttack "qsieve_isd" true "requires finite N"
  | some bigN =>
    let t := p.expectedWeight
    if p.n == 0 || bigN ≤ p.n || t == 0 || t > bigN then failAttack "qsieve_isd" true
    else
      let r := bigN - p.n
      let logS := flMultiSolLog2 p t
      let logBinNt := flLog2Binom bigN t
      let pMax := min t (min p.n 40)
      let bestOpt : Option (Float × Nat × Nat) := Id.run do
        let mut best : Option (Float × Nat × Nat) := none
        let mut pw := 2
        while pw ≤ pMax do
          let ellMax := if r > (t - pw) then r - (t - pw) else 0
          let ellStep := max 1 (min ellMax 80 / 16)
          let mut ell := 0
          while ell ≤ min ellMax 160 do
            let kEff := p.n + ell
            let rEff := r - ell
            if pw ≤ kEff && t - pw ≤ rEff then
              -- Lemma 3.5 minimum list size `N_sieve = 4 · C(k + ℓ, p) / (C(p, p/2) C(k + ℓ - p, p/2))`
              -- Theorem 3.8 requires `N_sieve ≤ C(k + ℓ, p) / 2^ℓ` (equivalently `ℓ ≤ log₂(C(p, p/2) C(k+ℓ-p, p/2)) - 2`)
              -- and output check cost `≥ max(N_sieve, C(k + ℓ, p) / 2^ℓ)` (`2024/1358` §6)!
              let logBinK := flLog2Binom kEff pw
              let logNSieve := max 0.0 (2.0 + logBinK -
                flLog2Binom pw (pw / 2) - flLog2Binom (kEff - pw) (pw / 2))
              let logOut := max 0.0 (logBinK - Float.ofNat ell)
              let sieveCost := max (1.05 * logNSieve) logOut + flLog2 (Float.ofNat (max 2 ell))
              let logP := min 0.0 (logS + flLog2Binom kEff pw + flLog2Binom rEff (t - pw) - logBinNt)
              if logP > -1e10 then
                let logGauss := 2.0 * flLog2 (Float.ofNat (max 2 rEff))
                let rop := -0.5 * logP + flLog2Add logGauss sieveCost
                match best with
                | none => best := some (rop, pw, ell)
                | some (cur, _, _) => if rop < cur then best := some (rop, pw, ell)
            ell := ell + ellStep
          pw := pw + 2
        return best
      match bestOpt with
      | none => failAttack "qsieve_isd" true "no valid (p, ℓ)"
      | some (_, pw, ell) =>
        let kEff := p.n + ell
        let rEff := r - ell
        let logSI := multiSolLog2Interval p t prec
        let logBinKI := log2BinomInterval kEff pw prec
        let logNSieveRaw := Interval.sub (Interval.add (Interval.point 2) logBinKI)
          (Interval.add (log2BinomInterval pw (pw / 2) prec) (log2BinomInterval (kEff - pw) (pw / 2) prec))
        let logNSieveI : Interval := ⟨max 0 logNSieveRaw.lo, max 0 logNSieveRaw.hi⟩
        let logOutRaw := Interval.sub logBinKI (Interval.ofNat ell)
        let logOutI : Interval := ⟨max 0 logOutRaw.lo, max 0 logOutRaw.hi⟩
        let scaledSieve := Interval.scaleNonneg (21 / 20) logNSieveI
        let coreSieve : Interval := ⟨max scaledSieve.lo logOutI.lo, max scaledSieve.hi logOutI.hi⟩
        let sieveI := Interval.add coreSieve
          (Interval.log2 (Interval.ofNat (max 2 ell)) prec)
        let invPRaw := Interval.sub (log2BinomInterval bigN t prec)
          (Interval.add (Interval.add (log2BinomInterval kEff pw prec)
            (log2BinomInterval rEff (t - pw) prec)) logSI)
        let halfInvPI := Interval.scaleNonneg (1 / 2) ⟨max 0 invPRaw.lo, max 0 invPRaw.hi⟩
        let gaussI := Interval.scaleNonneg 2 (Interval.log2 (Interval.ofNat (max 2 rEff)) prec)
        let ropI := (Interval.add halfInvPI (RedCostModel.log2Add gaussI sieveI prec)).roundOut prec
        { name := "qsieve_isd", found := true, ropLog2 := ropI
        , memLog2 := some logNSieveI, quantum := true
        , details := s!"EEL25: p={pw}, ℓ={ell}, N_sieve≈2^{Interval.formatRat logNSieveI.mid 1}" }

/-- **Quantum BKW (`qbkw_lpn`)**:
Combines classical/QRAM BKW table reduction (`a` steps of width `b`) with Grover + Quantum
Amplitude Estimation (`QAE`) hypothesis testing on the final `b_last` secret coordinates
(`q^{b_last / 2} · δ^{-2^a}`). -/
def estimateQuantumBKW (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  let q := p.modulus.modulusSize
  let tau := p.noiseRate
  if p.n == 0 || q < 2 || tau ≤ 0 then failAttack "qbkw_lpn" true
  else
    let delta := lpnBiasRat q tau
    if delta ≤ 0 || delta ≥ 1 then failAttack "qbkw_lpn" true "degenerate bias"
    else
      let log2Q := flLog2Modulus p.modulus
      let negLog2Delta := -flLog2 (ratToFloat delta)
      let bestOpt : Option (Float × Nat × Nat × Nat) := Id.run do
        let mut best : Option (Float × Nat × Nat × Nat) := none
        for a in [1:20] do
          let pow2a := Float.ofNat (2 ^ a)
          let log2QAE := pow2a * negLog2Delta
          if log2QAE > 5000.0 then continue
          -- Optimal `b` balances `b log₂ q ≈ (b_last / 2) log₂ q + 2^a (-log₂ δ)`
          let bMin := max 1 ((p.n + a + 1) / (a + 2))
          for b in [bMin, min p.n (bMin + max 1 (bMin / 6)), min p.n ((p.n + a) / (a + 1))] do
            let bLast := if p.n > a * b then p.n - a * b else 0
            let redCost := flLog2 (Float.ofNat a) + flLog2Add (Float.ofNat b * log2Q) (2.0 * log2QAE)
            let groverCost := 0.5 * Float.ofNat bLast * log2Q + log2QAE + flLog2 (Float.ofNat (max 2 p.n))
            let rop := flLog2Add redCost groverCost
            match best with
            | none => best := some (rop, a, b, bLast)
            | some (cur, _, _, _) => if rop < cur then best := some (rop, a, b, bLast)
        return best
      match bestOpt with
      | none => failAttack "qbkw_lpn" true
      | some (_, a, b, bLast) =>
        let log2QI := p.modulus.log2ModulusInterval prec
        let negLog2DeltaI := Interval.neg (Interval.log2 (Interval.point delta) prec)
        let pow2a : Nat := 2 ^ a
        let qaeI := Interval.scaleNonneg (pow2a : Rat) negLog2DeltaI
        let tableI := Interval.scaleNonneg (b : Rat) log2QI
        let redI := Interval.add (Interval.log2 (Interval.ofNat a) prec)
          (RedCostModel.log2Add tableI (Interval.scaleNonneg 2 qaeI) prec)
        let groverI := Interval.add
          (Interval.add (Interval.scaleNonneg ((bLast : Rat) / 2) log2QI) qaeI)
          (Interval.log2 (Interval.ofNat (max 2 p.n)) prec)
        let ropI := RedCostModel.log2Add redI groverI prec
        { name := "qbkw_lpn", found := true, ropLog2 := ropI
        , memLog2 := some tableI, quantum := true
        , details := s!"Grover+QAE BKW: a={a}, b={b}, b_last={bLast}" }

/-- **Quantum Statistical Decoding 2.0 (`qsd2`)**:
Grover parity-check search + Quantum Amplitude Estimation (`1/ε` queries instead of `1/ε²`) +
Grover secret recovery (`|R|^{u/2}`). -/
def estimateQuantumSD2 (p : LPNParams) (prec : Nat := defaultPrec) : LPNAttackResult :=
  let cls := estimateSD2 p prec
  if !cls.found then failAttack "qsd2" true cls.details
  else
    -- Grover + QAE gives at best a square-root (`1/2` log-factor) speedup over classical SD 2.0
    let qRop := (Interval.scaleNonneg (1 / 2) cls.ropLog2).roundOut prec
    let qMem := cls.memLog2.map fun m => (Interval.scaleNonneg (1 / 2) m).roundOut prec
    { name := "qsd2", found := true, ropLog2 := qRop, memLog2 := qMem, quantum := true
    , details := "Grover+QAE " ++ cls.details }

/-! #### 3.14 Top-Level Estimator Entry Points (`estimateRough`, `estimateFull`, `estimateTight`, `estimateQuantum`) -/

def mkSummary (p : LPNParams) (mode : String) (quantumMode : Bool)
    (attacks : List LPNAttackResult) : LPNEstimateSummary :=
  let (bestAttack, bestRopLog2) := pickBestAttack attacks
  { params := p, mode, quantumMode, attacks, bestAttack, bestRopLog2 }

/-- **Rough LPN Estimation (`estimateRough`)**:
Evaluates Prange, Plain Gauss, LPN-BKW, and (when `modulus` is a ring) `LWYY24` Ring Halving. -/
def estimateRough (p : LPNParams) (prec : Nat := defaultPrec) : LPNEstimateSummary :=
  let base :=
    [ estimatePrange p prec
    , estimateGauss p prec
    , estimateLPNBKW p prec ]
  let attacks :=
    if p.modulus.isRing then base ++ [estimateRingHalving p false prec]
    else base
  mkSummary p "rough" false attacks

/-- **Full LPN Estimation (`estimateFull`)**:
Evaluates Gauss, Pooled Gauss, LPN-BKW, Prange, Stern–Dumer, BJMM, SD 2.0, and Ring Halving. -/
def estimateFull (p : LPNParams) (prec : Nat := defaultPrec) : LPNEstimateSummary :=
  let base :=
    [ estimateGauss p prec
    , estimatePooledGauss p prec
    , estimateLPNBKW p prec
    , estimatePrange p prec
    , estimateSternDumer p prec
    , estimateBJMM p prec
    , estimateSD2 p prec ]
  let attacks :=
    if p.modulus.isRing then base ++ [estimateRingHalving p false prec]
    else base
  mkSummary p "full" false attacks

/-- **Tight LPN Estimation (`estimateTight`)**:
Full suite + Both–May NN-ISD, Esser–Santini Regular ISD, Briaud–Øygarden Algebraic RSD,
Dual Attack 3.0 (`double-RLPN`), and LWE-Lattice uSVP crossover (when `q ≥ 3`). -/
def estimateTight (p : LPNParams) (prec : Nat := defaultPrec) : LPNEstimateSummary :=
  let base :=
    [ estimateGauss p prec
    , estimatePooledGauss p prec
    , estimateLPNBKW p prec
    , estimatePrange p prec
    , estimateSternDumer p prec
    , estimateBJMM p prec
    , estimateBothMay p prec
    , estimateSD2 p prec
    , estimateDual3 p prec ]
  let withReg :=
    if p.isRegular then base ++ [estimateRegularISD p prec, estimateAlgebraicRSD p prec]
    else base
  let withRing :=
    if p.modulus.isRing then withReg ++ [estimateRingHalving p false prec]
    else withReg
  let withLat :=
    if p.modulus.modulusSize ≥ 3 && p.m > p.n && p.n ≤ 2048 then
      withRing ++ [estimateLPNViaLattice p .MATZOV prec]
    else withRing
  mkSummary p "tight" false withLat

/-- **Quantum LPN Estimation (`estimateQuantum`)**:
Evaluates Quantum Prange (`CFS24`), Quantum Walk ISD (`KT17`), Quantum Sieving ISD (`EEL25`),
Quantum BKW, Quantum SD 2.0, and (when `modulus` is a ring) Quantum Ring Halving. -/
def estimateQuantum (p : LPNParams) (prec : Nat := defaultPrec) : LPNEstimateSummary :=
  let base :=
    [ estimateQuantumPrange p prec
    , estimateQuantumWalkISD p prec
    , estimateQuantumSieveISD p prec
    , estimateQuantumBKW p prec
    , estimateQuantumSD2 p prec ]
  let attacks :=
    if p.modulus.isRing then base ++ [estimateRingHalving p true prec]
    else base
  mkSummary p "quantum" true attacks

/-! ### 4. Kernel-Verified Globally Unbounded LPN Lower-Bound Certifiers (Pure `Nat`/`Rat`/`Interval`) -/

/-! #### 4A. Information-Theoretic / Gilbert–Varshamov Entropy Floor (`certifyInfoTheoreticLowerBound`) -/

/-- Certified pure-`Rat` lower bound on the information-theoretic entropy of an LPN instance
(in bits, halved for quantum Grover search), canonically evaluated on `pEff := p.effectiveCertParams`
with regular `𝔽₂` parity-eliminated dimension `kEff := pEff.regularElimDim`:
- Unlimited `pEff.m = 0`: `kEff · log₂ |R_eff|` only when `pEff.noise = .bernoulli tau` with `0 < tau < 1`, else `0`.
- Finite `pEff.m > pEff.n`: `min(kEff · log₂ |R_eff|, min(H_noise, (N - n) · log₂ |R_eff|))`, where:
  - `.exactWeight t`: `log₂ C(N, t) + t · log₂(|R_eff| - 1)`.
  - `.regularWeight t`: `(if ⌊N/t⌋ ≤ 1 then 0 else t · log₂(⌊N/t⌋)) + t · log₂(|R_eff| - 1)`.
  - `.bernoulli tau`: `N · (H₂(τ) + τ · log₂(|R_eff| - 1))`.
Adjusted by `1/2` when `quantum = true`. -/
def infoTheoreticLowerBoundRat (p : LPNParams) (quantum : Bool := false)
    (prec : Nat := 16) : Rat :=
  let pEff := p.effectiveCertParams
  let kEff := pEff.regularElimDim
  let q := pEff.modulus.modulusSize
  if kEff == 0 || q < 2 || prec < 10 then 0
  else
    let log2Q := pEff.modulus.log2ModulusInterval prec
    let log2Qm1 := pEff.modulus.log2NonzeroInterval prec
    let secretLo : Rat := (kEff : Rat) * log2Q.lo
    let rawLo : Rat :=
      if pEff.m == 0 then
        match pEff.noise with
        | .bernoulli tau =>
          if tau ≤ 0 || tau ≥ 1 then 0
          else secretLo
        | _ => 0
      else if pEff.m ≤ pEff.n then 0
      else
        let synCapLo : Rat := ((pEff.m - pEff.n : Nat) : Rat) * log2Q.lo
        let noiseLo : Rat :=
          match pEff.noise with
          | .exactWeight t =>
            if t == 0 || t > pEff.m then 0
            else (log2BinomInterval pEff.m t prec).lo + (t : Rat) * log2Qm1.lo
          | .regularWeight t =>
            if t == 0 || t > pEff.m then 0
            else
              let b := pEff.m / t
              if b ≤ 1 then (t : Rat) * log2Qm1.lo
              else (t : Rat) * (Interval.log2 (Interval.ofNat b) prec).lo + (t : Rat) * log2Qm1.lo
          | .bernoulli tau =>
            if tau ≤ 0 || tau ≥ 1 then 0
            else (pEff.m : Rat) * ((binaryEntropyInterval tau prec).lo + tau * log2Qm1.lo)
        min secretLo (min noiseLo synCapLo)
    let clamped := max 0 rawLo
    if quantum then clamped / 2 else clamped

/-- **Kernel-Certified Information-Theoretic Entropy Lower-Bound Checker (`decide +kernel`-ready)**:
Certifies `targetBits ≤ infoTheoreticEntropyReal p quantum` in O(1) kernel time on the canonically
projected instance `p.effectiveCertParams` with `regularElimDim`!
Formally proved sound over `ℝ` by `certifyInfoTheoreticLowerBound_sound` in `LPNTheory.lean`. -/
def certifyInfoTheoreticLowerBound (p : LPNParams) (targetBits : Rat)
    (quantum : Bool := false) (prec : Nat := 16) : Bool :=
  let pEff := p.effectiveCertParams
  if pEff.regularElimDim == 0 || pEff.modulus.modulusSize < 2 || prec < 10 then false
  else decide (targetBits ≤ infoTheoreticLowerBoundRat p quantum prec)

/-! #### 4B. Unbounded Prange / Regular-Prange ISD Lower Bound (`certifyPrangeUnbounded`) -/

/-- Certified pure-`Rat` lower bound on Prange / Regular-Prange ISD cost across **EVERY**
effective code length `N'`, canonically evaluated on `pEff := p.effectiveCertParams` with
`kEff := pEff.regularElimDim` (and conservative `ratFloor` weight `effT := pEff.expectedWeight`,
meaning random-weight instances are conditioned on `wt(e) ≥ effT`):
- Unlimited `pEff.m = 0` (`∀ N' > kEff`): `-kEff · log₂(1 - τ_eff)`.
- Finite `pEff.m > pEff.n`:
  - Regular over **ANY** prime field (`𝔽₂` OR `𝔽_p`, `∀ N' ∈ (kEff, pEff.m]`):
    `-effT · log₂(1 - kEff / pEff.m) - log₂ S_hi` (with `kEff = n - t` over `𝔽₂` and `kEff = n` over `𝔽_p`).
  - Exact / Bernoulli / projected ring (`∀ N' ∈ [kEff + effT, pEff.m]`):
    `log₂ C(pEff.m, effT) - log₂ C(pEff.m - kEff, effT) - log₂ S_hi` (antitone in `N'`).
Adjusted by `1/2` when `quantum = true`. -/
def prangeUnboundedLowerBoundRat (p : LPNParams) (quantum : Bool := false)
    (prec : Nat := 16) : Rat :=
  let pEff := p.effectiveCertParams
  let kEff := pEff.regularElimDim
  let q := pEff.modulus.modulusSize
  if kEff == 0 || q < 2 || prec < 10 then 0
  else
    let rawLo : Rat :=
      if pEff.m == 0 then
        let tau := pEff.noiseRate
        if tau ≤ 0 || tau ≥ 1 then 0
        else (kEff : Rat) * (Interval.neg (Interval.log2 (Interval.point (1 - tau)) prec)).lo
      else if pEff.m ≤ pEff.n then 0
      else
        let effT := pEff.expectedWeight
        if effT == 0 || effT > pEff.m then 0
        else
          let logSHi : Rat := (multiSolLog2IntervalEff pEff effT prec).hi
          if pEff.isRegular then
            let oneMinus : Rat := 1 - (kEff : Rat) / (pEff.m : Rat)
            if oneMinus ≤ 0 || oneMinus ≥ 1 then 0
            else (effT : Rat) * (Interval.neg (Interval.log2 (Interval.point oneMinus) prec)).lo - logSHi
          else if effT > pEff.m - kEff then 0
          else
            (log2BinomInterval pEff.m effT prec).lo -
              (log2BinomInterval (pEff.m - kEff) effT prec).hi - logSHi
    let clamped := max 0 rawLo
    if quantum then clamped / 2 else clamped

/-- **Kernel-Certified Unbounded Prange / Regular-Prange Lower-Bound Checker (`decide +kernel`-ready)**:
Certifies for **EVERY** valid effective code length `N'` on `pEff := p.effectiveCertParams`
(`∀ N' > kEff` when `m = 0`; `∀ N' ∈ (kEff, m]` when regular; `∀ N' ∈ [kEff + effT, m]` otherwise)
that Prange / Regular-Prange costs `≥ targetBits` (halved for `quantum = true`), automatically
applying canonical prime-factor projection (`ℤ_{2^λ}` / composite `ℤ_q → 𝔽_{p_min}`) and regular
`𝔽₂` parity elimination (`kEff = n - t`). Random-weight instances are conditioned on `wt(e) ≥ effT`
via conservative `ratFloor`.
Formally proved sound over `ℝ` by `certifyPrangeUnbounded_sound` in `LPNTheory.lean`. -/
def certifyPrangeUnbounded (p : LPNParams) (targetBits : Rat)
    (quantum : Bool := false) (prec : Nat := 16) : Bool :=
  let pEff := p.effectiveCertParams
  if pEff.regularElimDim == 0 || pEff.modulus.modulusSize < 2 || prec < 10 then false
  else decide (targetBits ≤ prangeUnboundedLowerBoundRat p quantum prec)

/-! #### 4C. Unbounded 2-List Stern/Dumer/Peters ISD & Representation-Safe Universal ISD Lower Bounds -/

/-- Certified lower bound on the **2-list Stern/Dumer/Peters ISD** cost (`isdLog2CostReal`,
inner work `≥ max(√W, W / q^ℓ)` where `W = C(kEff + ℓ, p) (q - 1)^p`) over a window block
`ℓ ∈ [ellLo, ellHi]` for fixed weight split `pw` (`pw ≤ kEff + ellLo`, `ellHi + (t - pw) ≤ N - kEff`). -/
def isdFiniteBlockLower (bigN kEff t pw ellLo ellHi : Nat) (logBinNtLo log2QLo log2QHi log2Qm1Lo logSHi : Rat)
    (quantum : Bool) (prec : Nat) : Rat :=
  let r := bigN - kEff
  let tp := t - pw
  if ellLo > ellHi || pw > kEff + ellLo || ellHi + tp > r then 0
  else
    let binWinHi : Rat := (log2BinomInterval (kEff + ellHi) pw prec).hi
    let binWinLo : Rat := (log2BinomInterval (kEff + ellLo) pw prec).lo
    let binRemHi : Rat := (log2BinomInterval (r - ellLo) tp prec).hi
    -- Floor 1: `invHit + (1/2) log₂ W = log₂ C(N, t) - (1/2) log₂ C(kEff + ℓ, p) - log₂ C(r - ℓ, t - p) + (p/2) log₂(q - 1) - log₂ S`
    let f1 : Rat := logBinNtLo - binWinHi / 2 - binRemHi + ((pw : Rat) / 2) * log2Qm1Lo - logSHi
    -- Floor 2: `invHit + log₂ W - ℓ log₂ q = log₂ C(N, t) - log₂ C(r - ℓ, t - p) + p log₂(q - 1) - ℓ log₂ q - log₂ S`
    let f2 : Rat := logBinNtLo - binRemHi + (pw : Rat) * log2Qm1Lo - (ellHi : Rat) * log2QHi - logSHi
    -- Floor 3: pure 2-list birthday floor `(1/2) log₂ C(kEff + ℓ, p) + (p/2) log₂(q - 1) - log₂ S`
    let f3 : Rat := binWinLo / 2 + ((pw : Rat) / 2) * log2Qm1Lo - logSHi
    let _ := log2QLo
    let cls := max 0 (max f1 (max f2 f3))
    if quantum then cls / 2 else cls

/-- Adaptive 1D bisection over `ℓ ∈ [ellLo, ellHi]` for a fixed `pw` (2-list Stern/Dumer/Peters ISD). -/
def isdCheckEllRange (bigN kEff t pw : Nat) (logBinNtLo log2QLo log2QHi log2Qm1Lo logSHi targetBits : Rat)
    (quantum : Bool) (prec : Nat) (ellLo ellHi : Nat) : Bool :=
  let rec go (lo hi : Nat) : Bool :=
    if lo > hi then true
    else
      let lb := isdFiniteBlockLower bigN kEff t pw lo hi logBinNtLo log2QLo log2QHi log2Qm1Lo logSHi quantum prec
      if targetBits ≤ lb then true
      else if lo = hi then false
      else
        let mid := (lo + hi) / 2
        go lo mid && go (mid + 1) hi
  termination_by hi - lo
  decreasing_by all_goals omega
  go ellLo ellHi

/-- Certified lower bound on the Bernoulli (unlimited `m = 0`) 2-list Stern/Dumer/Peters ISD cost
over `p ∈ [pLo, pHi]` (`pHi ≤ kEff`). -/
def isdBernoulliBlockLower (kEff : Nat) (negLog1mTauLo negLogTauLo log2Qm1Lo : Rat)
    (quantum : Bool) (prec : Nat) (pLo pHi : Nat) : Rat :=
  if pLo > pHi || pHi > kEff then 0
  else
    let half := kEff / 2
    let binHi : Rat :=
      if pHi ≤ half then (log2BinomInterval kEff pHi prec).hi
      else if pLo ≥ half then (log2BinomInterval kEff pLo prec).hi
      else (log2BinomInterval kEff half prec).hi
    let binLo : Rat := min (log2BinomInterval kEff pLo prec).lo (log2BinomInterval kEff pHi prec).lo
    -- Floor 1 (list work): `(1/2) log₂ C(kEff, p) + (p/2) log₂(q - 1)`
    let f1 : Rat := binLo / 2 + ((pLo : Rat) / 2) * log2Qm1Lo
    -- Floor 2 (hit + list): `(kEff - p) (-log₂(1 - τ)) + p (-log₂ τ) - (1/2) log₂ C(kEff, p) + (p/2) log₂(q - 1)`
    let f2 : Rat := ((kEff - pHi : Nat) : Rat) * negLog1mTauLo + (pLo : Rat) * negLogTauLo -
      binHi / 2 + ((pLo : Rat) / 2) * log2Qm1Lo
    let cls := max 0 (max f1 f2)
    if quantum then cls / 2 else cls

/-- Adaptive 1D bisection over `p ∈ [pLo, pHi]` for unlimited Bernoulli LPN (2-list ISD). -/
def isdCheckBernoulliPRange (kEff : Nat) (negLog1mTauLo negLogTauLo log2Qm1Lo targetBits : Rat)
    (quantum : Bool) (prec : Nat) (pLo pHi : Nat) : Bool :=
  let rec go (lo hi : Nat) : Bool :=
    if lo > hi then true
    else
      let lb := isdBernoulliBlockLower kEff negLog1mTauLo negLogTauLo log2Qm1Lo quantum prec lo hi
      if targetBits ≤ lb then true
      else if lo = hi then false
      else
        let mid := (lo + hi) / 2
        go lo mid && go (mid + 1) hi
  termination_by hi - lo
  decreasing_by all_goals omega
  go pLo pHi

/-- **Kernel-Certified Unbounded 2-List Stern/Dumer/Peters ISD Lower-Bound Checker (`decide +kernel`-ready)**:
Certifies the **2-list Stern/Dumer/Peters ISD** model (`C((k+ℓ)/2, p/2) ≤ √W`, inner work
`≥ max(√W, W / q^ℓ)`) on `pEff := p.effectiveCertParams` with `kEff := pEff.regularElimDim` across:
- Unlimited `pEff.m = 0`: ALL `pw ≤ kEff` and ALL `ell : ℕ`.
- Finite `pEff.m > pEff.n`: ALL `pw ∈ [0, effT]` (full weight range, NOT capped at `kEff`!) and ALL
  `ell ∈ [pw - kEff, (pEff.m - kEff) - (effT - pw)]` satisfying `pw ≤ kEff + ell` and
  `effT - pw ≤ (pEff.m - kEff) - ell`.
For representation-technique ISD (MMT / BJMM / Both–May) without the `√W` assumption, use
`certifyISDRepSafeUnbounded` below! Random-weight instances are conditioned on `wt(e) ≥ effT` (`ratFloor`).
Formally proved sound over `ℝ` by `certifyISDUnbounded_sound` in `LPNTheory.lean`. -/
def certifyISDUnbounded (p : LPNParams) (targetBits : Rat)
    (quantum : Bool := false) (prec : Nat := 16) : Bool :=
  let pEff := p.effectiveCertParams
  let kEff := pEff.regularElimDim
  let q := pEff.modulus.modulusSize
  if kEff == 0 || q < 2 || prec < 10 then false
  else if targetBits ≤ 0 then true
  else
    let log2Qm1Lo := (pEff.modulus.log2NonzeroInterval prec).lo
    if pEff.m == 0 then
      let tau := pEff.noiseRate
      if tau ≤ 0 || tau ≥ 1 then false
      else
        let negLog1mTauLo := (Interval.neg (Interval.log2 (Interval.point (1 - tau)) prec)).lo
        let negLogTauLo := (Interval.neg (Interval.log2 (Interval.point tau) prec)).lo
        isdCheckBernoulliPRange kEff negLog1mTauLo negLogTauLo log2Qm1Lo targetBits quantum prec 0 kEff
    else if pEff.m ≤ pEff.n then false
    else
      let effT := pEff.expectedWeight
      if effT == 0 || effT > pEff.m then false
      else
        let logBinNtLo := (log2BinomInterval pEff.m effT prec).lo
        let log2QI := pEff.modulus.log2ModulusInterval prec
        let logSHi := (multiSolLog2IntervalEff pEff effT prec).hi
        let rEff := pEff.m - kEff
        let halfK := kEff / 2
        let listFloorAt (pw : Nat) : Rat :=
          let cls := (log2BinomInterval kEff pw prec).lo / 2 + ((pw : Rat) / 2) * log2Qm1Lo - logSHi
          if quantum then max 0 cls / 2 else max 0 cls
        -- Sweep `pw = 0, 1, ..., effT`, discharging the entire high-`p` tail `[pw, effT]` in O(1)
        -- as soon as `effT ≤ kEff / 2` and `listFloorAt pw ≥ targetBits`!
        let rec sweepP (pw : Nat) : Bool :=
          if pw > effT then true
          else if effT ≤ halfK && targetBits ≤ listFloorAt pw then
            true
          else
            let tp := effT - pw
            let ellStart := pw - kEff
            let ellOk :=
              if tp > rEff || ellStart > rEff - tp then true
              else isdCheckEllRange pEff.m kEff effT pw logBinNtLo log2QI.lo log2QI.hi
                log2Qm1Lo logSHi targetBits quantum prec ellStart (rEff - tp)
            if !ellOk then false
            else sweepP (pw + 1)
        termination_by effT + 1 - pw
        decreasing_by omega
        sweepP 0

/-- Certified lower bound on the **representation-safe universal ISD** cost (`isdRepSafeLog2CostReal`,
NO `√W` assumption: replaces `√W` with `max(1, W / q^ℓ)` / `1 / P_hit(p, ℓ)`, lower-bounding
arbitrary representation ISD including MMT, BJMM, and Both–May!) over `ℓ ∈ [ellLo, ellHi]`. -/
def isdRepSafeFiniteBlockLower (bigN kEff t pw ellLo ellHi : Nat)
    (logBinNtLo log2QHi log2Qm1Lo logSHi : Rat) (quantum : Bool) (prec : Nat) : Rat :=
  let r := bigN - kEff
  let tp := t - pw
  if ellLo > ellHi || pw > kEff + ellLo || ellHi + tp > r then 0
  else
    let binWinHi : Rat := (log2BinomInterval (kEff + ellHi) pw prec).hi
    let binWinLo : Rat := (log2BinomInterval (kEff + ellLo) pw prec).lo
    let binRemHi : Rat := (log2BinomInterval (r - ellLo) tp prec).hi
    -- Floor 1: pure inverse hit probability `1 / P_hit(pw, ell)`
    let f1 : Rat := logBinNtLo - binWinHi - binRemHi - logSHi
    -- Floor 2: `(1 / P_hit(pw, ell)) * (W / q^ell)` (surviving collisions per hit)
    let f2 : Rat := logBinNtLo - binRemHi + (pw : Rat) * log2Qm1Lo - (ellHi : Rat) * log2QHi - logSHi
    -- Floor 3: pure surviving-collision output floor `W / (S * q^ell)`
    let f3 : Rat := binWinLo + (pw : Rat) * log2Qm1Lo - (ellHi : Rat) * log2QHi - logSHi
    let cls := max 0 (max f1 (max f2 f3))
    if quantum then cls / 2 else cls

/-- Adaptive 1D bisection over `ℓ ∈ [ellLo, ellHi]` for representation-safe universal ISD. -/
def isdRepSafeCheckEllRange (bigN kEff t pw : Nat)
    (logBinNtLo log2QHi log2Qm1Lo logSHi targetBits : Rat)
    (quantum : Bool) (prec : Nat) (ellLo ellHi : Nat) : Bool :=
  let rec go (lo hi : Nat) : Bool :=
    if lo > hi then true
    else
      let lb := isdRepSafeFiniteBlockLower bigN kEff t pw lo hi logBinNtLo log2QHi log2Qm1Lo logSHi quantum prec
      if targetBits ≤ lb then true
      else if lo = hi then false
      else
        let mid := (lo + hi) / 2
        go lo mid && go (mid + 1) hi
  termination_by hi - lo
  decreasing_by all_goals omega
  go ellLo ellHi

/-- Certified lower bound on the Bernoulli (`m = 0`) representation-safe universal ISD cost
(pure inverse hit probability `1 / P_hit(pw)` with NO `√W` assumption) over `p ∈ [pLo, pHi]`. -/
def isdRepSafeBernoulliBlockLower (kEff : Nat) (negLog1mTauLo negLogTauLo : Rat)
    (quantum : Bool) (prec : Nat) (pLo pHi : Nat) : Rat :=
  if pLo > pHi || pHi > kEff then 0
  else
    let half := kEff / 2
    let binHi : Rat :=
      if pHi ≤ half then (log2BinomInterval kEff pHi prec).hi
      else if pLo ≥ half then (log2BinomInterval kEff pLo prec).hi
      else (log2BinomInterval kEff half prec).hi
    let f1 : Rat := ((kEff - pHi : Nat) : Rat) * negLog1mTauLo + (pLo : Rat) * negLogTauLo - binHi
    let cls := max 0 f1
    if quantum then cls / 2 else cls

/-- Adaptive 1D bisection over `p ∈ [pLo, pHi]` for unlimited Bernoulli representation-safe ISD. -/
def isdRepSafeCheckBernoulliPRange (kEff : Nat) (negLog1mTauLo negLogTauLo targetBits : Rat)
    (quantum : Bool) (prec : Nat) (pLo pHi : Nat) : Bool :=
  let rec go (lo hi : Nat) : Bool :=
    if lo > hi then true
    else
      let lb := isdRepSafeBernoulliBlockLower kEff negLog1mTauLo negLogTauLo quantum prec lo hi
      if targetBits ≤ lb then true
      else if lo = hi then false
      else
        let mid := (lo + hi) / 2
        go lo mid && go (mid + 1) hi
  termination_by hi - lo
  decreasing_by all_goals omega
  go pLo pHi

/-- **Kernel-Certified Representation-Safe Universal ISD Lower-Bound Checker (`decide +kernel`-ready)**:
Certifies a **representation-safe** ISD lower bound (NO `√W` assumption; uses only
`max(1, W / q^ℓ) / P_hit(p, ℓ)`, lower-bounding Stern, Dumer, MMT, BJMM, Both–May, and arbitrary
depth-`d` representation trees!) across ALL `pw ∈ [0, effT]` and ALL collision windows `ell ≤ ellMax`
(satisfying `pw ≤ kEff + ell` and `effT - pw ≤ (pEff.m - kEff) - ell`).
Formally proved sound over `ℝ` by `certifyISDRepSafeUnbounded_sound` in `LPNTheory.lean`. -/
def certifyISDRepSafeUnbounded (p : LPNParams) (targetBits : Rat) (ellMax : Nat)
    (quantum : Bool := false) (prec : Nat := 16) : Bool :=
  let pEff := p.effectiveCertParams
  let kEff := pEff.regularElimDim
  let q := pEff.modulus.modulusSize
  if kEff == 0 || q < 2 || prec < 10 then false
  else if targetBits ≤ 0 then true
  else if pEff.m == 0 then
    let tau := pEff.noiseRate
    if tau ≤ 0 || tau ≥ 1 then false
    else
      let negLog1mTauLo := (Interval.neg (Interval.log2 (Interval.point (1 - tau)) prec)).lo
      let negLogTauLo := (Interval.neg (Interval.log2 (Interval.point tau) prec)).lo
      isdRepSafeCheckBernoulliPRange kEff negLog1mTauLo negLogTauLo targetBits quantum prec 0 kEff
  else if pEff.m ≤ pEff.n then false
  else
    let effT := pEff.expectedWeight
    if effT == 0 || effT > pEff.m then false
    else
      let logBinNtLo := (log2BinomInterval pEff.m effT prec).lo
      let log2QHi := (pEff.modulus.log2ModulusInterval prec).hi
      let log2Qm1Lo := (pEff.modulus.log2NonzeroInterval prec).lo
      let logSHi := (multiSolLog2IntervalEff pEff effT prec).hi
      let rEff := pEff.m - kEff
      let halfK := kEff / 2
      let repListFloorAt (pw : Nat) : Rat :=
        let cls := (log2BinomInterval kEff pw prec).lo + (pw : Rat) * log2Qm1Lo -
          (ellMax : Rat) * log2QHi - logSHi
        if quantum then max 0 cls / 2 else max 0 cls
      let rec sweepP (pw : Nat) : Bool :=
        if pw > effT then true
        else if effT ≤ halfK && targetBits ≤ repListFloorAt pw then
          true
        else
          let tp := effT - pw
          let ellStart := pw - kEff
          let ellEnd := min ellMax (rEff - tp)
          let ellOk :=
            if tp > rEff || ellStart > ellEnd then true
            else isdRepSafeCheckEllRange pEff.m kEff effT pw logBinNtLo log2QHi
              log2Qm1Lo logSHi targetBits quantum prec ellStart ellEnd
          if !ellOk then false
          else sweepP (pw + 1)
      termination_by effT + 1 - pw
      decreasing_by omega
      sweepP 0

/-! #### 4D. Unbounded Plain/LF1/LF2 LPN-BKW & Covering-Code BKW Lower Bounds -/

/-- Find the smallest `aCut ≥ 0` (bounded by `maxA`) such that `cQ · 2^{aCut + 1} · negLog2DeltaLo ≥ targetBits`. -/
def bkwFindACut (negLog2DeltaLo targetBits : Rat) (quantum : Bool) (maxA : Nat := 60) : Option Nat :=
  let rec go (a : Nat) (pow2 : Nat) : Option Nat :=
    if a > maxA then none
    else
      let cls := (pow2 : Rat) * negLog2DeltaLo
      let eff := if quantum then cls / 2 else cls
      if targetBits ≤ eff then some a
      else go (a + 1) (2 * pow2)
  termination_by maxA + 1 - a
  decreasing_by omega
  go 0 2

/-- **Kernel-Certified Unbounded Plain/LF1/LF2 LPN-BKW Lower-Bound Checker (`decide +kernel`-ready)**:
Globally certifies plain/LF1/LF2 BKW on `pEff := p.effectiveCertParams` with `kEff := pEff.regularElimDim`
across **ALL** BKW step counts `a ≥ 0` and **ALL** block widths `b ≥ 1` covering `kEff` coordinates
(`kEff ≤ (a + 1) * b`, including `a = 0` direct FWHT `kEff ≤ b`!) that
`c_Q · log₂(|R_eff|^b + |δ|^{-2^{a+1}}) ≥ targetBits`!
For Bogos–Vaudenay (`BV16`) covering-code BKW compressing the final block, use
`certifyLPNCoveringBKWUnbounded` below!
Formally proved sound over `ℝ` by `certifyLPNBKWUnbounded_sound` in `LPNTheory.lean`. -/
def certifyLPNBKWUnbounded (p : LPNParams) (targetBits : Rat)
    (quantum : Bool := false) (prec : Nat := 16) : Bool :=
  let pEff := p.effectiveCertParams
  let kEff := pEff.regularElimDim
  let q := pEff.modulus.modulusSize
  let tau := pEff.noiseRate
  if kEff == 0 || q < 2 || tau ≤ 0 || prec < 10 then false
  else if targetBits ≤ 0 then true
  else
    let delta := lpnBiasRat q tau
    if delta ≤ 0 || delta ≥ 1 then false
    else
      let log2QLo := (pEff.modulus.log2ModulusInterval prec).lo
      let negLog2DeltaLo := (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo
      if log2QLo ≤ 0 || negLog2DeltaLo ≤ 0 then false
      else
        match bkwFindACut negLog2DeltaLo targetBits quantum 60 with
        | none => false
        | some aCut =>
          -- For every `a ≥ aCut`, `cQ * 2^{a+1} * negLog2Delta ≥ targetBits` automatically!
          -- Check every `0 ≤ a < aCut` with `bMin = ⌈kEff / (a + 1)⌉ = (kEff + a) / (a + 1)`:
          let rec checkSmallA (a : Nat) (pow2 : Nat) : Bool :=
            if a ≥ aCut then true
            else
              let bMin : Nat := (kEff + a) / (a + 1)
              let cls := max ((bMin : Rat) * log2QLo) ((pow2 : Rat) * negLog2DeltaLo)
              let eff := if quantum then cls / 2 else cls
              if targetBits ≤ eff then checkSmallA (a + 1) (2 * pow2)
              else false
          termination_by aCut - a
          decreasing_by omega
          checkSmallA 0 2

/-- Certified pure-`Rat` lower bound on the `q`-ary covering-code compression factor
`max(0, log₂ q - H₂(ρ) - ρ · log₂(q - 1))` (specializing to `1 - H₂(ρ)` over `𝔽₂`). -/
def qAryCompressionLower (mod : LPNModulus) (rho : Rat) (prec : Nat := 16) : Rat :=
  let q := mod.modulusSize
  if q < 2 then 0
  else if rho ≤ 0 then (mod.log2ModulusInterval prec).lo
  else
    let rhoMax : Rat := ((q - 1 : Nat) : Rat) / (q : Rat)
    if rho ≥ rhoMax then 0
    else
      max 0 ((mod.log2ModulusInterval prec).lo - (binaryEntropyInterval rho prec).hi -
        rho * (mod.log2NonzeroInterval prec).hi)

/-- Adaptive 1D bisection over covering-code distortion radius `ρ ∈ [rhoLo, rhoHi]` for fixed
`(rem, pow2 = 2^{a+1})`, exploiting antitonicity of `qAryCompression` and monotonicity of
covering-code sample bias `(2^{a+1} + 2 ρ · rem) (-log₂ δ)`. -/
def bkwCoveringCheckRho (mod : LPNModulus) (rem pow2 : Nat) (negLog2DeltaLo effTarget : Rat)
    (prec : Nat) (rhoLo rhoHi : Rat) (fuel : Nat := 24) : Bool :=
  let rec go (lo hi : Rat) : Nat → Bool
    | 0 =>
      let fwhtLo := (rem : Rat) * qAryCompressionLower mod hi prec
      let sampLo := ((pow2 : Rat) + 2 * lo * (rem : Rat)) * negLog2DeltaLo
      decide (effTarget ≤ max fwhtLo sampLo)
    | f + 1 =>
      let fwhtLo := (rem : Rat) * qAryCompressionLower mod hi prec
      let sampLo := ((pow2 : Rat) + 2 * lo * (rem : Rat)) * negLog2DeltaLo
      if effTarget ≤ max fwhtLo sampLo then true
      else
        let mid := (lo + hi) / 2
        go lo mid f && go mid hi f
  go rhoLo rhoHi fuel

/-- **Kernel-Certified Unbounded Covering-Code BKW Lower-Bound Checker (`BV16`, `decide +kernel`-ready)**:
Globally certifies Bogos–Vaudenay (`2016/288`) covering-code BKW on `pEff := p.effectiveCertParams`
with `kEff := pEff.regularElimDim` across **ALL** BKW step counts `a ≥ 0`, **ALL** block widths
`b ≥ 0`, and **ALL** real covering-code distortion radii `ρ ≥ 0` (compressing the remaining
`rem = kEff - a * b` coordinates by `log₂ q - H₂(ρ) - ρ log₂(q - 1)` — i.e., `1 - H₂(ρ)` over `𝔽₂` —
at exact normal-form covering-code bias penalty `δ^{2 · ρ · rem}`)!
Formally proved sound over `ℝ` by `certifyLPNCoveringBKWUnbounded_sound` in `LPNTheory.lean`. -/
def certifyLPNCoveringBKWUnbounded (p : LPNParams) (targetBits : Rat)
    (quantum : Bool := false) (prec : Nat := 16) : Bool :=
  let pEff := p.effectiveCertParams
  let kEff := pEff.regularElimDim
  let q := pEff.modulus.modulusSize
  let tau := pEff.noiseRate
  if kEff == 0 || q < 2 || tau ≤ 0 || prec < 10 then false
  else if targetBits ≤ 0 then true
  else
    let delta := lpnBiasRat q tau
    if delta ≤ 0 || delta ≥ 1 then false
    else
      let log2QLo := (pEff.modulus.log2ModulusInterval prec).lo
      let negLog2DeltaLo := (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo
      if log2QLo ≤ 0 || negLog2DeltaLo ≤ 0 then false
      else
        let effTarget : Rat := if quantum then 2 * targetBits else targetBits
        let rhoMax : Rat := ((q - 1 : Nat) : Rat) / (q : Rat)
        let bCut : Nat := (Interval.ratCeil (effTarget / log2QLo)).toNat
        match bkwFindACut negLog2DeltaLo targetBits quantum 60 with
        | none => false
        | some aCut =>
          -- For every `a ≥ aCut`, `2^{a+1} * negLog2Delta ≥ effTarget` automatically!
          -- For `a = 0`: `rem = kEff`, check all `ρ ∈ [0, rhoMax]`.
          -- For `1 ≤ a < aCut`: any `b ≥ bCut` satisfies `b * log₂ q ≥ effTarget`; any `b < bCut`
          -- has `rem ≥ kEff - a * (bCut - 1)`, so checking `remMin` discharges ALL `b < bCut` & ALL `ρ ≥ 0`!
          let rec checkSmallA (a : Nat) (pow2 : Nat) : Bool :=
            if a ≥ aCut then true
            else
              let remMin : Nat :=
                if a == 0 then kEff
                else if bCut ≤ 1 then kEff
                else kEff - a * (bCut - 1)
              if bkwCoveringCheckRho pEff.modulus remMin pow2 negLog2DeltaLo effTarget prec 0 rhoMax 24 then
                checkSmallA (a + 1) (2 * pow2)
              else false
          termination_by aCut - a
          decreasing_by omega
          checkSmallA 0 2

/-! #### 4E. Unbounded Statistical Decoding 2.0 Lower Bound (`certifySD2Unbounded`) -/

/-- Certified lower bound on `sd2Log2CostReal` over a 2D box `[uLo, uHi] × [wLo, wHi]`
(`uHi ≤ kEff`, `1 ≤ wLo ≤ wHi`), taking pre-projected `(mEff, kEff)`:
- Unlimited `mEff = 0`:
  `C_gen(u, w) = (kEff - u) log₂ q / (1 + Nat.log2 w)`,
  `cls = max C_gen (max (u log₂ q) (2 w (-log₂ δ)))` (parallel/sequential `max`, NOT `+`!).
- Finite `mEff > n`:
  `C_gen(u, w) = max(0, (kEff - u) log₂ q - log₂ C(mEff - u, w) - w log₂(q - 1))`,
  `cls = max (u log₂ q) (C_gen + 2 w (-log₂ δ))` (existence deficit adds ONLY to parity-check branch!). -/
def sd2BoxCostLower (mEff kEff : Nat) (log2QLo log2Qm1Hi negLog2DeltaLo : Rat)
    (quantum : Bool) (prec : Nat) (uLo uHi wLo wHi : Nat) : Rat :=
  if uLo > uHi || wLo > wHi || uHi > kEff || wLo == 0 then 0
  else
    let fftLo : Rat := (uLo : Rat) * log2QLo
    let sampLo : Rat := ((2 * wLo : Nat) : Rat) * negLog2DeltaLo
    let cls : Rat :=
      if mEff == 0 then
        let kDiv : Nat := 1 + Nat.log2 wHi
        let genLo : Rat := ((kEff - uHi : Nat) : Rat) * log2QLo / (kDiv : Rat)
        max genLo (max fftLo sampLo)
      else if mEff ≤ kEff then 0
      else
        let nMax : Nat := mEff - uLo
        let halfNMax : Nat := nMax / 2
        let binHi : Rat :=
          if wHi ≤ halfNMax then (log2BinomInterval nMax wHi prec).hi
          else if wLo ≥ halfNMax && wLo ≤ nMax then (log2BinomInterval nMax wLo prec).hi
          else (nMax : Rat)
        let genLo : Rat := max 0 (((kEff - uHi : Nat) : Rat) * log2QLo - binHi - (wHi : Rat) * log2Qm1Hi)
        max fftLo (genLo + sampLo)
    if quantum then cls / 2 else cls

/-- Adaptive 2D quadtree bisection over `[uLo, uHi] × [wLo, wHi]` for `certifySD2Unbounded`.
For finite `mEff > 0`, boxes with `wLo > mEff - uLo` contain NO valid `(u, w)` with `w ≤ mEff - u`
and are pruned immediately! -/
def sd2Check2DBox (mEff kEff : Nat) (log2QLo log2Qm1Hi negLog2DeltaLo targetBits : Rat)
    (quantum : Bool) (prec : Nat) (uLo uHi wLo wHi : Nat) : Bool :=
  let rec go (loU hiU loW hiW : Nat) : Bool :=
    if loU > hiU ∨ loW > hiW then true
    else if mEff > 0 && loW > mEff - loU then true
    else
      let lb := sd2BoxCostLower mEff kEff log2QLo log2Qm1Hi negLog2DeltaLo quantum prec loU hiU loW hiW
      if targetBits ≤ lb then true
      else if hiU - loU ≥ hiW - loW then
        if loU = hiU then false
        else
          let midU := (loU + hiU) / 2
          go loU midU loW hiW && go (midU + 1) hiU loW hiW
      else
        let midW := (loW + hiW) / 2
        go loU hiU loW midW && go loU hiU (midW + 1) hiW
  termination_by (hiU - loU) + (hiW - loW)
  decreasing_by all_goals omega
  go uLo uHi wLo wHi

/-- **Kernel-Certified Unbounded Statistical Decoding 2.0 Lower-Bound Checker (`decide +kernel`-ready)**:
Globally certifies on `pEff := p.effectiveCertParams` with `kEff := pEff.regularElimDim` across
**ALL** FFT split dimensions `u ∈ [0, kEff]` and **ALL** valid parity-check weights `w ≥ 1`
(with `w ≤ pEff.m - u` when `pEff.m > 0`) that `sd2Log2CostReal p u w quantum ≥ targetBits`!
Discharges `u ≥ uCut` and `w ≥ wCut` in O(1), and adaptively bisects the remaining bounded 2D box
in milliseconds inside Lean's kernel!
Formally proved sound over `ℝ` by `certifySD2Unbounded_sound` in `LPNTheory.lean`. -/
def certifySD2Unbounded (p : LPNParams) (targetBits : Rat)
    (quantum : Bool := false) (prec : Nat := 16) : Bool :=
  let pEff := p.effectiveCertParams
  let kEff := pEff.regularElimDim
  let q := pEff.modulus.modulusSize
  let tau := pEff.noiseRate
  if kEff == 0 || q < 2 || tau ≤ 0 || prec < 10 then false
  else if pEff.m > 0 && pEff.m ≤ pEff.n then false
  else if targetBits ≤ 0 then true
  else
    let delta := lpnBiasRat q tau
    if delta ≤ 0 || delta ≥ 1 then false
    else
      let log2QLo := (pEff.modulus.log2ModulusInterval prec).lo
      let log2Qm1Hi := (pEff.modulus.log2NonzeroInterval prec).hi
      let negLog2DeltaLo := (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo
      if log2QLo ≤ 0 || negLog2DeltaLo ≤ 0 then false
      else
        let effTarget : Rat := if quantum then 2 * targetBits else targetBits
        let uCut : Nat := (Interval.ratCeil (effTarget / log2QLo)).toNat
        let wCut : Nat := (Interval.ratCeil (effTarget / (2 * negLog2DeltaLo))).toNat
        if uCut == 0 || wCut ≤ 1 then true
        else
          let uMax := min kEff (uCut - 1)
          let wMax := if pEff.m == 0 then wCut - 1 else min pEff.m (wCut - 1)
          if wMax == 0 then true
          else sd2Check2DBox pEff.m kEff log2QLo log2Qm1Hi negLog2DeltaLo targetBits quantum prec 0 uMax 1 wMax

/-! #### 4F. Binomial Chernoff Lower-Tail Weight Wrapper (`certifyBinomLowerTailBound`, `certifyRandomWeightLPN`) -/

/-- Certified pure-`Rat` `Interval` lower bound on `-log₂ Pr[Bin(N, τ) ≤ t0]` via the exact
multiplicative KL-divergence Chernoff bound:
- `0` when `N = 0`, `τ ∉ (0, 1)`, or `t0 ≥ N · τ`.
- `-N · log₂(1 - τ)` when `t0 = 0` (exact `Pr[Bin(N, τ) ≤ 0] = (1 - τ)^N`).
- `N · D_KL(t0/N ‖ τ) / ln 2 = t0 · log₂((t0/N) / τ) + (N - t0) · log₂((1 - t0/N) / (1 - τ))`
  when `0 < t0 < N · τ`.
Uses adaptive internal precision `prec + Nat.log2 N + 4` so multiplying by `N` preserves full
accuracy even for `N = 10^7` inside `decide +kernel`. -/
def binomKLChernoffNegLog2Lower (N t0 : Nat) (tau : Rat) (prec : Nat := 16) : Rat :=
  if N == 0 || tau ≤ 0 || tau ≥ 1 then 0
  else if (t0 : Rat) ≥ (N : Rat) * tau then 0
  else
    let effPrec := prec + Nat.log2 N + 4
    if t0 == 0 then
      max 0 ((N : Rat) * (Interval.neg (Interval.log2 (Interval.point (1 - tau)) effPrec)).lo)
    else
      let p0 : Rat := (t0 : Rat) / (N : Rat)
      let r1 : Rat := p0 / tau
      let r2 : Rat := (1 - p0) / (1 - tau)
      let term1 : Rat := (t0 : Rat) * (Interval.log2 (Interval.point r1) effPrec).lo
      let term2 : Rat := ((N - t0 : Nat) : Rat) * (Interval.log2 (Interval.point r2) effPrec).lo
      max 0 (term1 + term2)

/-- **Kernel-Certified Binomial Lower-Tail KL-Chernoff Checker (`decide +kernel`-ready)**:
Certifies `Pr[Bin(N, τ) ≤ t0] ≤ 2^{-targetTailBits}` via `binomKLChernoffNegLog2Lower`.
Formally proved sound over `ℝ` by `certifyBinomLowerTailBound_sound` in `LPNTheory.lean`. -/
def certifyBinomLowerTailBound (N t0 : Nat) (tau targetTailBits : Rat) (prec : Nat := 16) : Bool :=
  decide (0 < tau) && decide (tau < 1) && decide ((t0 : Rat) < (N : Rat) * tau) &&
    decide (targetTailBits ≤ binomKLChernoffNegLog2Lower N t0 tau prec)

/-- Binary-search the largest integer weight floor `t0 < N · τ` satisfying
`certifyBinomLowerTailBound N t0 tau targetTailBits prec` (returns `0` if even `t0 = 0` fails). -/
def findCertifiedWeightFloor (N : Nat) (tau targetTailBits : Rat) (prec : Nat := 16) : Nat :=
  if N == 0 || tau ≤ 0 || tau ≥ 1 then 0
  else
    let mu : Rat := (N : Rat) * tau
    let fl : Nat := (Interval.ratFloor mu).toNat
    let hi0 : Nat := if (fl : Rat) < mu then fl else fl - 1
    if !certifyBinomLowerTailBound N 0 tau targetTailBits prec then 0
    else if certifyBinomLowerTailBound N hi0 tau targetTailBits prec then hi0
    else
      let rec go (lo hi : Nat) : Nat :=
        if lo ≥ hi then lo
        else
          let mid := (lo + hi + 1) / 2
          if certifyBinomLowerTailBound N mid tau targetTailBits prec then
            go mid hi
          else
            go lo (mid - 1)
      termination_by hi - lo
      decreasing_by all_goals omega
      go 0 hi0

/-- Extract the exact binomial weight distribution `(N_bin, τ_bin)` of the effective noise vector
after canonical ring/composite projection (`p.effectiveCertParams`), for finite-sample (`p.m > 0`)
random-weight LPN instances:
- Finite-sample Bernoulli (`p.noise = .bernoulli τ`): returns `some (p.m, τ_eff)` (covering both
  prime-field Bernoulli `Bin(m, τ)` and ring/composite-projected Bernoulli `Bin(m, f · τ)`).
- Ring/composite-projected exact or regular weight (`p.noise = .exactWeight t` or `.regularWeight t`
  on a power-of-two ring `ℤ_{2^λ}` with `λ ≥ 2` or composite modulus `ℤ_q`): returns `some (t, f)`
  for the exact `LWYY24` ring-projected weight distribution `Bin(t, f)`.
- Deterministic prime-field exact/regular weight or unlimited `p.m = 0`: returns `none`. -/
def randomWeightBinomParams (p : LPNParams) : Option (Nat × Rat) :=
  if p.m == 0 then none
  else
    let pEff := p.effectiveCertParams
    match p.noise with
    | .bernoulli _ =>
      match pEff.noise with
      | .bernoulli tauEff => some (p.m, tauEff)
      | _ => none
    | .exactWeight t | .regularWeight t =>
      match p.modulus with
      | .f2 => none
      | .pow2Ring bits =>
        if bits ≥ 2 then some (t, p.modulus.ringHalvingFactor)
        else none
      | .generalMod q | .primeField q =>
        if q < 2 || q == 2 then none
        else
          let pMin := smallestPrimeFactor q
          if pMin == q then none
          else
            let factor : Rat :=
              if pMin ≥ 2 && q % pMin == 0 then
                ((q - q / pMin : Nat) : Rat) / ((q - 1 : Nat) : Rat)
              else 1 / 2
            some (t, factor)

/-- Convenience wrapper for CLI `--tail-bits`: extracts `(N_bin, τ_bin)` via `randomWeightBinomParams`
and returns `some t0` for the tightest certified weight floor passing `certifyBinomLowerTailBound`
at `targetTailBits` (or `none` if deterministic, unlimited, or infeasible). -/
def findCertifiedWeightFloorForParams (p : LPNParams) (targetTailBits : Rat)
    (prec : Nat := 16) : Option Nat :=
  match randomWeightBinomParams p with
  | none => none
  | some (bigN, tau) =>
    let t0 := findCertifiedWeightFloor bigN tau targetTailBits prec
    if certifyBinomLowerTailBound bigN t0 tau targetTailBits prec then some t0 else none

/-- **Kernel-Certified Random-Weight LPN Wrapper (`decide +kernel`-ready)**:
Certifies BOTH:
1. The random noise weight `W ~ Bin(N_bin, τ_bin)` (finite Bernoulli `Bin(m, τ_eff)` or `LWYY24`
   ring-projected `Bin(t, f)`) satisfies `Pr[W ≤ t0] ≤ 2^{-targetTailBits}` via KL-Chernoff; AND
2. The conditioned exact-weight instance `pCond := { p.effectiveCertParams with noise := .exactWeight t0 }`
   passes `certifyPrangeUnbounded` (and optionally `certifyISDUnbounded` / `certifyISDRepSafeUnbounded`)
   at `targetBits`!
Formally proved sound over `ℝ` by `certifyRandomWeightLPN_sound` in `LPNTheory.lean`. -/
def certifyRandomWeightLPN (p : LPNParams) (t0 : Nat) (targetBits targetTailBits : Rat)
    (quantum : Bool := false) (includeISD : Bool := true) (includeRepSafe : Bool := false)
    (ellMax : Nat := 64) (prec : Nat := 16) : Bool :=
  match randomWeightBinomParams p with
  | none => false
  | some (bigN, tau) =>
    let pCond : LPNParams := { p.effectiveCertParams with noise := .exactWeight t0 }
    certifyBinomLowerTailBound bigN t0 tau targetTailBits prec &&
    certifyPrangeUnbounded pCond targetBits quantum prec &&
    (if includeISD then certifyISDUnbounded pCond targetBits quantum prec else true) &&
    (if includeRepSafe then certifyISDRepSafeUnbounded pCond targetBits ellMax quantum prec else true)

end FormalProof4FHE.LWE.Estimator.LPN
