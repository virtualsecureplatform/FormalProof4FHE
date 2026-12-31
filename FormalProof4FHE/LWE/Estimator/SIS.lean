/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Interval
public import FormalProof4FHE.LWE.Estimator.Parameters
public import FormalProof4FHE.LWE.Estimator.Reduction
public import FormalProof4FHE.LWE.Estimator.Prob
public import FormalProof4FHE.LWE.Estimator.Simulator

@[expose] public section

/-!
# Short Integer Solution (SIS) Attack Estimators and Kernel-Certified Unbounded Lower Bounds

Pure `Std`-only implementation matching `lattice-estimator/estimator/sis*.py` with 100% parity,
extended with kernel-reducible (`decide +kernel`) globally unbounded security lower-bound checkers
across all 31 lattice-reduction cost models (`RedCostModel`):

1. **Parameters & Presets**: `SISNorm`, `SISParams`, `SISParams.effectiveM`, and the 8 standard
   NIST PQC signature presets in `SISPresets` (`Dilithium2/3/5_MSIS_WkUnf`, `Dilithium2/3/5_MSIS_StrUnf`,
   `Falcon512_Unf`, `Falcon1024_Unf`), plus `lookupPreset` and `allPresets`.
2. **Concrete Estimators**:
   - `estimateEuclidean`: Euclidean (`ℓ₂`) SIS lattice reduction (`sis_lattice.py`), including
     optimal dimension `d`, root-Hermite inversion `betaf`, and `min(√(n ln q), √d · q^{n/d})` predicate.
   - `estimateInfinity`: Infinity (`ℓ_∞`) SIS lattice reduction (`sis_lattice.py`), with both
     non-Dilithium (`√d · β ≤ q`) and Dilithium (`√d · β > q`) analyses across `GSA`, `LGSA`,
     `CN11`, and `ZGSA` basis-shape simulators.
   - `estimateLargeNorm`: Ducas–Espitau–Postlethwaite (`CRYPTO 2023`, `sis_large_norm.py`)
     large-norm (`β > q`) `q`-ary lifting attack with both terminal-sieve (`√(4/3) q`) and
     on-the-fly (`√2 q`) lifting strategies, plus both fast Bahadur–Rao saddlepoint
     (`log2LiftProportionFloat`) and exact discrete convolution (`log2LiftProportionExactFloat`).
   - `estimateRough`, `estimateFull`, `estimateTight`: high-level entry points integrating
     `sis_lattice`, `sis_large_norm`, `Simulator.estimateSplitSieve`, and `Simulator.estimateWagnerSIS`.
3. **Kernel-Certified Unbounded Lower-Bound Checkers** (pure `Rat` `Interval`, zero `Float`,
   formally proved sound over `ℝ` in `FormalProof4FHE.LWE.Estimator.SISTheory`):
   - `certifyEuclideanUnbounded` (AM-GM optimal-dimension inequality, bounded or unbounded `m`)
   - `certifyEuclideanProvableUnbounded` (Blichfeldt–Stirling non-asymptotic, GH-free & GSA-free)
   - `certifyInfinityUnbounded` (`∀ β ≥ 2, ∀ ζ < m - n` under GSA via certified `Interval.erf`)
   - `log2LiftChernoffUpper` & `certifyLargeNormUnbounded` (exact finite-cube discrete Chernoff bound).
-/

namespace FormalProof4FHE.LWE.Estimator.SIS

/-! ### 1. SIS Norms, Parameters, and Named Scheme Presets -/

/-- Norm used to measure admissibility of a Short Integer Solution (`ℓ₂` or `ℓ_∞`). -/
inductive SISNorm where
  | l2
  | linf
  deriving Repr, BEq, DecidableEq

/-- Basis-shape simulator selection for SIS attacks (`GSA`, `LGSA`, `CN11`, `ZGSA`). -/
inductive SISShapeModel where
  | gsa
  | lgsa
  | cn11
  | zgsa
  deriving Repr, BEq, DecidableEq

namespace SISShapeModel

def name : SISShapeModel → String
  | .gsa => "GSA"
  | .lgsa => "LGSA"
  | .cn11 => "CN11"
  | .zgsa => "ZGSA"

end SISShapeModel

/-- Parameters of a Short Integer Solution (`SIS`) instance `(n, q, lengthBound, m, norm)`. -/
structure SISParams where
  /-- Length of the SIS output (`A ∈ Z_q^{n × m}`). -/
  n : Nat
  /-- Modulus `q`. -/
  q : Nat
  /-- Admissible solution norm bound `β` (in the norm specified by `norm`). -/
  lengthBound : Rat
  /-- Number of SIS input columns `m` (`none` = auto-computed by `effectiveM`). -/
  m : Option Nat := none
  /-- Norm measuring solution length (`.l2` or `.linf`). -/
  norm : SISNorm := .l2
  /-- Human-readable preset / instance tag. -/
  tag : String := ""
  deriving Repr, BEq

/-- Effective number of SIS columns `m`, matching `sis_parameters.py:20-26`:
- If `p.m = some mv` with `mv > 0`, returns `mv`.
- Else for `.linf`: `2 * ⌈n * log_{2 β + 1}(q)⌉`.
- Else for `.l2`: `2 * ⌈n * log₂(q)⌉`.
Implemented purely in `Nat`/`Rat` (zero `Float`) so it reduces cleanly inside Lean's kernel. -/
def SISParams.effectiveM (p : SISParams) : Nat :=
  match p.m with
  | some mv => if mv > 0 then mv else 2 * p.n
  | none =>
    if p.q ≤ 1 || p.n == 0 then 2 * p.n
    else
      match p.norm with
      | .l2 =>
        let k2 := Nat.log2 p.q
        if 2 ^ k2 == p.q then
          2 * (p.n * k2)
        else
          let val := Interval.scaleNonneg (p.n : Rat) (Interval.log2 (Interval.ofNat p.q) 24)
          2 * (Interval.ratCeil val.hi).toNat
      | .linf =>
        let base : Rat := 2 * p.lengthBound + 1
        if base ≤ 1 then 2 * p.n
        else
          let num := Interval.scaleNonneg (p.n : Rat) (Interval.logRat (p.q : Rat) 24)
          let den := Interval.logRat base 24
          if den.lo ≤ 0 then 2 * p.n
          else
            let ratio := Interval.divPos num den 24
            let cLo := Interval.ratCeil ratio.lo
            let cHi := Interval.ratCeil ratio.hi
            if cLo == cHi then 2 * cHi.toNat
            else
              let num32 := Interval.scaleNonneg (p.n : Rat) (Interval.logRat (p.q : Rat) 32)
              let den32 := Interval.logRat base 32
              let ratio32 := Interval.divPos num32 den32 32
              2 * (Interval.ratCeil ratio32.hi).toNat

/-- Return a copy of `SISParams` with optional updated fields. -/
def SISParams.updated (p : SISParams) (n : Option Nat := none) (q : Option Nat := none)
    (lengthBound : Option Rat := none) (m : Option (Option Nat) := none)
    (norm : Option SISNorm := none) (tag : Option String := none) : SISParams :=
  { n := n.getD p.n
  , q := q.getD p.q
  , lengthBound := lengthBound.getD p.lengthBound
  , m := m.getD p.m
  , norm := norm.getD p.norm
  , tag := tag.getD p.tag }

/-! #### Named SIS Scheme Presets (exact values from `lattice-estimator/estimator/schemes.py`) -/

namespace SISPresets

/-- Dilithium-2 Weak Unforgeability MSIS (`n=1024, q=8380417, β=350209, m=2304, norm=∞`). -/
def Dilithium2_MSIS_WkUnf : SISParams :=
  { n := 256 * 4
  , q := 8380417
  , lengthBound := max (2 ^ 17 - 78) (2 * ((8380417 - 1) / 88) + 1 + 2 ^ 12 * 39)
  , m := some (256 * (4 + 4 + 1))
  , norm := .linf
  , tag := "Dilithium2_MSIS_WkUnf" }

/-- Dilithium-2 Strong Unforgeability MSIS (`n=1024, q=8380417, β=380930, m=2048, norm=∞`). -/
def Dilithium2_MSIS_StrUnf : SISParams :=
  { n := 256 * 4
  , q := 8380417
  , lengthBound := max (2 * (2 ^ 17 - 78)) (4 * ((8380417 - 1) / 88) + 2)
  , m := some (256 * (4 + 4))
  , norm := .linf
  , tag := "Dilithium2_MSIS_StrUnf" }

/-- Dilithium-3 Weak Unforgeability MSIS (`n=1536, q=8380417, β=724481, m=3072, norm=∞`). -/
def Dilithium3_MSIS_WkUnf : SISParams :=
  { n := 256 * 6
  , q := 8380417
  , lengthBound := max (2 ^ 19 - 196) (2 * ((8380417 - 1) / 32) + 1 + 2 ^ 12 * 49)
  , m := some (256 * (6 + 5 + 1))
  , norm := .linf
  , tag := "Dilithium3_MSIS_WkUnf" }

/-- Dilithium-3 Strong Unforgeability MSIS (`n=1536, q=8380417, β=1048184, m=2816, norm=∞`). -/
def Dilithium3_MSIS_StrUnf : SISParams :=
  { n := 256 * 6
  , q := 8380417
  , lengthBound := max (2 * (2 ^ 19 - 196)) (4 * ((8380417 - 1) / 32) + 2)
  , m := some (256 * (6 + 5))
  , norm := .linf
  , tag := "Dilithium3_MSIS_StrUnf" }

/-- Dilithium-5 Weak Unforgeability MSIS (`n=2048, q=8380417, β=769537, m=4096, norm=∞`). -/
def Dilithium5_MSIS_WkUnf : SISParams :=
  { n := 256 * 8
  , q := 8380417
  , lengthBound := max (2 ^ 19 - 120) (2 * ((8380417 - 1) / 32) + 1 + 2 ^ 12 * 60)
  , m := some (256 * (8 + 7 + 1))
  , norm := .linf
  , tag := "Dilithium5_MSIS_WkUnf" }

/-- Dilithium-5 Strong Unforgeability MSIS (`n=2048, q=8380417, β=1048336, m=3840, norm=∞`). -/
def Dilithium5_MSIS_StrUnf : SISParams :=
  { n := 256 * 8
  , q := 8380417
  , lengthBound := max (2 * (2 ^ 19 - 120)) (4 * ((8380417 - 1) / 32) + 2)
  , m := some (256 * (8 + 7))
  , norm := .linf
  , tag := "Dilithium5_MSIS_StrUnf" }

/-- Falcon-512 Unforgeability SIS (`n=512, q=12289, β=√34034726, m=1024, norm=2`). -/
def Falcon512_Unf : SISParams :=
  { n := 512
  , q := 12289
  , lengthBound := 5833928864838 / 1000000000
  , m := some 1024
  , norm := .l2
  , tag := "Falcon512_Unf" }

/-- Falcon-1024 Unforgeability SIS (`n=1024, q=12289, β=√70265242, m=2048, norm=2`). -/
def Falcon1024_Unf : SISParams :=
  { n := 1024
  , q := 12289
  , lengthBound := 8382436519294 / 1000000000
  , m := some 2048
  , norm := .l2
  , tag := "Falcon1024_Unf" }

end SISPresets

/-- All built-in named SIS scheme presets. -/
def allPresets : List (String × SISParams) :=
  [ ("Dilithium2_MSIS_WkUnf", SISPresets.Dilithium2_MSIS_WkUnf)
  , ("Dilithium2_MSIS_StrUnf", SISPresets.Dilithium2_MSIS_StrUnf)
  , ("Dilithium3_MSIS_WkUnf", SISPresets.Dilithium3_MSIS_WkUnf)
  , ("Dilithium3_MSIS_StrUnf", SISPresets.Dilithium3_MSIS_StrUnf)
  , ("Dilithium5_MSIS_WkUnf", SISPresets.Dilithium5_MSIS_WkUnf)
  , ("Dilithium5_MSIS_StrUnf", SISPresets.Dilithium5_MSIS_StrUnf)
  , ("Falcon512_Unf", SISPresets.Falcon512_Unf)
  , ("Falcon1024_Unf", SISPresets.Falcon1024_Unf) ]

/-- Lookup a built-in SIS preset by name (exact or case-insensitive / normalized match). -/
def lookupPreset (name : String) : Option SISParams :=
  let normStr (s : String) : String :=
    (s.toLower.replace "-" "").replace "_" ""
  let key := normStr name
  match allPresets.find? (fun p => p.1 == name || normStr p.1 == key) with
  | some (_, params) => some params
  | none => none

/-! ### 2. High-Accuracy Float Numerical Primitives & Basis-Shape Simulators -/

/-- `√π` (`Float`). -/
def flSqrtPi : Float := 1.7724538509055159

/-- `2 / √π` (`Float`). -/
def flTwoOverSqrtPi : Float := 1.1283791670955126

/-- Machine-precision `erf(x)` for `x ≥ 0` (`< 10^{-15}` relative error everywhere):
- `x ≤ 2.2`: 34-term alternating Taylor series `erf(x) = (2/√π) ∑ (-1)^k x^{2k+1} / (k!(2k+1))`.
- `x > 2.2`: 32-step Laplace continued fraction for `erfc(x) = (e^{-x²} / √π) / (x + (1/2)/(x + ...))`. -/
def erfFloatHighAcc (x : Float) : Float :=
  if x ≤ 0.0 then 0.0
  else if x ≥ 6.5 then 1.0
  else if x ≤ 2.2 then
    let x2 := x * x
    let rec go (k : Nat) (term acc : Float) : Float :=
      if k ≥ 34 then acc
      else
        let nextAcc := acc + term / Float.ofNat (2 * k + 1)
        let nextTerm := -(term * x2) / Float.ofNat (k + 1)
        go (k + 1) nextTerm nextAcc
    termination_by 34 - k
    let res := flTwoOverSqrtPi * go 0 x 0.0
    max 0.0 (min 1.0 res)
  else
    -- Backward evaluation of Laplace continued fraction for `√π · e^{x²} · erfc(x)`
    let rec cf (k : Nat) (acc : Float) : Float :=
      match k with
      | 0 => 1.0 / (x + acc)
      | k' + 1 =>
        let num := 0.5 * Float.ofNat (k' + 1)
        cf k' (num / (x + acc))
    let erfcVal := (Float.exp (-(x * x)) / flSqrtPi) * cf 32 0.0
    max 0.0 (min 1.0 (1.0 - erfcVal))

/-- Machine-precision `ln(erf(x))` for `x > 0` without underflow for small `x`. -/
def log2ErfFloat (x : Float) : Float :=
  if x ≤ 0.0 then -1.0e12
  else if x < 1e-6 then
    -- `erf(x) = (2/√π) * x * (1 - x²/3 + ...)`
    flLog2 (flTwoOverSqrtPi * x * (1.0 - x * x / 3.0))
  else
    let e := erfFloatHighAcc x
    if e ≤ 1e-300 then -1000.0
    else flLog2 e

/-- Continuous root-Hermite factor `δ(β)` for real `β > 40`, matching `ReductionCost._delta`. -/
def deltaContFloat (beta : Float) : Float :=
  if beta ≤ 40.0 then ratToFloat (deltaSmall (beta.floor.toUInt64.toNat))
  else
    Float.exp ((Float.log (beta / flTwoPiE) + Float.log (flPi * beta) / beta) / (2.0 * (beta - 1.0)))

/-- Exact port of `ReductionCost._beta_find_root` (`reduction.py:163-204`):
finds the required BKZ block size `β ∈ [40, 65536]` for root-Hermite factor `δ`
(returns `none` corresponding to `oo` when `δ < δ(65536)` or `δ < 1`). -/
def betaFromDeltaFloat (delta : Float) : Option Nat :=
  let betaMax : Nat := 65536
  if delta < 1.0 then none
  else if deltaContFloat 40.0 < delta then some 40
  else if delta < deltaContFloat (Float.ofNat betaMax) then none
  else
    -- Bisect `deltaContFloat(b) - delta = 0` on `[40.0, 65536.0]` (strictly decreasing!)
    let rec bisect (lo hi : Float) : Nat → Float
      | 0 => 0.5 * (lo + hi)
      | rem + 1 =>
        let mid := 0.5 * (lo + hi)
        if deltaContFloat mid > delta then bisect mid hi rem
        else bisect lo mid rem
    let root := bisect 40.0 (Float.ofNat betaMax) 70
    let b := ((root - 1e-8).ceil).toUInt64.toNat
    some (max 40 b)

/-- `log₂` of `prob.amplify(targetProb, 2^log2Prob, majority=false)` in `Float`,
completely overflow/underflow-safe even when `log2Prob = -500`. -/
def amplifyRepLog2Float (targetProb log2Prob : Float) : Float :=
  if log2Prob ≥ 0.0 then 0.0
  else if log2Prob < -20.0 then
    -- `-ln(1 - p) ≈ p`, so `reps ≈ (-ln(1 - targetProb)) / p`
    let num := -Float.log (1.0 - targetProb)
    max 0.0 (flLog2 num - log2Prob)
  else
    let p := Float.pow 2.0 log2Prob
    if targetProb < p then 0.0
    else if p ≤ 0.0 then 1e12
    else
      let reps := Float.ceil (Float.log (1.0 - targetProb) / Float.log (1.0 - p))
      flLog2 (max 1.0 reps)

/-- Output of `shortVectorsSISFloat`: `(lnRho, log2CostRed, log2Bkz, log2Sieve, log2N, sieveDim)`. -/
structure ShortVecFloat where
  lnRho : Float
  log2CostRed : Float
  log2Bkz : Float
  log2Sieve : Float
  log2N : Float
  sieveDim : Nat
  deriving Repr

/-- Exact Float port of `red_cost_model.short_vectors(beta, d, N=None, sieve_dim=sieveDimOpt)`
from `lattice-estimator/estimator/reduction.py` across ALL 31 `RedCostModel`s! -/
def shortVectorsSISFloat (model : RedCostModel) (beta d : Nat)
    (sieveDimOpt : Option Nat := none) : ShortVecFloat :=
  let log2Bkz := model.log2CostFloat beta d
  let halfLn43 := 0.5 * Float.log (4.0 / 3.0)
  match model with
  | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .SubSieve | .Jaq24_3D | .Jaq24_2D | .Duc22
  | .ChaLoy21_d4f | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19 =>
    let (a, b) := match model with
      | .MATZOV => (0.29613500308205365, 20.387885985467914)
      | .BGJ15_Stream | .Jaq24_3D => (0.2925, 19.8)
      | .G6K => (0.2920, 16.4)
      | .SubSieve => (0.2920, 16.2)
      | .Jaq24_2D => (0.3113, 31.5)
      | .Duc22 => (0.29613500308205365, 25.487885985467914)
      | .ChaLoy21_d4f => (0.257, 16.4)
      | .BCSS23_d4f => (0.2563, 16.4)
      | .AGPS20_G => (0.2652, 26.0)
      | .AGPS20_GE19 => (0.284, 26.0)
      | _ => (0.2988026130564745, 26.011121212891872)
    let log2C := -flLog2 (1.0 - Float.pow 2.0 (-a))
    let d4f := d4fFloat beta
    let d4fFloor := if d4f ≤ 0.0 then 0 else d4f.floor.toUInt64.toNat
    let extraL := match model with | .SubSieve => RedCostModel.subSieveExtraLift beta | _ => 0
    let betaSub := if beta > d4fFloor + extraL then beta - (d4fFloor + extraL) else 2
    let sDim := match sieveDimOpt with
      | some sd => max 2 sd
      | none =>
        if beta < d then
          let extra := (flLog2 (Float.ofNat (d - beta)) + log2C) / a
          let extraN := if extra ≤ 0.0 then 0 else extra.floor.toUInt64.toNat
          max 2 (min d (betaSub + extraN))
        else max 2 betaSub
    let lnRho := halfLn43 + Float.ofNat (sDim - 1) * (logDeltaFloat sDim - logDeltaFloat beta)
    let log2Sieve := log2C + a * Float.ofNat sDim + b
    let log2CostRed := log2AddFloat log2Bkz log2Sieve
    let log2N := 0.2075 * Float.ofNat sDim
    { lnRho, log2CostRed, log2Bkz, log2Sieve, log2N, sieveDim := sDim }
  | .ADPS16 _ | .ChaLoy21 | .BCSS23 | .BDGL16 | .LaaMosPol14 | .HK3Sieve | .HK4Sieve
  | .CL23_C3 | .CL23_C4 | .Q3Sieve | .CL23_Q4_opt | .CL23_Q4 | .GDD26 =>
    -- `_short_vectors_sieve`: `rho = √(4/3)`, `cost = self(beta, d)`, `N = 2^{0.2075 * beta}`, `sieve_dim = sieveDimOpt.getD beta`
    let sDim := sieveDimOpt.getD beta
    let log2N := ratToFloat model.memExponent * Float.ofNat beta
    { lnRho := halfLn43, log2CostRed := log2Bkz, log2Bkz, log2Sieve := -332.1928,
      log2N, sieveDim := sDim }
  | .Kyber =>
    let d4f := d4fFloat beta
    let d4fFloor := if d4f ≤ 0.0 then 0 else d4f.floor.toUInt64.toNat
    let betaSub := max 2 (if beta > d4fFloor then beta - d4fFloor else 2)
    let sDim := sieveDimOpt.getD betaSub
    let log2N := 0.2075 * Float.ofNat betaSub
    { lnRho := Float.log 1.1547, log2CostRed := log2Bkz, log2Bkz, log2Sieve := -332.1928,
      log2N, sieveDim := sDim }
  | .CheNgu12 | .ABFKSW20 | .ABLR21 | .QEnum _ =>
    let lll := 3.0 * flLog2 (Float.ofNat (max d 1))
    let log2N := flLog2 1000.0
    let log2Sieve := log2N + lll
    let log2CostRed := log2AddFloat log2Bkz log2Sieve
    { lnRho := Float.log 2.0, log2CostRed, log2Bkz, log2Sieve, log2N, sieveDim := 2 }

/-- Fast `Float` GSA profile returning natural logs `ln ‖b_i*‖` (`i = 0 .. d - 1`),
matching `simulator.py: GSA` (`tau = False`, `xi = 1`). -/
def gsaProfileFloat (d nId q beta : Nat) : Array Float :=
  if d == 0 then #[]
  else
    let logVol := Float.ofNat (d - nId) * natLogFloat q
    let avgVol := logVol / Float.ofNat d
    let logD := logDeltaFloat beta
    Array.ofFn (n := d) fun i =>
      (Float.ofNat d - 1.0 - 2.0 * Float.ofNat i.val) * logD + avgVol

/-- Exact `Float` port of `simulator.py: LGSA` (lines 254–348, `tau = False`, `xi = 1`),
returning natural logs `ln ‖b_i*‖` (`i = 0 .. d - 1`)!
Defined locally in `SIS.lean` so `SIS.lean` compiles independently of `Simulator.lean`. -/
def lgsaProfileFloat (d nId q beta : Nat) : Array Float :=
  if d == 0 then #[]
  else
    let logVol := Float.ofNat (d - nId) * natLogFloat q
    let negSlope := 2.0 * logDeltaFloat beta
    Id.run do
      let mut rLog := Array.replicate d 0.0
      let mut profVol := 0.0
      let mut logVecLen := 0.0
      let mut numGsa := d
      for k in [0:d] do
        let i := d - 1 - k
        logVecLen := logVecLen + negSlope
        profVol := profVol + logVecLen
        rLog := rLog.set! i (rLog[i]! + logVecLen)
        if profVol > logVol then
          numGsa := d - i
          break
      -- `rLog[d - numGsa .. d - 1]` are decreasing as index increases (Wait: `k=0` was `i=d-1`
      -- with `1*negSlope`, up to `k=numGsa-1` at `i=d-numGsa` with `numGsa*negSlope`).
      -- Sorting descending places the `numGsa` GSA values at `0 .. numGsa - 1` followed by `0.0`s!
      let mut sorted := Array.replicate d 0.0
      let startIdx := d - numGsa
      for j in [0:numGsa] do
        sorted := sorted.set! j rLog[startIdx + j]!
      let mut sumSorted := 0.0
      for j in [0:d] do
        sumSorted := sumSorted + sorted[j]!
      let diff := sumSorted - logVol
      let shift := diff / Float.ofNat (max 1 numGsa)
      for j in [0:numGsa] do
        sorted := sorted.set! j (sorted[j]! - shift)
      return sorted

/-- Fast `Float` `log_gh(d, 0)` matching `util.py: log_gh` for `ZGSA` and `CN11`. -/
def logGH0Float (d : Nat) : Float :=
  if d == 0 then 0.0
  else if d < 49 then ratToFloat (Interval.ghConstant d)
  else
    -- Stirling / exact `log Γ(d/2 + 1)`
    let df := Float.ofNat d
    let lg :=
      if d % 2 == 0 then
        Id.run do
          let mut acc := 0.0
          for j in [1:(d / 2) + 1] do acc := acc + Float.log (Float.ofNat j)
          return acc
      else
        Id.run do
          let mut acc := 0.5 * Float.log flPi
          for j in [0:(d / 2) + 1] do acc := acc + Float.log (Float.ofNat (2 * j + 1) / 2.0)
          return acc
    let ballVol := 0.5 * df * Float.log flPi - lg
    (0.0 - ballVol) / df

/-- Fast `Float` ZGSA slope matching `simulator.py: ZGSA.slope`. -/
def zgsaSlopeFloat (beta : Nat) : Float :=
  if beta ≤ 60 then ratToFloat (Simulator.smallSlopeT8 beta)
  else if beta ≤ 70 then
    let ratio := Float.ofNat (70 - beta) / 10.0
    let s60 := ratToFloat (Simulator.smallSlopeT8 60)
    let s70 := 2.0 * (logGH0Float 70 / 69.0)
    ratio * s60 + (1.0 - ratio) * s70
  else
    2.0 * (logGH0Float beta / Float.ofNat (beta - 1))

/-- Exact `Float` port of `simulator.py: ZGSA` (`tau = False`, `xi = 1`),
returning natural logs `ln ‖b_i*‖` (`i = 0 .. d - 1`). -/
def zgsaProfileFloat (d nId q beta : Nat) : Array Float :=
  if d == 0 then #[]
  else
    let logQ := natLogFloat q
    let numQ := d - nId
    let slope := zgsaSlopeFloat beta
    let avg := 0.5 * logQ
    let halfGap := 0.5 * logQ
    Id.run do
      let mut prof := Array.ofFn (n := d) fun i => if i.val < numQ then logQ else 0.0
      let mut diff := 0.5 * slope
      for i in [0:numQ] do
        if diff > halfGap then break
        let low := numQ - i - 1
        let high := numQ + i
        if low < d then prof := prof.set! low (avg + diff)
        if high < d then prof := prof.set! high (avg - diff)
        diff := diff + slope
      -- Sort descending (insertion sort on nearly-sorted Z-shape is `O(d)`)
      let mut arr := prof
      for i in [1:d] do
        let key := arr[i]!
        let mut j := i
        while j > 0 && arr[j - 1]! < key do
          arr := arr.set! j arr[j - 1]!
          j := j - 1
        arr := arr.set! j key
      return arr

/-- Fast `Float` port of `simulator.py: CN11` (`tau = False`, `xi = 1`, 8 tours),
reusing `Simulator.pnjBkzTourFloat` with `jump = 1`! -/
def cn11ProfileFloat (d nId q beta : Nat) (tours : Nat := 8) : Array Float :=
  if d == 0 then #[]
  else
    let logQ := natLogFloat q
    let numQ := d - nId
    let init : Array Float := Array.ofFn (n := d) fun i => if i.val < numQ then logQ else 0.0
    let bMax := min beta d
    let tailLen := min (min 45 bMax) d
    -- Precompute `blockOffsets[i]` (`i = 0 .. bMax`)
    let blockOffsets : Array Float := Id.run do
      let mut arr := Array.mkEmpty (bMax + 1)
      for i in [0:bMax + 1] do
        if i < 2 then arr := arr.push 0.0
        else if i < 45 then arr := arr.push (Float.ofNat (i - 1) * logDeltaFloat i)
        else arr := arr.push (logGH0Float i)
      return arr
    let tailOffsets : Array Float := Id.run do
      if tailLen == 0 then return #[]
      let mut raw := Array.mkEmpty tailLen
      let mut s := 0.0
      for j in [0:tailLen] do
        let dim := tailLen - j
        let v := if dim < blockOffsets.size then blockOffsets[dim]! else 0.0
        raw := raw.push v
        s := s + v
      let mean := s / Float.ofNat tailLen
      return raw.map (· - mean)
    Id.run do
      let mut cur := init
      for _ in [0:tours] do
        cur := Simulator.pnjBkzTourFloat cur bMax 1 blockOffsets tailOffsets
      return cur

/-- Dispatch `SISShapeModel` to the corresponding fast `Float` natural-log profile `ln ‖b_i*‖`. -/
def simulateSISProfileFloat (shape : SISShapeModel) (d nId q beta : Nat) : Array Float :=
  match shape with
  | .gsa => gsaProfileFloat d nId q beta
  | .lgsa => lgsaProfileFloat d nId q beta
  | .zgsa => zgsaProfileFloat d nId q beta
  | .cn11 => cn11ProfileFloat d nId q beta

/-- Convert a `Float` value into a tight display `Interval` (`± 1/1024`). -/
def floatToInterval (v : Float) : Interval :=
  let neg := v < 0.0
  let av := if neg then -v else v
  let scaled : Nat := (av * 1024.0).floor.toUInt64.toNat
  let qv : Rat := (Int.ofNat scaled : Rat) / 1024
  if neg then ⟨-(qv + 1 / 1024), -qv⟩ else ⟨qv, qv + 1 / 1024⟩

/-! ### 3. Concrete SIS Attack Estimators (`sis_lattice.py`, `sis_large_norm.py`, `sis.py`) -/

/-- Output of Euclidean (`ℓ₂`) SIS lattice reduction estimation (`SISLattice.cost_euclidean`). -/
structure SISEuclideanResult where
  found : Bool
  ropLog2 : Interval
  redLog2 : Interval
  delta : Interval
  beta : Nat
  d : Nat
  tag : String := "euclidean"
  deriving Repr

/-- **Euclidean (`ℓ₂`) SIS Lattice Reduction Estimator (`SISLattice.cost_euclidean`)**:
Exact port of `lattice-estimator/estimator/sis_lattice.py:29-103`:
1. Computes optimal dimension `d = min(⌊√(n log₂ q / log₂ δ*)⌋, m)` where
   `log₂ δ* = (log₂ β)² / (4 n log₂ q)`.
2. Solves `log₂ δ = (log₂ β - (n / d) log₂ q) / (d - 1)` and inverts `β = betaf(δ)`.
3. Checks `β ≤ d` and `lengthBound > min(√(n ln q), √d · q^{n/d})` in log space.
4. Evaluates certified `model.log2Cost beta d prec` and `deltaInterval beta prec`. -/
def estimateEuclidean (params : SISParams) (model : RedCostModel := .MATZOV)
    (dOpt : Option Nat := none) (prec : Nat := defaultPrec) : SISEuclideanResult :=
  let fail (b d : Nat) : SISEuclideanResult :=
    { found := false, ropLog2 := Interval.point 0, redLog2 := Interval.point 0,
      delta := Interval.point 1, beta := b, d := d, tag := "euclidean" }
  if params.q ≤ 1 || params.n == 0 || params.lengthBound ≤ 0 || params.lengthBound ≥ (params.q : Rat) then
    fail 0 0
  else
    let mEff := params.effectiveM
    let nF := Float.ofNat params.n
    let lnQ := natLogFloat params.q
    let log2Q := lnQ / flLn2
    let lenF := ratToFloat params.lengthBound
    let lnB := Float.log lenF
    let log2B := lnB / flLn2
    let d : Nat := match dOpt with
      | some dv => dv
      | none =>
        if log2B ≤ 0.0 then mEff
        else
          let logDeltaOpt := (log2B * log2B) / (4.0 * nF * log2Q)
          let dOptF := Float.sqrt (nF * log2Q / logDeltaOpt)
          min (dOptF.floor.toUInt64.toNat) mEff
    if d ≤ 1 then fail d d
    else
      let dF := Float.ofNat d
      let rootVol := (nF / dF) * log2Q
      let log2Delta := (log2B - rootVol) / Float.ofNat (d - 1)
      let deltaF := Float.pow 2.0 log2Delta
      let (beta, redPossible) : (Nat × Bool) :=
        match betaFromDeltaFloat deltaF with
        | some b => if b ≤ d then (b, true) else (d, false)
        | none => (d, false)
      -- Predicate: `lengthBound > min(√(n ln q), √d · q^{n/d})` in log space
      let logASq := Float.log (nF * lnQ)
      let logBSq := Float.log dF + 2.0 * (nF / dF) * lnQ
      let twoLnB := 2.0 * lnB
      let pred := twoLnB > (if logASq ≤ logBSq then logASq else logBSq)
      if redPossible && pred then
        let costI := model.log2Cost beta d prec
        let deltaI := deltaInterval beta prec
        { found := true, ropLog2 := costI, redLog2 := costI, delta := deltaI,
          beta := beta, d := d, tag := "euclidean" }
      else
        fail beta d

/-- Output of Infinity (`ℓ_∞`) SIS lattice reduction estimation (`SISLattice.cost_infinity`). -/
structure SISInfinityResult where
  found : Bool
  ropLog2 : Interval
  redLog2 : Interval
  sieveLog2 : Interval
  beta : Nat
  eta : Nat
  zeta : Nat
  d : Nat
  probLog2 : Interval
  repeatLog2 : Interval
  tag : String := "infinity"
  deriving Repr

/-- Internal `Float` evaluation of `SISLattice.cost_infinity(beta, params, zeta, ...)`
matching `sis_lattice.py:105-225` line-for-line! -/
def costInfinityFloat (beta : Nat) (params : SISParams) (zeta : Nat := 0)
    (targetProb : Float := 0.99) (dOpt : Option Nat := none)
    (shapeModel : SISShapeModel := .gsa) (model : RedCostModel := .MATZOV) :
    Option (Float × Float × Float × Nat × Nat × Float × Float) :=
  let d := dOpt.getD params.effectiveM
  if zeta ≥ d then none
  else
    let dSub := d - zeta
    if dSub < beta || dSub ≤ params.n || beta < 2 then none
    else
      let lnNorms := simulateSISProfileFloat shapeModel dSub (dSub - params.n) params.q beta
      let sv := shortVectorsSISFloat model beta dSub none
      let lenF := ratToFloat params.lengthBound
      let qF := Float.ofNat params.q
      let lnB := Float.log lenF
      let log2TrialProb : Float :=
        if Float.sqrt (Float.ofNat d) * lenF ≤ qF then
          -- Non-Dilithium style analysis (`sis_lattice.py:157-164`)
          let lnVecLen := sv.lnRho + lnNorms[0]!
          let lnSigma := lnVecLen - 0.5 * Float.log (Float.ofNat dSub)
          let x := Float.exp (lnB - lnSigma - 0.5 * flLn2)
          Float.ofNat dSub * log2ErfFloat x
        else
          -- Dilithium style analysis (`sis_lattice.py:166-185`)
          let r0Sqrt := Float.exp lnNorms[0]!
          let idxStart : Nat :=
            if Float.abs (r0Sqrt - qF) < 1e-8 then
              Id.run do
                let mut res := dSub
                for i in [0:dSub] do
                  if lnNorms[i]! < lnNorms[0]! - 1e-12 then
                    res := i
                    break
                return res
            else 0
          let lastR := Float.exp (2.0 * lnNorms[dSub - 1]!)
          let idxEnd : Nat :=
            if Float.abs (lastR - 1.0) < 1e-8 then
              Id.run do
                let mut res := dSub - 1
                for i in [0:dSub] do
                  if Float.exp lnNorms[i]! ≤ 1.0 + 1e-8 then
                    res := if i == 0 then 0 else i - 1
                    break
                return res
            else dSub - 1
          if idxStart ≥ dSub then -1e12
          else
            let lnVecLen := lnNorms[idxStart]!
            let span := if idxEnd ≥ idxStart then idxEnd - idxStart + 1 else 0
            let gaussCoords := max span sv.sieveDim
            let lnSigma := lnVecLen - 0.5 * Float.log (Float.ofNat (max 1 gaussCoords))
            let x := Float.exp (lnB - lnSigma - 0.5 * flLn2)
            let pGauss := Float.ofNat gaussCoords * log2ErfFloat x
            let pQ :=
              if idxStart == 0 then 0.0
              else Float.ofNat idxStart * flLog2 ((2.0 * lenF + 1.0) / qF)
            pGauss + pQ
      let log2Prob := min 0.0 (log2TrialProb + sv.log2N)
      if log2Prob < -1e9 then none
      else
        let log2Rep := amplifyRepLog2Float targetProb log2Prob
        let rop := sv.log2CostRed + log2Rep
        let red := sv.log2Bkz + log2Rep
        let sieve := sv.log2Sieve + log2Rep
        some (rop, red, sieve, sv.sieveDim, dSub, log2Prob, log2Rep)

/-- Coarse-to-fine 1D discrete minimizer on `[lo, hi]` with guaranteed neighborhood polish. -/
def minimize1D {α : Type} (lo hi : Nat) (f : Nat → Option (Float × α)) (stepHint : Nat := 16) :
    Option (Nat × Float × α) :=
  if hi < lo then none
  else
    let span := hi - lo
    let step := max 1 (min stepHint (max 1 (span / 24)))
    Id.run do
      let mut best : Option (Nat × Float × α) := none
      let mut x := lo
      while x ≤ hi do
        match f x with
        | none => ()
        | some (v, extra) =>
          match best with
          | none => best := some (x, v, extra)
          | some (_, bv, _) => if v < bv then best := some (x, v, extra)
        x := x + step
      -- Always probe `hi` as well
      match f hi with
      | none => ()
      | some (v, extra) =>
        match best with
        | none => best := some (hi, v, extra)
        | some (_, bv, _) => if v < bv then best := some (hi, v, extra)
      match best with
      | none => return none
      | some (bx, bv, bextra) =>
        let rLo := if bx > step then max lo (bx - step) else lo
        let rHi := min hi (bx + step)
        let mut curX := bx
        let mut curV := bv
        let mut curExtra := bextra
        let mut y := rLo
        while y ≤ rHi do
          match f y with
          | none => ()
          | some (v, extra) =>
            if v < curV then
              curX := y; curV := v; curExtra := extra
          y := y + 1
        return some (curX, curV, curExtra)

/-- Optimize BKZ block size `β` for a fixed number of ignored coordinates `ζ`,
matching `SISLattice.cost_zeta` (`sis_lattice.py:227-269`). -/
def costZetaFloat (zeta : Nat) (params : SISParams) (targetProb : Float := 0.99)
    (dOpt : Option Nat := none) (shapeModel : SISShapeModel := .gsa)
    (model : RedCostModel := .MATZOV) :
    Option (Nat × Float × Float × Float × Nat × Nat × Float × Float) :=
  let d := dOpt.getD params.effectiveM
  if zeta ≥ d then none
  else
    let dSub := d - zeta
    if dSub ≤ params.n then none
    else
      -- Baseline Euclidean upper bound on `β` (matching `sis_lattice.py:238-243`)
      let bLen : Rat := if params.lengthBound == 1 then 2 else params.lengthBound
      let baseParams := params.updated (lengthBound := some bLen) (norm := some .l2)
      let baseRes := estimateEuclidean baseParams model none 16
      let betaHi := min (min dSub maxBetaGlobal) (if baseRes.beta ≥ 40 then baseRes.beta + 1 else min dSub maxBetaGlobal)
      let betaLo := min 40 betaHi
      let evalB (b : Nat) :=
        match costInfinityFloat b params zeta targetProb dOpt shapeModel model with
        | none => none
        | some (rop, red, sieve, eta, dS, lp, lr) => some (rop, (red, sieve, eta, dS, lp, lr))
      match minimize1D betaLo betaHi evalB 16 with
      | none => none
      | some (b, rop, (red, sieve, eta, dS, lp, lr)) =>
        some (b, rop, red, sieve, eta, dS, lp, lr)

/-- **Infinity (`ℓ_∞`) SIS Lattice Reduction Estimator (`SISLattice.__call__` for `norm = oo`)**:
Exact port of `sis_lattice.py:271-380`, optimizing over ignored coordinates `ζ ∈ [0, m - n - 1]`
and BKZ block size `β` (with optional fixed `zetaOpt`). -/
def estimateInfinity (params : SISParams) (model : RedCostModel := .MATZOV)
    (shapeModel : SISShapeModel := .gsa) (zetaOpt : Option Nat := none)
    (targetProb : Float := 0.99) (dOpt : Option Nat := none)
    (_prec : Nat := defaultPrec) : SISInfinityResult :=
  let fail : SISInfinityResult :=
    { found := false, ropLog2 := Interval.point 0, redLog2 := Interval.point 0,
      sieveLog2 := Interval.point 0, beta := 0, eta := 0, zeta := 0, d := 0,
      probLog2 := Interval.point 0, repeatLog2 := Interval.point 0, tag := "infinity" }
  if params.q ≤ 2 || params.n == 0 || params.lengthBound ≤ 0 ||
      params.lengthBound ≥ ((params.q - 1 : Nat) : Rat) / 2 then
    fail
  else
    let d := dOpt.getD params.effectiveM
    if d ≤ params.n then fail
    else
      let toRes (z : Nat) (b : Nat) (rop red sieve : Float) (eta dSub : Nat) (lp lr : Float) :
          SISInfinityResult :=
        { found := true
        , ropLog2 := floatToInterval rop
        , redLog2 := floatToInterval red
        , sieveLog2 := floatToInterval sieve
        , beta := b
        , eta := eta
        , zeta := z
        , d := dSub
        , probLog2 := floatToInterval lp
        , repeatLog2 := floatToInterval lr
        , tag := "infinity" }
      match zetaOpt with
      | some z =>
        match costZetaFloat z params targetProb dOpt shapeModel model with
        | none => fail
        | some (b, rop, red, sieve, eta, dSub, lp, lr) => toRes z b rop red sieve eta dSub lp lr
      | none =>
        let zMax := if d > params.n + 40 then d - params.n - 1 else 0
        let evalZ (z : Nat) :=
          match costZetaFloat z params targetProb dOpt shapeModel model with
          | none => none
          | some (b, rop, red, sieve, eta, dSub, lp, lr) => some (rop, (b, red, sieve, eta, dSub, lp, lr))
        let candOpt := minimize1D 0 zMax evalZ (max 8 (zMax / 24))
        let cand0 := evalZ 0
        let best := match candOpt, cand0 with
          | some (z1, r1, e1), some (r0, e0) =>
            if r0 ≤ r1 then some (0, r0, e0) else some (z1, r1, e1)
          | some c, none => some c
          | none, some (r0, e0) => some (0, r0, e0)
          | none, none => none
        match best with
        | none => fail
        | some (z, rop, (b, red, sieve, eta, dSub, lp, lr)) =>
          toRes z b rop red sieve eta dSub lp lr

/-! #### Large-Norm SIS (`[C:DucEspPos23]`, `sis_large_norm.py`) -/

/-- Exact base-2 logarithm of the proportion of `Cube_{n_q}(q)` inside a Euclidean ball of
squared radius `sqRadius`, computed by exact `n_q`-fold discrete convolution of the single-coordinate
squared-length distribution (`sis_large_norm.py:29-80`).
Matches doctest: `log2LiftProportionExactFloat 60 40000 127 ≈ -19.99`. -/
def log2LiftProportionExactFloat (nQ sqRadius q : Nat) : Float :=
  if nQ == 0 then 0.0
  else if q == 0 then -1e12
  else
    let halfQ := q / 2
    let maxSq := nQ * (halfQ * halfQ)
    if sqRadius ≥ maxSq then 0.0
    else
      let dSize := sqRadius + 1
      let invQ := 1.0 / Float.ofNat q
      -- Build sparse `(s, coeff)` pairs for `u ∈ {-(q-1)/2, ..., q/2}` with `u² ≤ sqRadius`
      let sparse : Array (Nat × Float) := Id.run do
        let mut pairs : Array (Nat × Float) := #[(0, invQ)]
        let maxK := (q - 1) / 2
        for k in [1:maxK + 1] do
          let s := k * k
          if s ≤ sqRadius then pairs := pairs.push (s, 2.0 * invQ)
        if q % 2 == 0 then
          let s := halfQ * halfQ
          if s ≤ sqRadius then pairs := pairs.push (s, invQ)
        return pairs
      let c0 := sparse[0]!.2
      Id.run do
        let mut p := Array.replicate dSize 0.0
        p := p.set! 0 1.0
        for _ in [0:nQ] do
          let mut nxt := p.map (· * c0)
          for idx in [1:sparse.size] do
            let (j, c) := sparse[idx]!
            for k in [j:dSize] do
              nxt := nxt.set! k (nxt[k]! + c * p[k - j]!)
          p := nxt
        let mut total := 0.0
        for k in [0:dSize] do total := total + p[k]!
        if total > 0.0 then flLog2 total else (-1.0e12 : Float)

/-- Fast Bahadur–Rao sharp large-deviation saddlepoint approximation of `log₂ Pr[‖U‖₂² ≤ sqRadius]`
for `U` uniform on `Cube_{n_q}(q)` (`sis_large_norm.py:83-146`).
Matches doctest: `log2LiftProportionFloat 60 40000 127 ≈ -19.99` (within `< 0.1` of exact!). -/
def log2LiftProportionFloat (nQ : Nat) (sqRadius : Float) (q : Nat) : Float :=
  if nQ == 0 then 0.0
  else if q == 0 then -1e12
  else
    let a := sqRadius
    let h := Float.ofNat q / 2.0
    let nQF := Float.ofNat nQ
    if a ≥ nQF * h * h / 3.0 then 0.0
    else if a < 1.0 then -(nQF * flLog2 (Float.ofNat q))
    else
      let derivs (t : Float) : (Float × Float × Float) :=
        let s := -t
        if s < 1e-8 then
          let i0 := h
          let mean := h * h / 3.0
          let var := h * h * h * h / 5.0 - mean * mean
          (i0, mean, var)
        else
          let sqS := Float.sqrt s
          let decay := Float.exp (-s * h * h)
          let i0 := 0.5 * Float.sqrt (flPi / s) * erfFloatHighAcc (h * sqS)
          let i2 := (i0 - h * decay) / (2.0 * s)
          let i4 := (3.0 * i2 - h * h * h * decay) / (2.0 * s)
          let mean := i2 / i0
          let var := i4 / i0 - mean * mean
          (i0, mean, var)
      -- Strictly increasing root-finding `nQ * K'(t) - a = 0` on `[-(2 nQ / a + 50), 0]`
      let lo0 := -(2.0 * nQF / a + 50.0)
      let rec bisect (lo hi : Float) : Nat → Float
        | 0 => 0.5 * (lo + hi)
        | rem + 1 =>
          let mid := 0.5 * (lo + hi)
          let (_, mean, _) := derivs mid
          if nQF * mean < a then bisect mid hi rem
          else bisect lo mid rem
      let t := bisect lo0 0.0 80
      let (i0, _, varT) := derivs t
      if varT ≤ 0.0 || t ≥ 0.0 then 0.0
      else
        let lnP := nQF * (Float.log i0 - Float.log h) - t * a -
          Float.log (-t) - 0.5 * Float.log (2.0 * flPi * nQF * varT)
        (min 0.0 lnP) / flLn2

/-- Output of Large-Norm (`[C:DucEspPos23]`) SIS attack estimation (`SISLargeNorm`). -/
structure SISLargeNormResult where
  found : Bool
  ropLog2 : Interval
  redLog2 : Interval
  sieveLog2 : Interval
  beta : Nat
  eta : Nat
  ell : Nat
  d : Nat
  probLog2 : Interval
  repeatLog2 : Interval
  tag : String := "large_norm"
  deriving Repr

/-- Internal `Float` evaluation of `SISLargeNorm.cost(beta, params, ...)`
matching `sis_large_norm.py:155-248` line-for-line! -/
def costLargeNormFloat (beta : Nat) (params : SISParams) (targetProb : Float := 0.99)
    (shapeModel : SISShapeModel := .zgsa) (model : RedCostModel := .MATZOV)
    (exact : Bool := false) : Option (Float × Float × Float × Nat × Nat × Nat × Float × Float) :=
  let d := params.effectiveM
  if beta > d || d ≤ params.n || beta < 2 then none
  else
    let lnNorms := simulateSISProfileFloat shapeModel d (d - params.n) params.q beta
    let qF := Float.ofNat params.q
    let r0Sqrt := Float.exp lnNorms[0]!
    if Float.abs (r0Sqrt - qF) ≥ 1e-6 then none
    else
      let nQ : Nat := Id.run do
        let mut res := d
        for i in [0:d] do
          if lnNorms[i]! < lnNorms[0]! - 1e-12 then
            res := i
            break
        return res
      let sieveDim := min beta (d - nQ)
      let lenF := ratToFloat params.lengthBound
      let lenSq := lenF * lenF
      let qSq := qF * qF
      let liftProp (sqRadF : Float) : Float :=
        if exact then log2LiftProportionExactFloat nQ (sqRadF.floor.toUInt64.toNat) params.q
        else log2LiftProportionFloat nQ sqRadF params.q
      let strat1 : Option Float :=
        let projLen := Float.sqrt (4.0 / 3.0) * qF
        if projLen ≥ lenF then none
        else
          let sqRad := Float.floor (lenSq - (4.0 / 3.0) * qSq)
          let log2Dens := 0.5 * flLog2 (4.0 / 3.0)
          some (log2Dens * Float.ofNat sieveDim + liftProp sqRad)
      let strat2 : Option Float :=
        let projLen := Float.sqrt 2.0 * qF
        if projLen ≥ lenF then none
        else
          let sqRad := Float.floor (lenSq - 2.0 * qSq)
          let log2Dens := 0.5 * flLog2 (3.0 / 2.0)
          some (log2Dens * Float.ofNat sieveDim + liftProp sqRad)
      let log2SolOpt : Option Float := match strat1, strat2 with
        | some s1, some s2 => some (max s1 s2)
        | some s1, none => some s1
        | none, some s2 => some s2
        | none, none => none
      match log2SolOpt with
      | none => none
      | some log2Sol =>
        let log2Prob := min 0.0 log2Sol
        if log2Prob < -1e9 then none
        else
          let sv := shortVectorsSISFloat model beta d (some sieveDim)
          let log2Rep := amplifyRepLog2Float targetProb log2Prob
          let rop := sv.log2CostRed + log2Rep
          let red := sv.log2Bkz + log2Rep
          let sieve := sv.log2Sieve + log2Rep
          some (rop, red, sieve, sv.sieveDim, nQ + 1, d, log2Prob, log2Rep)

/-- **Large-Norm Euclidean SIS Estimator (`SISLargeNorm`, `[C:DucEspPos23]`)**:
Exact port of `sis_large_norm.py:250-346` for `.l2` instances with `lengthBound > q`. -/
def estimateLargeNorm (params : SISParams) (model : RedCostModel := .MATZOV)
    (shapeModel : SISShapeModel := .zgsa) (exact : Bool := false)
    (targetProb : Float := 0.99) (_prec : Nat := defaultPrec) : SISLargeNormResult :=
  let fail : SISLargeNormResult :=
    { found := false, ropLog2 := Interval.point 0, redLog2 := Interval.point 0,
      sieveLog2 := Interval.point 0, beta := 0, eta := 0, ell := 0, d := 0,
      probLog2 := Interval.point 0, repeatLog2 := Interval.point 0, tag := "large_norm" }
  if params.norm != .l2 || params.lengthBound ≤ (params.q : Rat) || params.q ≤ 1 || params.n == 0 then
    fail
  else
    let d := params.effectiveM
    let bHi := min d maxBetaGlobal
    let bLo := min 40 bHi
    let evalB (b : Nat) :=
      match costLargeNormFloat b params targetProb shapeModel model exact with
      | none => none
      | some (rop, red, sieve, eta, ell, dOut, lp, lr) =>
        some (rop, (red, sieve, eta, ell, dOut, lp, lr))
    match minimize1D bLo bHi evalB 16 with
    | none => fail
    | some (b, rop, (red, sieve, eta, ell, dOut, lp, lr)) =>
      { found := true
      , ropLog2 := floatToInterval rop
      , redLog2 := floatToInterval red
      , sieveLog2 := floatToInterval sieve
      , beta := b
      , eta := eta
      , ell := ell
      , d := dOut
      , probLog2 := floatToInterval lp
      , repeatLog2 := floatToInterval lr
      , tag := "large_norm" }

/-! #### High-Level SIS Entry Points (`estimateRough`, `estimateFull`, `estimateTight`) -/

/-- Unified summary across all applicable SIS attacks (`sis_lattice`, `sis_large_norm`,
plus `split_sieve` & `wagner_sis` in `tight` mode). -/
structure SISEstimateSummary where
  params : SISParams
  euclidean : Option SISEuclideanResult := none
  infinity : Option SISInfinityResult := none
  largeNorm : Option SISLargeNormResult := none
  splitSieve : Option Simulator.SplitSieveResult := none
  wagnerSIS : Option Simulator.WagnerSISResult := none
  bestAttack : String
  bestRopLog2 : Option Interval
  deriving Repr

/-- Convert `SISParams` into an auxiliary `LWEParams` carrier for `Simulator.estimateSplitSieve`
and `Simulator.estimateWagnerSIS` (which read `n, q, m` and `linfBoundOpt`). -/
def sisToAuxLWE (params : SISParams) : LWEParams :=
  { n := params.n
  , q := params.q
  , xs := NoiseDist.ternary
  , xe := NoiseDist.discreteGaussian 1
  , m := some params.effectiveM
  , tag := params.tag }

def pickBest (cands : List (String × Interval)) : (String × Option Interval) :=
  cands.foldl (fun (bn, bi) (n, i) =>
    match bi with
    | none => (n, some i)
    | some cur => if i.mid < cur.mid then (n, some i) else (bn, some cur)
  ) ("none", none)

/-- **Rough SIS Estimation (`SIS.estimate.rough`)**:
Uses `ADPS16(classical)` + `LGSA` (for `ℓ_∞`) and `ZGSA` (for large-norm `ℓ₂`), matching `sis.py:22-82`. -/
def estimateRough (params : SISParams) (prec : Nat := defaultPrec) : SISEstimateSummary :=
  match params.norm with
  | .linf =>
    let infRes := estimateInfinity params (.ADPS16 .classical) .lgsa none 0.99 none prec
    let cands := if infRes.found then [("lattice(infinity)", infRes.ropLog2)] else []
    let (bn, bi) := pickBest cands
    { params, infinity := some infRes, bestAttack := bn, bestRopLog2 := bi }
  | .l2 =>
    let eucOpt :=
      if params.lengthBound < (params.q : Rat) then
        some (estimateEuclidean params (.ADPS16 .classical) none prec)
      else none
    let lnOpt :=
      if params.lengthBound > (params.q : Rat) then
        some (estimateLargeNorm params (.ADPS16 .classical) .zgsa false 0.99 prec)
      else none
    let cands :=
      (match eucOpt with | some r => if r.found then [("lattice(euclidean)", r.ropLog2)] else [] | none => []) ++
      (match lnOpt with | some r => if r.found then [("large_norm", r.ropLog2)] else [] | none => [])
    let (bn, bi) := pickBest cands
    { params, euclidean := eucOpt, largeNorm := lnOpt, bestAttack := bn, bestRopLog2 := bi }

/-- **Full SIS Estimation (`SIS.estimate`)**:
Runs all standard `lattice-estimator` SIS attacks under configurable `model` (default `MATZOV`)
and `shapeModel` (default `GSA`), matching `sis.py:84-154`. -/
def estimateFull (params : SISParams) (model : RedCostModel := .MATZOV)
    (shapeModel : SISShapeModel := .gsa) (prec : Nat := defaultPrec) : SISEstimateSummary :=
  match params.norm with
  | .linf =>
    let infRes := estimateInfinity params model shapeModel none 0.99 none prec
    let cands := if infRes.found then [("lattice(infinity)", infRes.ropLog2)] else []
    let (bn, bi) := pickBest cands
    { params, infinity := some infRes, bestAttack := bn, bestRopLog2 := bi }
  | .l2 =>
    let eucOpt :=
      if params.lengthBound < (params.q : Rat) then
        some (estimateEuclidean params model none prec)
      else none
    let lnOpt :=
      if params.lengthBound > (params.q : Rat) then
        some (estimateLargeNorm params model .zgsa false 0.99 prec)
      else none
    let cands :=
      (match eucOpt with | some r => if r.found then [("lattice(euclidean)", r.ropLog2)] else [] | none => []) ++
      (match lnOpt with | some r => if r.found then [("large_norm", r.ropLog2)] else [] | none => [])
    let (bn, bi) := pickBest cands
    { params, euclidean := eucOpt, largeNorm := lnOpt, bestAttack := bn, bestRopLog2 := bi }

/-- **Tight SIS Estimation (`SIS.estimateTight`)**:
Runs `estimateFull` AND (for `ℓ_∞` instances) also evaluates Ramakrishna Split-Sieve
(`Simulator.estimateSplitSieve`, `ePrint 2026/3399`) and Ducas–Engelberts–Loyer Wagner-`SIS_∞`
(`Simulator.estimateWagnerSIS`, `ePrint 2025/575`)! -/
def estimateTight (params : SISParams) (model : RedCostModel := .MATZOV)
    (shapeModel : SISShapeModel := .gsa) (prec : Nat := defaultPrec) : SISEstimateSummary :=
  let base := estimateFull params model shapeModel prec
  match params.norm with
  | .l2 => base
  | .linf =>
    let aux := sisToAuxLWE params
    let bNat := max 1 (Interval.ratFloor params.lengthBound).toNat
    let ssRes := Simulator.estimateSplitSieve aux (some bNat) false prec
    let wgRes := Simulator.estimateWagnerSIS aux (some bNat) prec
    let cands :=
      (match base.infinity with | some r => if r.found then [("lattice(infinity)", r.ropLog2)] else [] | none => []) ++
      (if ssRes.found then [("split_sieve", ssRes.ropLog2)] else []) ++
      (if wgRes.found then [("wagner_sis", wgRes.ropLog2)] else [])
    let (bn, bi) := pickBest cands
    { base with
      splitSieve := some ssRes
      wagnerSIS := some wgRes
      bestAttack := bn
      bestRopLog2 := bi }

/-! ### 4. Kernel-Certified Unbounded SIS Lower-Bound Checkers (Pure `Rat` `Interval`, ALL 31 Models) -/

/-- Certified enclosure of `logDeltaReal β` across ALL `β ∈ [bLo, bHi]` (`2 ≤ bLo ≤ bHi`):
- For `bHi ≤ 40`: exact antitone bracket `[log(deltaSmall bHi), log(deltaSmall bLo)]`.
- For `41 ≤ bLo`: `logDeltaBlockInterval bLo bHi prec`. -/
def sisLogDeltaBlock (bLo bHi prec : Nat) : Interval :=
  if bHi ≤ 40 then
    let loI := Interval.logRat (deltaSmall bHi) prec
    let hiI := Interval.logRat (deltaSmall bLo) prec
    ⟨loI.lo, max loI.lo hiI.hi⟩
  else if bLo ≤ 40 then
    let loI := logDeltaBlockInterval 41 bHi prec
    let hiI := Interval.logRat (deltaSmall bLo) prec
    ⟨loI.lo, max loI.lo hiI.hi⟩
  else
    logDeltaBlockInterval bLo bHi prec

/-- Check if NO dimension `d` (`max (n + 1) bLo ≤ d`, and `d ≤ m` if `!unboundedM`) can satisfy
`((d - 1) * logD + (n / d) * log q) ≤ log B` for ANY `logD ∈ [logDI.lo, logDI.hi]`.
Uses:
1. Exact unconditional AM-GM lower bound `2 √(n · logQ.lo · logDI.lo) - logDI.hi` (`∀ d ≥ 1`).
2. Finite-`m` convexity endpoint (`m² · logDI.hi ≤ n · logQ.lo ⇒ f(m) ≤ f(d)` for all `1 ≤ d ≤ m`).
3. Lower-`d` convexity endpoint (`n · logQ.hi ≤ dMin² · logDI.lo ⇒ f(dMin) ≤ f(d)` for all `d ≥ dMin`). -/
def sisEuclideanBlockInfeasible (n m bLo : Nat) (logQ logB logDI : Interval)
    (unboundedM : Bool) (prec : Nat) : Bool :=
  if logDI.lo ≤ 0 || logQ.lo ≤ 0 then false
  else
    let dMin := max (n + 1) bLo
    -- Empty dimension range when `!unboundedM && m < dMin`
    if !unboundedM && m < dMin then true
    else
      -- 1. Unconditional AM-GM lower bound: `2 √(n · logQ.lo · logDI.lo) - logDI.hi`
      let prodLo : Rat := (n : Rat) * logQ.lo * logDI.lo
      let amgmLo : Rat := 2 * (Interval.sqrtRat prodLo prec).lo - logDI.hi
      if logB.hi < amgmLo then true
      else
        -- 2. Finite-`m` left-of-vertex lower bound
        let finMOk : Bool :=
          if !unboundedM && m ≥ 1 then
            let mR : Rat := (m : Rat)
            if mR * mR * logDI.hi ≤ (n : Rat) * logQ.lo then
              let fmLo : Rat := ((m - 1 : Nat) : Rat) * logDI.lo + ((n : Rat) / mR) * logQ.lo
              decide (logB.hi < fmLo)
            else false
          else false
        if finMOk then true
        else
          -- 3. `dMin` right-of-vertex lower bound
          let dMinR : Rat := (dMin : Rat)
          if (n : Rat) * logQ.hi ≤ dMinR * dMinR * logDI.lo then
            let fdLo : Rat := ((dMin - 1 : Nat) : Rat) * logDI.lo + ((n : Rat) / dMinR) * logQ.lo
            decide (logB.hi < fdLo)
          else false

/-- Certified lower bound on admissible lattice dimension `d` for Euclidean SIS on a block
`[bLo, bHi]` where `logD ∈ [logDI.lo, logDI.hi]`:
from `(d - 1) · logD + (n / d) · log q ≤ log B`, we have both `d ≥ n · log q / log B`
and (by the quadratic root formula `logD · d² - (log B + logD) · d + n · log q ≤ 0`)
`d ≥ ((log B + logD) - √((log B + logD)² - 4 n log q logD)) / (2 logD)`! -/
def sisEuclideanDLowerBound (n bLo : Nat) (logQ logB logDI : Interval) (prec : Nat) : Nat :=
  let base := max (n + 1) bLo
  if logQ.lo ≤ 0 || logB.hi ≤ 0 then base
  else
    let dTriv : Nat := (Interval.ratCeil (((n : Rat) * logQ.lo) / logB.hi)).toNat
    let d0 := max base dTriv
    if logDI.lo ≤ 0 then d0
    else
      -- Quadratic: `logD · d² - (log B + logD) · d + n · log q ≤ 0`
      -- Smaller root `r₁ = (b - √(b² - 4 a c)) / (2 a) = 2 c / (b + √(b² - 4 a c))`!
      -- Notice `2 c / (b + √(b² - 4 a c))` is INCREASING in `c` and DECREASING in `b` & `√(...)`,
      -- so replacing `c` by `n · logQ.lo`, `b` by `logB.hi + logDI.hi`, and `√(b² - 4 a c)` by
      -- `√(max 0 ((logB.hi + logDI.hi)² - 4 · n · logQ.lo · logDI.lo))` gives a 100% sound lower bound!
      let cLo : Rat := (n : Rat) * logQ.lo
      let bHi : Rat := logB.hi + logDI.hi
      let discHi : Rat := max 0 (bHi * bHi - 4 * cLo * logDI.lo)
      let sqrtDiscHi : Rat := (Interval.sqrtRat discHi prec).hi
      let denomHi : Rat := bHi + sqrtDiscHi
      if denomHi ≤ 0 then d0
      else
        let r1Lo : Rat := (2 * cLo) / denomHi
        max d0 (Interval.ratCeil r1Lo).toNat

/-- Recursive adaptive block checker for Euclidean SIS (`bLo ≤ bHi`), parameterized by
whether to use Chen's `sisLogDeltaBlock` (`provable = false`) or Blichfeldt–Stirling's
`logDeltaLiNguyenBlockInterval` (`provable = true`). -/
def checkEuclideanRange (n m : Nat) (logQ logB : Interval) (model : RedCostModel)
    (targetBits : Rat) (unboundedM provable : Bool) (bLo bHi step prec : Nat) : Bool :=
  let rec checkBlock (lo hi : Nat) : Bool :=
    if lo > hi then true
    else
      let logDI :=
        if provable then logDeltaLiNguyenBlockInterval lo hi prec
        else sisLogDeltaBlock lo hi prec
      let dMin := sisEuclideanDLowerBound n lo logQ logB logDI prec
      let costOk : Bool :=
        40 ≤ lo && decide (targetBits ≤ model.unboundedCostBlockLower lo hi dMin prec)
      if costOk then true
      else if sisEuclideanBlockInfeasible n m lo logQ logB logDI unboundedM prec then true
      else if lo = hi then false
      else
        let mid := (lo + hi) / 2
        checkBlock lo mid && checkBlock (mid + 1) hi
  termination_by hi - lo
  decreasing_by all_goals omega
  let rec sweep (cur : Nat) : Bool :=
    if cur > bHi then true
    else
      let blkHi := min bHi (cur + (step - 1))
      if checkBlock cur blkHi then sweep (blkHi + 1)
      else false
  termination_by bHi + 1 - cur
  decreasing_by omega
  sweep bLo

/-- **Kernel-Certified Unbounded Euclidean SIS Lower-Bound Checker (ALL 31 `RedCostModel`s)**:
Globally certifies `∀ β ≥ 2, ∀ d` (`max (n + 1) β ≤ d`, and `d ≤ params.effectiveM` if `!unboundedM`),
if `sisEuclideanSucceedsReal params.n params.q params.lengthBound β d`, then
`targetBits ≤ log2CostReal model β d`! -/
def certifyEuclideanUnbounded (params : SISParams) (model : RedCostModel) (targetBits : Rat)
    (unboundedM : Bool := false) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  if params.n == 0 || params.q < 2 || params.lengthBound ≤ 0 || prec < 10 then false
  else
    let m := params.effectiveM
    let logQ := Interval.logRat (params.q : Rat) prec
    let logB := Interval.logRat params.lengthBound prec
    let bCut := model.unboundedBetaCutoff targetBits
    -- Low block `2 ≤ β ≤ 40` plus `[41, bCut - 1]` (tail `β ≥ bCut` certified analytically!)
    let lowOk :=
      if bCut ≤ 41 then
        checkEuclideanRange params.n m logQ logB model targetBits unboundedM false 2 (bCut - 1) 39 prec
      else
        checkEuclideanRange params.n m logQ logB model targetBits unboundedM false 2 40 39 prec &&
        checkEuclideanRange params.n m logQ logB model targetBits unboundedM false 41 (bCut - 1) (max 1 blockStep) prec
    lowOk

/-- **Kernel-Certified Provable (Blichfeldt–Stirling, GH-Free & GSA-Free) Unbounded Euclidean SIS Checker**:
Same global guarantee across ALL `β ≥ 2`, ALL valid `d`, and ALL 31 `RedCostModel`s, replacing
heuristic `logDeltaReal` with the proved non-asymptotic Blichfeldt–Stirling `logDeltaLiNguyenReal`! -/
def certifyEuclideanProvableUnbounded (params : SISParams) (model : RedCostModel) (targetBits : Rat)
    (unboundedM : Bool := false) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  if params.n == 0 || params.q < 2 || params.lengthBound ≤ 0 || prec < 10 then false
  else
    let m := params.effectiveM
    let logQ := Interval.logRat (params.q : Rat) prec
    let logB := Interval.logRat params.lengthBound prec
    let bCut := model.unboundedBetaCutoff targetBits
    checkEuclideanRange params.n m logQ logB model targetBits unboundedM true 2 (bCut - 1) (max 1 blockStep) prec

/-! #### Kernel-Certified Unbounded `ℓ_∞`-SIS Lower-Bound Checker -/

/-- Certified lower bound on `log2InfCostReal` over the 2D box `[bLo, bHi] × [dLo, dHi]`
(`2 ≤ bLo ≤ bHi`, `max (n + 1) bLo ≤ dLo ≤ dHi ≤ m`).
Uses certified `Interval.erf` upper bounds + sieve pool `N ≤ 2^{0.2075 β}` + exact Bernoulli
repetition lower bound `max(0, log₂(targetProb) - log2ExpSol)`! -/
def sisInfBoxCostLower (n : Nat) (logQ : Interval) (lenBound targetProbLog2Lo : Rat)
    (model : RedCostModel) (bLo bHi dLo dHi prec : Nat) : Rat :=
  let bkzLo : Rat :=
    if 40 ≤ bLo then model.unboundedCostBlockLower bLo bHi dLo prec else 0
  let logDI := sisLogDeltaBlock bLo bHi prec
  if logDI.lo ≤ 0 || logQ.lo ≤ 0 || dLo == 0 || dHi < dLo then bkzLo
  else
    -- Lower bound on `log ‖b_0‖` across ALL `β ∈ [bLo, bHi]` and `d' ∈ [dLo, dHi]`:
    -- both unconditional AM-GM and direct box lower bound hold simultaneously!
    let prodLo : Rat := (n : Rat) * logQ.lo * logDI.lo
    let amgmLo : Rat := 2 * (Interval.sqrtRat prodLo prec).lo - logDI.hi
    let boxLo : Rat := ((dLo - 1 : Nat) : Rat) * logDI.lo + ((n : Rat) / (dHi : Rat)) * logQ.lo
    let logNorm0Lo : Rat := max amgmLo boxLo
    -- Upper bound on `x = lenBound / (√2 · (exp(logNorm0Lo) / √dHi)) = lenBound · √(dHi / 2) / exp(logNorm0Lo)`
    let logBHi := (Interval.logRat lenBound prec).hi
    let halfLogHalfDHi := (Interval.logRat ((dHi : Rat) / 2) prec).hi / 2
    let logXHi : Rat := logBHi + halfLogHalfDHi - logNorm0Lo
    -- Soundness guard for `expRat` (`|arg| ≤ 1000000`) and `erfRat` (`x ≤ 6 ≤ 1000`):
    if logXHi ≥ 18 / 10 then
      -- `exp(1.8) ≈ 6.05`, conservatively upper-bound `erf(x) ≤ 1` (`repLo = 0`)
      bkzLo
    else
      let logXClamped : Rat := max (-100) logXHi
      let xHiRaw : Rat := (Interval.expRat logXClamped prec).hi
      if xHiRaw ≥ 6 || xHiRaw ≤ 0 then bkzLo
      else
        -- Round `xHi` outward to `min prec 12` bits so kernel `erfRat` stays ultra-fast!
        let xHi : Rat := min 6 (Interval.ceilDyadic (min prec 12) xHiRaw)
        let erfHi : Rat := (Interval.erfRat xHi prec).hi
        if erfHi ≥ 1 || erfHi ≤ 0 then bkzLo
        else
          let log2ErfHi : Rat := (Interval.log2 (Interval.point erfHi) prec).hi
          if log2ErfHi ≥ 0 then bkzLo
          else
            -- `d' ≥ dLo` and `log2ErfHi < 0 ⇒ d' * log2(erf) ≤ dLo * log2ErfHi`
            let log2ExpSolHi : Rat :=
              min 0 ((dLo : Rat) * log2ErfHi + (2075 / 10000 : Rat) * (bHi : Rat))
            let repLo : Rat := max 0 (targetProbLog2Lo - log2ExpSolHi)
            bkzLo + repLo

/-- Recursive 2D adaptive box checker for `ℓ_∞`-SIS over `[bLo, bHi] × [dLo, dHi]`. -/
def checkInf2DBox (n : Nat) (logQ : Interval) (lenBound targetProbLog2Lo : Rat)
    (model : RedCostModel) (targetBits : Rat) (bLo bHi dLo dHi prec : Nat) : Bool :=
  let rec go (loB hiB loD hiD : Nat) : Bool :=
    if loB > hiB ∨ loD > hiD ∨ hiD < loB then true
    else
      let effLoD := max loD loB
      if effLoD > hiD then true
      else
        let lb := sisInfBoxCostLower n logQ lenBound targetProbLog2Lo model loB hiB effLoD hiD prec
        if targetBits ≤ lb then true
        else if hiB - loB ≥ hiD - effLoD then
          if loB = hiB then false
          else
            let midB := (loB + hiB) / 2
            go loB midB effLoD hiD && go (midB + 1) hiB effLoD hiD
        else
          let midD := (effLoD + hiD) / 2
          go loB hiB effLoD midD && go loB hiB (midD + 1) hiD
  termination_by (hiB - loB) + (hiD - loD)
  decreasing_by all_goals omega
  go bLo bHi dLo dHi

/-- **Kernel-Certified Unbounded `ℓ_∞`-SIS Lower-Bound Checker (ALL 31 `RedCostModel`s)**:
Globally certifies `∀ β ≥ 2, ∀ ζ < m - n` (with `d' = m - ζ ≥ max (n + 1) β`),
`targetBits ≤ log2InfCostReal model n q lengthBound targetProb β d'` under GSA! -/
def certifyInfinityUnbounded (params : SISParams) (model : RedCostModel) (targetBits : Rat)
    (targetProb : Rat := 99 / 100) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  let m := params.effectiveM
  if params.n == 0 || params.q < 2 || params.lengthBound ≤ 0 ||
      m ≤ params.n || targetProb ≤ 0 || targetProb ≥ 1 || prec < 10 then
    false
  else
    let logQ := Interval.logRat (params.q : Rat) prec
    let targetProbLog2Lo := (Interval.log2 (Interval.point targetProb) prec).lo
    let bCut := model.unboundedBetaCutoff targetBits
    let dMinAll := params.n + 1
    -- Split `[2, min m (bCut - 1)]` into `2..40` and `[41, bHi]` in `blockStep`-sized strips
    let bMax := min m (bCut - 1)
    let lowOk :=
      if bMax < 2 then true
      else checkInf2DBox params.n logQ params.lengthBound targetProbLog2Lo model targetBits
        2 (min 40 bMax) dMinAll m prec
    if !lowOk then false
    else if bMax ≤ 40 then true
    else
      let rec sweep (cur : Nat) : Bool :=
        if cur > bMax then true
        else
          let hi := min bMax (cur + (blockStep - 1))
          if checkInf2DBox params.n logQ params.lengthBound targetProbLog2Lo model targetBits
              cur hi (max dMinAll cur) m prec then
            sweep (hi + 1)
          else false
      termination_by bMax + 1 - cur
      decreasing_by omega
      sweep 41

/-! #### Kernel-Certified Discrete Chernoff Bound & Unbounded Large-Norm SIS Checker -/

/-- Exact sum `∑_{k=k0}^{halfLo} expNegTerm k` for `log2LiftChernoffUpper` (`q ≤ 512`). -/
def chernoffPosSumExact (halfLo : Nat) (expNegTerm : Nat → Interval)
    (k : Nat) (acc : Interval) : Interval :=
  if k > halfLo then acc
  else chernoffPosSumExact halfLo expNegTerm (k + 1) (Interval.add acc (expNegTerm k)).roundOut
termination_by halfLo + 1 - k

/-- Monotone block upper-bound sum for `∑_{k=k0}^{halfLo} expNegTerm k` (`q > 64`). -/
def chernoffPosSumBlock (halfLo blkStride : Nat) (expNegTerm : Nat → Interval)
    (k : Nat) (acc : Interval) : Interval :=
  if k > halfLo then acc
  else
    let kEnd := min halfLo (k + blkStride)
    let cnt : Rat := ((kEnd - k + 1 : Nat) : Rat)
    let termHi := (expNegTerm k).hi
    let blkI : Interval := ⟨0, cnt * termHi⟩
    chernoffPosSumBlock halfLo blkStride expNegTerm (kEnd + 1) (Interval.add acc blkI).roundOut
termination_by halfLo + 1 - k
decreasing_by omega

/-- Certified outward-rounded interval upper bound on `log₂ Pr[∑_{i=1}^{n_q} U_i² ≤ sqRadius]`
for uniform centered `U_i ∈ Cube(q) = {-(q-1)/2, ..., q/2}` via the exact discrete Chernoff
inequality (`sis_lift_chernoff_bound`):
`log₂ Pr ≤ (t · sqRadius + n_q · ln((1/q) ∑_{u ∈ Cube(q)} exp(-t u²))) / ln 2` (`t ≥ 0`).
Evaluates each `exp(-t k²)` at fast 8-bit dyadic precision (clamped at `-20`), and for `q > 64`
groups `k ∈ [1, (q-1)/2]` into `≤ 17` monotone upper-bounding blocks so both tightness and fast
`decide +kernel` reduction hold for arbitrarily large `q`! -/
def log2LiftChernoffUpper (nQ : Nat) (sqRadius : Rat) (q : Nat) (t : Rat)
    (prec : Nat := 16) : Interval :=
  if nQ == 0 || q == 0 || t < 0 then Interval.point 0
  else
    let halfLo := (q - 1) / 2
    let expPrec := min prec 8
    let expTailHi := (Interval.expRat (-20) expPrec).hi
    let expNegTerm (k : Nat) : Interval :=
      let arg : Rat := -(t * ((k * k : Nat) : Rat))
      if arg < -20 then
        ⟨0, expTailHi⟩
      else
        Interval.expRat arg expPrec
    -- Sum `∑_{k=1}^{halfLo} exp(-t k²)` (exact for `q ≤ 64`, monotone block upper bound for `q > 64`)
    let posSum : Interval :=
      if halfLo == 0 then Interval.point 0
      else if q ≤ 64 then
        chernoffPosSumExact halfLo expNegTerm 1 (Interval.point 0)
      else
        chernoffPosSumBlock halfLo (halfLo / 16) expNegTerm 1 (Interval.point 0)
    -- Total `∑_{u ∈ Cube(q)} exp(-t u²) = 1 + 2 * posSum + (if q even then exp(-t (q/2)²) else 0)`
    let sum01 := Interval.add (Interval.point 1) (Interval.scaleNonneg 2 posSum)
    let totalSum :=
      if q % 2 == 0 then Interval.add sum01 (expNegTerm (q / 2))
      else sum01
    let mgf := Interval.divNat totalSum q prec
    if mgf.lo ≤ 0 then Interval.point 0
    else
      let logMgf := Interval.log mgf prec
      let lnBound := Interval.add (Interval.point (t * sqRadius))
        (Interval.scaleNonneg (nQ : Rat) logMgf)
      let log2Bound := Interval.divPos lnBound Interval.ln2 prec
      ⟨min 0 log2Bound.lo, min 0 log2Bound.hi⟩

/-- Pick the tightest sound Chernoff upper bound on `log₂ Pr[∑_{i=1}^{nQ} U_i² ≤ sqRadius]`
over a small rational grid of `t ≥ 0` (any `t ≥ 0` is unconditionally sound by `sis_lift_chernoff_bound`). -/
def bestChernoffUpperHi (nQ : Nat) (sqRadius : Rat) (q : Nat) (prec : Nat := 16) : Rat :=
  if nQ == 0 || q == 0 || sqRadius < 0 then 0
  else
    let mean : Rat := (nQ : Rat) * ((q * q : Nat) : Rat) / 12
    if sqRadius ≥ mean then 0
    else
      let sqPos : Rat := max 1 sqRadius
      -- Heuristic saddlepoint `t₀ ≈ nQ / (2 sqRadius)` and near-mean `t₁ ≈ 180 (mean - sqRadius) / (nQ q⁴)`
      let tSmallRaw : Rat := (nQ : Rat) / (2 * sqPos)
      let tSmall := Interval.ceilDyadic 16 tSmallRaw
      let q4 : Rat := ((q * q : Nat) : Rat) * ((q * q : Nat) : Rat)
      let tLinRaw : Rat := 180 * (mean - sqRadius) / ((nQ : Rat) * q4)
      let tLin := max 0 (Interval.ceilDyadic 16 tLinRaw)
      let cands : List Rat := [tLin, tSmall / 2, tSmall]
      cands.foldl (fun best t =>
        if t < 0 then best
        else min best (log2LiftChernoffUpper nQ sqRadius q t prec).hi
      ) 0

/-- Certified lower bound on the number of leading `q`-vectors `n_q(β)` across ALL `β ∈ [bLo, bHi]`:
`n - min n ⌊log(q) / (4 · logD_lo) + 1/2⌋` (conservative because `4 · logD_lo ≤ 4 · logDeltaReal β`). -/
def sisLargeNormNQBlockLower (n bLo bHi : Nat) (logQ : Interval) (prec : Nat) : Nat :=
  let logDI := sisLogDeltaBlock bLo bHi prec
  if logDI.lo ≤ 0 then 0
  else
    let ratioHi := (Interval.divPos logQ (Interval.scaleNonneg 4 logDI) prec).hi
    let kHi := (Interval.ratFloor (ratioHi + 1 / 2)).toNat
    n - min n kHi

/-- Whether `model` includes an additive `LLL(d) = d³` preprocessing term (`3 log₂ d`),
so `3 log₂(max d 1) ≤ log2CostReal model β d` unconditionally for ALL `β ≥ 2, d : ℕ`. -/
def hasLLLBase (model : RedCostModel) : Bool :=
  match model with
  | .ADPS16 _ | .ChaLoy21 | .BCSS23 => false
  | _ => true

/-- Certified `log₂` cost lower bound for Large-Norm Euclidean SIS (`lengthBound > q`)
on a single block `[bLo, bHi]` (`2 ≤ bLo ≤ bHi ≤ m`). -/
def sisLargeNormBlockCostLower (n q m : Nat) (lenBound targetProbLog2Lo : Rat)
    (logQ : Interval) (model : RedCostModel) (bLo bHi prec : Nat) : Rat :=
  let bkzLo : Rat :=
    if 40 ≤ bLo then model.unboundedCostBlockLower bLo bHi m prec
    else if 20 ≤ bLo && bLo = bHi then (model.log2Cost bLo m prec).lo
    else if hasLLLBase model then (RedCostModel.log2LLL m prec).lo
    else 0
  let nQLo := sisLargeNormNQBlockLower n bLo bHi logQ prec
  let lenSq : Rat := lenBound * lenBound
  let qSq : Rat := ((q * q : Nat) : Rat)
  let sqRad1 : Rat := lenSq - (4 / 3 : Rat) * qSq
  let sqRad2 : Rat := lenSq - 2 * qSq
  -- Conservative upper bounds on `log₂(4/3)/2 ≤ 2076/10000` and `log₂(3/2)/2 ≤ 2925/10000`
  let log2Sol1 : Option Rat :=
    if sqRad1 ≤ 0 then none
    else
      let liftHi := bestChernoffUpperHi nQLo sqRad1 q prec
      some ((2076 / 10000 : Rat) * (bHi : Rat) + liftHi)
  let log2Sol2 : Option Rat :=
    if sqRad2 ≤ 0 then none
    else
      let liftHi := bestChernoffUpperHi nQLo sqRad2 q prec
      some ((2925 / 10000 : Rat) * (bHi : Rat) + liftHi)
  match log2Sol1, log2Sol2 with
  | none, none => bkzLo + max 0 (targetProbLog2Lo + 1000000)
  | some s1, none =>
    let expSolHi := min 0 s1
    bkzLo + max 0 (targetProbLog2Lo - expSolHi)
  | none, some s2 =>
    let expSolHi := min 0 s2
    bkzLo + max 0 (targetProbLog2Lo - expSolHi)
  | some s1, some s2 =>
    let expSolHi := min 0 (max s1 s2)
    bkzLo + max 0 (targetProbLog2Lo - expSolHi)

/-- **Kernel-Certified Unbounded Large-Norm SIS Lower-Bound Checker (ALL 31 `RedCostModel`s)**:
Globally certifies `∀ β ≥ 2` (`β ≤ m`) and `∀ nQ ≥ sisLargeNormMinNQReal n q β` that the
Ducas–Espitau–Postlethwaite (`CRYPTO 2023`) large-norm lifting attack (both terminal-sieve
`√(4/3) q` and on-the-fly `√2 q` strategies, backed by exact finite-cube discrete Chernoff
probability over `Fin nQ → ZMod q`) has total `log₂` cost `≥ targetBits`! -/
def certifyLargeNormUnbounded (params : SISParams) (model : RedCostModel) (targetBits : Rat)
    (targetProb : Rat := 99 / 100) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  let m := params.effectiveM
  if params.n == 0 || params.q < 2 || params.lengthBound ≤ (params.q : Rat) ||
      m ≤ params.n || targetProb ≤ 0 || targetProb ≥ 1 || prec < 10 then
    false
  else
    let logQ := Interval.logRat (params.q : Rat) prec
    let targetProbLog2Lo := (Interval.log2 (Interval.point targetProb) prec).lo
    let bCut := model.unboundedBetaCutoff targetBits
    let bMax := min m (bCut - 1)
    let rec checkBlock (lo hi : Nat) : Bool :=
      if lo > hi then true
      else
        let lb := sisLargeNormBlockCostLower params.n params.q m params.lengthBound
          targetProbLog2Lo logQ model lo hi prec
        if targetBits ≤ lb then true
        else if lo = hi then false
        else
          let mid := (lo + hi) / 2
          checkBlock lo mid && checkBlock (mid + 1) hi
    termination_by hi - lo
    decreasing_by all_goals omega
    let lowOk :=
      if bMax < 2 then true
      else checkBlock 2 (min 40 bMax)
    if !lowOk then false
    else if bMax ≤ 40 then true
    else
      let rec sweep (cur : Nat) : Bool :=
        if cur > bMax then true
        else
          let hi := min bMax (cur + (blockStep - 1))
          if checkBlock cur hi then sweep (hi + 1) else false
      termination_by bMax + 1 - cur
      decreasing_by omega
      sweep 41

end FormalProof4FHE.LWE.Estimator.SIS
