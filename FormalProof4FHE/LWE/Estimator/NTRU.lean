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
public import FormalProof4FHE.LWE.Estimator.PrimalUSVP
public import FormalProof4FHE.LWE.Estimator.PrimalHybrid
public import FormalProof4FHE.LWE.Estimator.Guess
public import FormalProof4FHE.LWE.Estimator.TwoStep

@[expose] public section

/-!
# NTRU Concrete Security Estimator & Kernel-Certified Unbounded Lower Bounds

Pure `Std`-only implementation matching `lattice-estimator/estimator/ntru_parameters.py`,
`ntru_primal.py`, `ntru.py`, `schemes.py`, `util.py`, and `prob.py`, together with
`decide +kernel`-ready pure-`Rat` `Interval` unbounded lower-bound checkers across ALL 31
`RedCostModel`s:

1. **NTRU Parameters & Presets**: `NTRUType` (`matrix | circulant | fixed`), `NTRUParams`,
   `normalize`, `possiblyOverstretched`, `toLWEParams`, and all standard NTRU & Falcon SKR
   presets (`NTRUHPS2048509Enc`, `NTRUHPS2048677Enc`, `NTRUHPS4096821Enc`, `NTRUHRSS701Enc`,
   `Falcon512_SKR`, `Falcon1024_SKR`).
2. **Concrete Estimators**:
   - `estimateUSVP`: homogeneous embedding (`tau = none`, `d ∈ [n, 2n]`, `Vol = q^{d-n} ξ^n`)
     supporting `GSA`, `ZGSA`, `CN11`, `PnJBKZ`, `LiNguyen`, `SDBKZ`, `BSW18`.
   - `estimateDSD`: exact `PrimalDSD` (`DSL_logvol_matrix`, `DSL_logvol_circulant`,
     `DSL_logvol_circulant_fixed`, `digammaFloat`, `zetaLogDerivFloat`, `chiSquaredCdfFloat`,
     `conditionalChiSquaredFloat`, `dsliVolsFloat`, `probDsdFloat`, tour loop `⌊n²/β²⌋ + 3`).
   - `estimateBDD` & `estimateHybrid`: homogeneous NTRU BDD and primal hybrid (`babai`/`mitm`)
     without Kannan `tau` (`svp_dim = eta`).
   - `estimateRough`, `estimateFull`, `estimateTight` (the latter integrating `Simulator.estimateNTRUFatigue`,
     `Simulator.estimateSubfieldAttack`, and `Simulator.estimateTwistedPHS`).
3. **Kernel-Certified Unbounded Lower-Bound Checkers (pure `Rat` `Interval`, ALL 31 models)**:
   - `precomputeGuard`
   - `certifyUSVPUnbounded`
   - `certifyUSVPProvableProfileUnbounded` (GH-free & GSA-free Blichfeldt–Stirling / Mordell)
   - `certifyBDDUnbounded` (homogeneous NTRU BDD without Kannan `tau`)
   - `certifyDSDUnbounded` (dense-sublattice volume-threshold lower bound across `k ∈ [1, n]`).

Formal soundness theorems over `ℝ` live in `FormalProof4FHE.LWE.Estimator.NTRUTheory`.
-/

namespace FormalProof4FHE.LWE.Estimator.NTRU

/-! ### 1. NTRU Types, Parameters, Normalization, and Presets -/

/-- Structural geometry of an NTRU instance, matching `NTRUParameters.ntru_type`. -/
inductive NTRUType where
  /-- General matrix NTRU (`"matrix"`). -/
  | matrix
  /-- Circulant / polynomial ring NTRU (`"circulant"`). -/
  | circulant
  /-- Circulant NTRU with fixed geometry (`"fixed"`). -/
  | fixed
  deriving Repr, BEq, DecidableEq

namespace NTRUType

def name : NTRUType → String
  | .matrix => "matrix"
  | .circulant => "circulant"
  | .fixed => "fixed"

end NTRUType

/-- Parameters of an NTRU problem instance, mirroring `estimator.ntru_parameters.NTRUParameters`. -/
structure NTRUParams where
  /-- Ring / secret dimension `n`. -/
  n : Nat
  /-- Modulus `q`. -/
  q : Nat
  /-- Secret distribution `χ_s`. -/
  xs : NoiseDist
  /-- Error / second secret distribution `χ_e`. -/
  xe : NoiseDist
  /-- Sample count `m` (`0` is normalized to `n`, matching `NTRUParameters.__post_init__`). -/
  m : Nat := 0
  /-- Geometry type (`matrix`, `circulant`, or `fixed`). -/
  ntruType : NTRUType := .matrix
  /-- Optional human-readable scheme tag. -/
  tag : String := ""
  deriving Repr, BEq, DecidableEq

namespace NTRUParams

/-- Effective sample count (`n` whenever `m == 0`). -/
def effectiveM (p : NTRUParams) : Nat :=
  if p.m == 0 then p.n else p.m

/-- Convert to `LWEParams` with `m := some p.effectiveM`, `ringDegree := 1` for `.matrix`
and `p.n` for `.circulant`/`.fixed`, `moduleRank := 0` for `.matrix` and `1` otherwise. -/
def toLWEParams (p : NTRUParams) : LWEParams :=
  { n := p.n
  , q := p.q
  , xs := p.xs
  , xe := p.xe
  , m := some p.effectiveM
  , tag := p.tag
  , ringDegree := if p.ntruType == .matrix then 1 else p.n
  , moduleRank := if p.ntruType == .matrix then 0 else 1 }

/-- Compare whether `xe` is strictly narrower than `xs` in standard deviation. -/
def xeNarrowerThanXs (p : NTRUParams) (prec : Nat := defaultPrec) : Bool :=
  let se := p.xe.stddevInterval p.effectiveM prec
  let ss := p.xs.stddevInterval p.n prec
  if se.hi < ss.lo then true
  else if ss.hi < se.lo then false
  else se.mid < ss.mid

/-- Compare whether `xs ≤ xe` in standard deviation. -/
def xsLeXe (p : NTRUParams) (prec : Nat := defaultPrec) : Bool :=
  let se := p.xe.stddevInterval p.effectiveM prec
  let ss := p.xs.stddevInterval p.n prec
  if ss.hi ≤ se.lo then true
  else if se.hi < ss.lo then false
  else ss.mid ≤ se.mid

/-- Normal-form transformation matching `NTRUParameters.normalize`:
swaps `xs` and `xe` when `xe.stddev < xs.stddev`, and normalizes `m := n`. -/
def normalize (p : NTRUParams) (prec : Nat := defaultPrec) : NTRUParams :=
  let pBase : NTRUParams := { p with m := p.n }
  if pBase.xeNarrowerThanXs prec then
    { pBase with xs := p.xe, xe := p.xs, m := p.n }
  else
    pBase

/-- Bai-Galbraith scaling factor `ξ = max(1, σ_e / σ_s)` matching `PrimalUSVP._xi_factor`. -/
def xiInterval (p : NTRUParams) (prec : Nat := defaultPrec) : Interval :=
  p.toLWEParams.xiInterval prec

/-- Overstretched NTRU fatigue lower bound `⌊n^{2.484} / e^6⌋`, matching `conf.py:ntru_fatigue_lb`. -/
def fatigueLowerBound (n : Nat) : Nat :=
  if n == 0 then 0
  else
    let lbF : Float := Float.pow (Float.ofNat n) 2.484 / Float.exp 6.0
    if lbF ≤ 0.0 then 0 else lbF.floor.toUInt64.toNat

/-- Whether `q ≥ ⌊n^{2.484} / e^6⌋` (`NTRUParameters.possibly_overstretched`). -/
def possiblyOverstretched (p : NTRUParams) : Bool :=
  p.q ≥ fatigueLowerBound p.n

/-- Whether `xs` and `xe` have equal standard deviations (required by `PrimalDSD`). -/
def sameStddev (p : NTRUParams) (prec : Nat := defaultPrec) : Bool :=
  if p.xs == p.xe && !p.xs.hasFixedHammingWeight then true
  else
    let vs := p.xs.varianceInterval p.n prec
    let ve := p.xe.varianceInterval p.effectiveM prec
    vs.lo ≤ ve.hi && ve.lo ≤ vs.hi &&
      (let diff := if vs.mid ≥ ve.mid then vs.mid - ve.mid else ve.mid - vs.mid
       diff ≤ (1 / 1000000 : Rat) * max 1 vs.mid)

/-- Convenience updaters matching `NTRUParameters.updated`. -/
def withQ (p : NTRUParams) (q : Nat) : NTRUParams := { p with q }
def withXs (p : NTRUParams) (xs : NoiseDist) : NTRUParams := { p with xs }
def withXe (p : NTRUParams) (xe : NoiseDist) : NTRUParams := { p with xe }
def withType (p : NTRUParams) (t : NTRUType) : NTRUParams := { p with ntruType := t }

end NTRUParams

/-! Standard NIST PQC Round 3 NTRU & Falcon SKR presets (`lattice-estimator/estimator/schemes.py`). -/
namespace NTRUPresets

/-- `NTRUHPS2048509Enc`: `n = 508, q = 2048, Xs = UniformMod(3), Xe = SparseTernary(127, 127)`. -/
def NTRUHPS2048509Enc : NTRUParams :=
  { n := 508
  , q := 2048
  , xs := NoiseDist.uniformMod 3
  , xe := .sparseTernary 127 127
  , m := 508
  , ntruType := .matrix
  , tag := "NTRUHPS2048509Enc" }

/-- `NTRUHPS2048677Enc`: `n = 676, q = 2048, Xs = UniformMod(3), Xe = SparseTernary(127, 127)`. -/
def NTRUHPS2048677Enc : NTRUParams :=
  { n := 676
  , q := 2048
  , xs := NoiseDist.uniformMod 3
  , xe := .sparseTernary 127 127
  , m := 676
  , ntruType := .matrix
  , tag := "NTRUHPS2048677Enc" }

/-- `NTRUHPS4096821Enc`: `n = 820, q = 4096, Xs = UniformMod(3), Xe = SparseTernary(255, 255)`. -/
def NTRUHPS4096821Enc : NTRUParams :=
  { n := 820
  , q := 4096
  , xs := NoiseDist.uniformMod 3
  , xe := .sparseTernary 255 255
  , m := 820
  , ntruType := .matrix
  , tag := "NTRUHPS4096821Enc" }

/-- `NTRUHRSS701Enc`: `n = 700, q = 8192, Xs = UniformMod(3), Xe = UniformMod(3)`. -/
def NTRUHRSS701Enc : NTRUParams :=
  { n := 700
  , q := 8192
  , xs := NoiseDist.uniformMod 3
  , xe := NoiseDist.uniformMod 3
  , m := 700
  , ntruType := .matrix
  , tag := "NTRUHRSS701" }

/-- `Falcon512_SKR`: `n = 512, q = 12289, Xs = Xe = DiscreteGaussian(4.0532), circulant`. -/
def Falcon512_SKR : NTRUParams :=
  { n := 512
  , q := 12289
  , xs := .discreteGaussian (40532 / 10000)
  , xe := .discreteGaussian (40532 / 10000)
  , m := 512
  , ntruType := .circulant
  , tag := "Falcon512_SKR" }

/-- `Falcon1024_SKR`: `n = 1024, q = 12289, Xs = Xe = DiscreteGaussian(2.866), circulant`. -/
def Falcon1024_SKR : NTRUParams :=
  { n := 1024
  , q := 12289
  , xs := .discreteGaussian (2866 / 1000)
  , xe := .discreteGaussian (2866 / 1000)
  , m := 1024
  , ntruType := .circulant
  , tag := "Falcon1024_SKR" }

/-- `sntrup653` (Streamlined NTRU Prime 653, `w = 288`):
`n = 653, q = 4621, Xs = SparseTernary(144, 144), Xe = UniformMod(3), circulant`. -/
def sntrup653 : NTRUParams :=
  { n := 653
  , q := 4621
  , xs := .sparseTernary 144 144
  , xe := NoiseDist.uniformMod 3
  , m := 653
  , ntruType := .circulant
  , tag := "sntrup653" }

/-- `sntrup761` (Streamlined NTRU Prime 761, `w = 286`):
`n = 761, q = 4591, Xs = SparseTernary(143, 143), Xe = UniformMod(3), circulant`. -/
def sntrup761 : NTRUParams :=
  { n := 761
  , q := 4591
  , xs := .sparseTernary 143 143
  , xe := NoiseDist.uniformMod 3
  , m := 761
  , ntruType := .circulant
  , tag := "sntrup761" }

/-- `sntrup857` (Streamlined NTRU Prime 857, `w = 322`):
`n = 857, q = 5167, Xs = SparseTernary(161, 161), Xe = UniformMod(3), circulant`. -/
def sntrup857 : NTRUParams :=
  { n := 857
  , q := 5167
  , xs := .sparseTernary 161 161
  , xe := NoiseDist.uniformMod 3
  , m := 857
  , ntruType := .circulant
  , tag := "sntrup857" }

/-- `NTRU_FHE_1024` (mod-`q` FHE NTRU at `N = 1024`):
`n = 1024, q = 2^27, Xs = UniformMod(3), Xe = UniformMod(3), circulant`. -/
def NTRU_FHE_1024 : NTRUParams :=
  { n := 1024
  , q := 2 ^ 27
  , xs := NoiseDist.uniformMod 3
  , xe := NoiseDist.uniformMod 3
  , m := 1024
  , ntruType := .circulant
  , tag := "NTRU_FHE_1024" }

/-- `NTRU_FHE_2048` (mod-`q` FHE NTRU at `N = 2048`):
`n = 2048, q = 2^54, Xs = UniformMod(3), Xe = UniformMod(3), circulant`. -/
def NTRU_FHE_2048 : NTRUParams :=
  { n := 2048
  , q := 2 ^ 54
  , xs := NoiseDist.uniformMod 3
  , xe := NoiseDist.uniformMod 3
  , m := 2048
  , ntruType := .circulant
  , tag := "NTRU_FHE_2048" }

end NTRUPresets

/-- Complete registry of built-in NTRU, Falcon SKR, NTRU Prime, and NTRU-FHE presets. -/
def allPresets : List (String × NTRUParams) :=
  [ ("NTRUHPS2048509Enc", NTRUPresets.NTRUHPS2048509Enc)
  , ("NTRUHPS2048677Enc", NTRUPresets.NTRUHPS2048677Enc)
  , ("NTRUHPS4096821Enc", NTRUPresets.NTRUHPS4096821Enc)
  , ("NTRUHRSS701Enc", NTRUPresets.NTRUHRSS701Enc)
  , ("Falcon512_SKR", NTRUPresets.Falcon512_SKR)
  , ("Falcon1024_SKR", NTRUPresets.Falcon1024_SKR)
  , ("sntrup653", NTRUPresets.sntrup653)
  , ("sntrup761", NTRUPresets.sntrup761)
  , ("sntrup857", NTRUPresets.sntrup857)
  , ("NTRU_FHE_1024", NTRUPresets.NTRU_FHE_1024)
  , ("NTRU_FHE_2048", NTRUPresets.NTRU_FHE_2048) ]

/-- Look up a built-in NTRU preset by name (exact or case-insensitive). -/
def lookupPreset (name : String) : Option NTRUParams :=
  match allPresets.find? (fun kv => kv.1 == name) with
  | some (_, p) => some p
  | none =>
    let low := name.toLower
    match allPresets.find? (fun kv => kv.1.toLower == low || kv.2.tag.toLower == low) with
    | some (_, p) => some p
    | none => none

/-! ### 2. Homogeneous NTRU Precomputation & Quadratic Helpers (Pure `Rat` `Interval`) -/

/-- Cached precomputed logarithms of a normalized homogeneous NTRU instance (`Vol = q^{d-n} ξ^n`). -/
structure NTRUPrecomp where
  params : NTRUParams
  n : Nat
  q : Nat
  dMax : Nat
  logQ : Interval
  logSigmaE : Interval
  logXi : Interval
  sigmaESq : Interval
  sigmaSSq : Interval
  /-- Constant term `c = n * (log ξ - log q)` of the homogeneous NTRU uSVP quadratic. -/
  quadC : Interval
  deriving Repr

/-- Decidable parameter soundness guard ensuring `n ≥ 1`, `q ≥ 2`, `0 < varE`, `0 < varS`,
`0 < sigE`, `0 < xi`, and exact `xiSoundGuard` for `toLWEParams`. -/
def precomputeGuard (rawParams : NTRUParams) (prec : Nat := 16) : Bool :=
  let p := rawParams.normalize prec
  let lwe := p.toLWEParams
  let varE := p.xe.varianceInterval p.effectiveM prec
  let varS := p.xs.varianceInterval p.n prec
  let sigE := p.xe.stddevInterval p.effectiveM prec
  let sigS := p.xs.stddevInterval p.n prec
  let xi := lwe.xiInterval prec
  let xiOk : Bool :=
    (lwe.xs == lwe.xe && !lwe.xs.hasFixedHammingWeight) ||
    (decide (sigE.hi ≤ sigS.lo) && decide (0 < sigS.lo)) ||
    (!(lwe.xeNarrowerThanXs prec) && lwe.xsLeXe prec && decide (0 < sigS.lo))
  decide (1 ≤ p.n) &&
  decide (2 ≤ p.q) &&
  decide (0 < varE.lo) &&
  decide (0 < varS.lo) &&
  decide (0 < sigE.lo) &&
  decide (0 < xi.lo) &&
  xiOk

/-- Precompute normalized homogeneous NTRU constants (`dMax = 2 * n`, `quadC = n * (log ξ - log q)`). -/
def precompute (rawParams : NTRUParams) (prec : Nat := defaultPrec) : NTRUPrecomp :=
  let p := rawParams.normalize prec
  let lwe := p.toLWEParams
  let sigmaESq := p.xe.varianceInterval p.effectiveM prec
  let sigmaSSq := p.xs.varianceInterval p.n prec
  let sigmaE := p.xe.stddevInterval p.effectiveM prec
  let xi := lwe.xiInterval prec
  let logQ := Interval.logRat (p.q : Rat) prec
  let logSigmaE := Interval.log sigmaE prec
  let logXi := Interval.log xi prec
  let quadC := (Interval.scaleNonneg (p.n : Rat) (Interval.sub logXi logQ)).roundOut prec
  { params := p
  , n := p.n
  , q := p.q
  , dMax := 2 * p.n
  , logQ
  , logSigmaE
  , logXi
  , sigmaESq
  , sigmaSSq
  , quadC }

/-- Homogeneous NTRU uSVP left-hand side `(1/2) ln(β σ_e²)`. -/
def usvpLhs (pre : NTRUPrecomp) (beta : Nat) (prec : Nat := defaultPrec) : Interval :=
  let inside := Interval.scaleNonneg (beta : Rat) pre.sigmaESq
  Interval.scaleNonneg (1 / 2) (Interval.log inside prec)

/-- Homogeneous NTRU uSVP right-hand side `(2β - d - 1) ln δ(β) + ((d - n) ln q + n ln ξ) / d`. -/
def usvpRhs (pre : NTRUPrecomp) (beta d : Nat) (prec : Nat := defaultPrec) : Interval :=
  let logD := logDeltaInterval beta prec
  let coeff : Int := 2 * (beta : Int) - (d : Int) - 1
  let term1 := Interval.mulRound (Interval.ofInt coeff) logD prec
  let logVol := Interval.add
    (Interval.scaleNonneg ((d - pre.n : Nat) : Rat) pre.logQ)
    (Interval.scaleNonneg (pre.n : Rat) pre.logXi)
  let term2 := Interval.divPos logVol (Interval.ofNat d) prec
  (Interval.add term1 term2).roundOut prec

/-- Certified homogeneous NTRU quadratic coefficients `(a, b, c)` for
`d · (rhs(β, d) - lhs(β)) = a d² + b d + c` using an arbitrary `logD` enclosure. -/
def usvpQuadCoeffsWithLogD (pre : NTRUPrecomp) (bLo bHi : Nat) (logD : Interval)
    (prec : Nat := defaultPrec) : (Interval × Interval × Interval) :=
  let a := Interval.neg logD
  let coeffI : Interval := ⟨((2 * bLo - 1 : Nat) : Rat), ((2 * bHi - 1 : Nat) : Rat)⟩
  let lhsI : Interval :=
    if bLo == bHi then usvpLhs pre bLo prec
    else
      let lLo := (usvpLhs pre bLo prec).lo
      let lHi := (usvpLhs pre bHi prec).hi
      ⟨lLo, max lLo lHi⟩
  let b := (Interval.sub (Interval.add (Interval.mulRound coeffI logD prec) pre.logQ) lhsI).roundOut prec
  (a, b, pre.quadC)

/-- Decidable certificate that NO `d ∈ [max n bLo, 2 n]` can satisfy the homogeneous NTRU uSVP
condition for any `β ∈ [bLo, bHi]` whose `ln δ(β)` lies in `logD`. -/
def noDSucceedsWithLogD (pre : NTRUPrecomp) (bLo bHi : Nat) (logD : Interval)
    (prec : Nat := 16) : Bool :=
  let (a, b, c) := usvpQuadCoeffsWithLogD pre bLo bHi logD prec
  if a.hi ≥ 0 then false
  else
    let fourAC := Interval.mulRound (Interval.scaleNonneg 4 a) c prec
    let disc := Interval.sub (Interval.mulRound b b prec) fourAC
    if disc.hi < 0 then true
    else
      let negTwoA := Interval.scaleNonneg 2 (Interval.neg a)
      if negTwoA.lo ≤ 0 then false
      else
        let dPeak := Interval.divPos b negTwoA prec
        let dMinNat : Nat := max pre.n bLo
        let dMaxNat : Nat := pre.dMax
        let dMin : Rat := (dMinNat : Rat)
        let dMax : Rat := (dMaxNat : Rat)
        let evalQ (dI : Interval) : Interval :=
          let ad2 := Interval.mulRound a (Interval.mulRound dI dI prec) prec
          let bd := Interval.mulRound b dI prec
          Interval.add (Interval.add ad2 bd) c
        if dMax < dMin then true
        else if dPeak.hi ≤ dMin then decide ((evalQ (Interval.point dMin)).hi < 0)
        else if dMax ≤ dPeak.lo then decide ((evalQ (Interval.point dMax)).hi < 0)
        else false

/-- Certified lower bound on any `d ∈ [max n β, 2 n]` satisfying the homogeneous NTRU uSVP
quadratic at `β` with `ln δ(β) ∈ logD`. -/
def certifiedDLowerBoundWithLogD (pre : NTRUPrecomp) (beta : Nat) (logD : Interval)
    (prec : Nat := 16) : Nat :=
  let base := max pre.n beta
  let (a, b, c) := usvpQuadCoeffsWithLogD pre beta beta logD prec
  if a.hi ≥ 0 then base
  else
    let fourAC := Interval.mulRound (Interval.scaleNonneg 4 a) c prec
    let disc := Interval.sub (Interval.mulRound b b prec) fourAC
    if disc.hi < 0 then base
    else
      let negTwoA := Interval.scaleNonneg 2 (Interval.neg a)
      if negTwoA.lo ≤ 0 then base
      else
        let sqrtDisc := Interval.sqrt ⟨max 0 disc.lo, max 0 disc.hi⟩ prec
        let d1 := Interval.divPos (Interval.sub b sqrtDisc) negTwoA prec
        if d1.lo ≤ (base : Rat) then base
        else max base (Interval.ratCeil d1.lo).toNat

/-- Find the smallest candidate `d ∈ [max n β, 2 n]` satisfying the homogeneous NTRU GSA uSVP
condition, returning `(d, isStrict)`. -/
def solveForDHomog (pre : NTRUPrecomp) (beta : Nat) (prec : Nat := defaultPrec) :
    Option (Nat × Bool) :=
  let logD := logDeltaInterval beta prec
  let (a, b, c) := usvpQuadCoeffsWithLogD pre beta beta logD prec
  if a.hi ≥ 0 then none
  else
    let fourAC := Interval.mulRound (Interval.scaleNonneg 4 a) c prec
    let disc := Interval.sub (Interval.mulRound b b prec) fourAC
    if disc.hi < 0 then none
    else
      let negTwoA := Interval.scaleNonneg 2 (Interval.neg a)
      if negTwoA.lo ≤ 0 then none
      else
        let sqrtDisc := Interval.sqrt ⟨max 0 disc.lo, max 0 disc.hi⟩ prec
        let d1 := Interval.divPos (Interval.sub b sqrtDisc) negTwoA prec
        let dMin : Nat := max pre.n beta
        let dCand0 : Nat :=
          if d1.lo ≤ (pre.n : Rat) then pre.n
          else (Interval.ratCeil d1.lo).toNat
        let dCand1 : Nat := max dCand0 dMin
        let dCand2 : Nat :=
          if dCand1 == beta && dCand1 < pre.dMax then dCand1 + 1 else dCand1
        let lhs := usvpLhs pre beta prec
        let checkD (d : Nat) : Option (Nat × Bool) :=
          if d > pre.dMax then none
          else
            let rhs := usvpRhs pre beta d prec
            if lhs.hi ≤ rhs.lo then some (d, true)
            else if lhs.lo ≤ rhs.hi then some (d, false)
            else none
        let rec scan (offset : Nat) : Option (Nat × Bool) :=
          if offset > 8 then none
          else
            match checkD (dCand2 + offset) with
            | some res => some res
            | none => scan (offset + 1)
        termination_by 9 - offset
        match scan 0 with
        | some res => some res
        | none =>
          -- Fallback when coarse `prec` widens `d1.lo` beyond 8 from the root:
          -- binary-search the concave increasing branch `[dCand2, dPeakNat]`.
          let dPeakMid := (Interval.divPos b negTwoA prec).mid
          let dPeakNat : Nat :=
            if dPeakMid ≤ (dCand2 : Rat) then dCand2
            else min pre.dMax (Interval.ratCeil dPeakMid).toNat
          if dPeakNat > pre.dMax then none
          else
            match checkD dPeakNat with
            | none => none
            | some _ =>
              let rec bsearch (lo hi : Nat) : Nat :=
                if lo ≥ hi then lo
                else
                  let mid := (lo + hi) / 2
                  if (checkD mid).isSome then bsearch lo mid
                  else bsearch (mid + 1) hi
              termination_by hi - lo
              checkD (bsearch dCand2 dPeakNat)

/-! ### 3. Fast `Float` Basis-Profile Simulators & Special Functions for NTRU -/

def eulerGammaFloat : Float := 0.5772156649015329

/-- Full double-precision Lanczos approximation of `ln Γ(x)` for `x > 0`. -/
def lgammaFloat (x : Float) : Float :=
  if x ≤ 0.0 then 0.0
  else
    -- Shift small `x` up via `Γ(x + 1) = x Γ(x)` then Stirling/Bernoulli for `x ≥ 8`
    Id.run do
      let mut xv := x
      let mut shift := 0.0
      while xv < 8.0 do
        shift := shift - Float.log xv
        xv := xv + 1.0
      let inv := 1.0 / xv
      let inv2 := inv * inv
      let stir := (xv - 0.5) * Float.log xv - xv + 0.9189385332046727 +
        inv * (1.0 / 12.0 - inv2 * (1.0 / 360.0 - inv2 * (1.0 / 1260.0 - inv2 * (1.0 / 1680.0))))
      return shift + stir

/-- Full double-precision digamma function `ψ(x) = Γ'(x) / Γ(x)` for `x > 0`
(exact recurrence to `x ≥ 8` + 6-term Bernoulli asymptotic expansion, error `< 1e-13`). -/
def digammaFloat (x : Float) : Float :=
  if x ≤ 0.0 then 0.0
  else
    Id.run do
      let mut xv := x
      let mut res := 0.0
      while xv < 8.0 do
        res := res - 1.0 / xv
        xv := xv + 1.0
      let inv := 1.0 / xv
      let inv2 := inv * inv
      let asym := Float.log xv - 0.5 * inv -
        inv2 * (1.0 / 12.0 - inv2 * (1.0 / 120.0 - inv2 * (1.0 / 252.0 -
          inv2 * (1.0 / 240.0 - inv2 * (1.0 / 132.0)))))
      return res + asym

/-- Exact Riemann zeta logarithmic derivative `ζ'(d) / ζ(d)` for integer `d ≥ 2`,
matching `util.py: zeta_prime_precomputed[d] / zeta_precomputed[d]` to ~15 digits:
exact 16-digit lookup table for `d = 2..15`, prime sum `-∑_p ln(p) / (p^d - 1)` for `16 ≤ d < 60`,
and `0.0` for `d ≥ 60` (`|ζ'(60)/ζ(60)| < 10^{-18}`). -/
def zetaLogDerivFloat (d : Nat) : Float :=
  match d with
  | 2 => -0.5699609930927659
  | 3 => -0.1648226821582766
  | 4 => -0.0636697649553679
  | 5 => -0.0275561921915302
  | 6 => -0.0126330690325110
  | 7 => -0.0059835585706384
  | 8 => -0.0028901683080468
  | 9 => -0.0014131440788117
  | 10 => -0.0006963404452840
  | 11 => -0.0003448518005384
  | 12 => -0.0001713406812167
  | 13 => -0.0000853134395582
  | 14 => -0.0000425388879542
  | 15 => -0.0000212304361314
  | _ =>
    if d < 2 || d ≥ 60 then 0.0
    else
      let df := Float.ofNat d
      let primes : List Float := [2.0, 3.0, 5.0, 7.0, 11.0, 13.0, 17.0, 19.0]
      primes.foldl (fun acc p =>
        let pd := Float.pow p df
        acc - Float.log p / (pd - 1.0)) 0.0

/-- Regularized lower incomplete gamma `P(k/2, x/2) = Pr[X ~ χ²_k : X ≤ x]` (`k ≥ 0, x ≥ 0`),
matching `prob.py: chi_squared_cdf[k](x)` to ~14 digits across ALL `k` and extreme tails:
series expansion for `x/2 < k/2 + 1`, Lentz continued fraction for `x/2 ≥ k/2 + 1`. -/
def chiSquaredCdfFloat (k : Nat) (x : Float) : Float :=
  if k == 0 then 1.0
  else if x ≤ 0.0 then 0.0
  else
    let a := 0.5 * Float.ofNat k
    let z := 0.5 * x
    let lga := lgammaFloat a
    let logPrefix := a * Float.log z - z - lga
    if z < a + 1.0 then
      if logPrefix < -700.0 then 0.0
      else
        Id.run do
          let mut ap := a
          let mut term := 1.0 / a
          let mut sum := term
          for _ in [0:400] do
            ap := ap + 1.0
            term := term * z / ap
            sum := sum + term
            let absT := if term < 0.0 then -term else term
            let absS := if sum < 0.0 then -sum else sum
            if absT ≤ absS * 1e-14 then break
          let val := Float.exp logPrefix * sum
          return if val < 0.0 then 0.0 else if val > 1.0 then 1.0 else val
    else
      if logPrefix < -700.0 then 1.0
      else
        Id.run do
          let mut b := z + 1.0 - a
          let mut c := 1e30
          let mut d := 1.0 / (if b == 0.0 then 1e-30 else b)
          let mut h := d
          for i in [1:400] do
            let fi := Float.ofNat i
            let an := -fi * (fi - a)
            b := b + 2.0
            d := an * d + b
            let absD := if d < 0.0 then -d else d
            if absD < 1e-30 then d := 1e-30
            c := b + an / c
            let absC := if c < 0.0 then -c else c
            if absC < 1e-30 then c := 1e-30
            d := 1.0 / d
            let del := d * c
            h := h * del
            let diff := if del ≥ 1.0 then del - 1.0 else 1.0 - del
            if diff < 1e-14 then break
          let q := Float.exp logPrefix * h
          let p := 1.0 - q
          return if p < 0.0 then 0.0 else if p > 1.0 then 1.0 else p

/-- Exact port of `prob.py: conditional_chi_squared(d1, d2, lt, l2)`. -/
def conditionalChiSquaredFloat (d1 d2 : Nat) (lt l2 : Float) : Float :=
  if d1 == 0 || d2 == 0 || l2 ≤ 0.0 || lt ≤ 0.0 then 0.0
  else
    let pe2 := chiSquaredCdfFloat d2 l2
    if pe2 ≤ 0.0 then 0.0
    else
      let steps := max 1 (5 * (d1 + d2))
      let stepsF := Float.ofNat steps
      Id.run do
        let mut proba := 0.0
        for idx in [0:steps] do
          let i := steps - 1 - idx
          let iF := Float.ofNat i
          let l2Min := iF * l2 / stepsF
          let l2Mid := (iF + 0.5) * l2 / stepsF
          let l2Max := (iF + 1.0) * l2 / stepsF
          let pc2 := (chiSquaredCdfFloat d2 l2Max - chiSquaredCdfFloat d2 l2Min) / pe2
          let pe1 := chiSquaredCdfFloat d1 (lt - l2Mid)
          proba := proba + pc2 * pe1
        return if proba < 0.0 then 0.0 else if proba > 1.0 then 1.0 else proba

/-- Exact `log_gh(d, logvol)` in `Float`, matching `util.py: log_gh` (exact `ghConstant` table for
`d < 49` and `lgammaFloat` for `d ≥ 49`). -/
def logGHExactFloat (d : Nat) (logVol : Float := 0.0) : Float :=
  if d == 0 then 0.0
  else if d < 49 then
    ratToFloat (Interval.ghConstant d) + logVol / Float.ofNat d
  else
    let df := Float.ofNat d
    let ballLogV := 0.5 * df * Float.log flPi - lgammaFloat (0.5 * df + 1.0)
    (logVol - ballLogV) / df

/-- Fast `Float` homogeneous `GSA` natural-log basis profile `log ‖b_i*‖` (`i = 0 .. d - 1`). -/
def gsaProfileFloat (d n q beta : Nat) (logXi : Float) : Array Float :=
  if d == 0 then #[]
  else
    let logQ := natLogFloat q
    let logVol := Float.ofNat (d - n) * logQ + Float.ofNat n * logXi
    let avg := logVol / Float.ofNat d
    let logD := logDeltaFloat beta
    let df := Float.ofNat d
    Array.ofFn (n := d) fun i => (df - 1.0 - 2.0 * Float.ofNat i.val) * logD + avg

/-- Fast `Float` homogeneous `ZGSA` natural-log basis profile (`[AC:DucWoe21]`),
exact port of `simulator.py: ZGSA` with `tau = False`. -/
def zgsaProfileFloat (d n q beta : Nat) (logXi : Float) : Array Float :=
  if d == 0 then #[]
  else
    let logQ := natLogFloat q
    let numQ := d - n
    let slopeF : Float :=
      if beta ≤ 60 then ratToFloat (Simulator.smallSlopeT8 beta)
      else if beta ≤ 70 then
        let ratio := Float.ofNat (70 - beta) / 10.0
        let s60 := ratToFloat (Simulator.smallSlopeT8 60)
        let s70 := 2.0 * logGHExactFloat 70 0.0 / 69.0
        ratio * s60 + (1.0 - ratio) * s70
      else
        2.0 * logGHExactFloat beta 0.0 / Float.ofNat (beta - 1)
    let avg := 0.5 * (logQ + logXi)
    let halfGap := 0.5 * (logQ - logXi)
    let arr := Id.run do
      let mut prof := Array.ofFn (n := d) fun i => if i.val < numQ then logQ else logXi
      let mut diff := 0.5 * slopeF
      for i in [0:numQ] do
        if diff > halfGap then break
        let low := numQ - i - 1
        let high := numQ + i
        if low < prof.size then prof := prof.set! low (avg + diff)
        if high < prof.size then prof := prof.set! high (avg - diff)
        diff := diff + slopeF
      -- Sort descending (insertion sort)
      for i in [1:prof.size] do
        let key := prof[i]!
        let mut j := i
        while j > 0 && prof[j - 1]! < key do
          prof := prof.set! j prof[j - 1]!
          j := j - 1
        prof := prof.set! j key
      return prof
    arr

/-- Fast `Float` `cn11BlockOffsets` table (`0 .. beta`) using exact `logGHExactFloat` for `d' ≥ 45`
and `(d' - 1) * logDeltaFloat d'` for `2 ≤ d' < 45` (matching `Simulator.cn11BlockOffset`). -/
def cn11BlockOffsetsFloat (beta : Nat) : Array Float :=
  Array.ofFn (n := beta + 1) fun i =>
    let d' := i.val
    if d' < 2 then 0.0
    else if d' < 45 then Float.ofNat (d' - 1) * logDeltaFloat d'
    else logGHExactFloat d' 0.0

/-- Fast `Float` zero-mean HKZ tail offsets of length `tailLen`. -/
def cn11TailOffsetsFloat (tailLen : Nat) : Array Float :=
  if tailLen == 0 then #[]
  else
    let raw := Array.ofFn (n := tailLen) fun j =>
      let dim := tailLen - j.val
      if dim < 2 then 0.0
      else if dim < 45 then Float.ofNat (dim - 1) * logDeltaFloat dim
      else logGHExactFloat dim 0.0
    let sumRaw := raw.foldl (· + ·) 0.0
    let meanRaw := sumRaw / Float.ofNat tailLen
    raw.map (· - meanRaw)

/-- Fast `Float` homogeneous `CN11` / `PnJBKZ` natural-log basis profile `log ‖b_i*‖`,
with optional `dual` reflection (`r_i ↦ 1 / r_{d-1-i}`). -/
def pnjBkzProfileHomogFloat (d n q beta jump : Nat) (logXi : Float)
    (tours : Nat := 8) (dual : Bool := false) : Array Float :=
  if d == 0 then #[]
  else
    let logQ := natLogFloat q
    let numQ := d - n
    let init0 := Array.ofFn (n := d) fun i => if i.val < numQ then logQ else logXi
    let init := if dual then Array.ofFn (n := d) fun i => -(init0[d - 1 - i.val]!) else init0
    let tailLen := min (min 45 beta) d
    let blockOffsets := cn11BlockOffsetsFloat beta
    let tailOffsets := cn11TailOffsetsFloat tailLen
    let finalProf := Id.run do
      let mut cur := init
      for _ in [0:tours] do
        cur := Simulator.pnjBkzTourFloat cur beta jump blockOffsets tailOffsets
      return cur
    if dual then Array.ofFn (n := d) fun i => -(finalProf[d - 1 - i.val]!) else finalProf

/-- Unified fast `Float` homogeneous basis-profile simulator (`log ‖b_i*‖`, `tau = none`). -/
def simulateHomogProfileFloat (sim : SimulatorKind) (d n q beta : Nat)
    (xi : Interval) (dual : Bool := false) (prec : Nat := 16) : Array Float :=
  let logXi := Float.log (max 1e-12 (ratToFloat xi.mid))
  match sim with
  | .gsa => gsaProfileFloat d n q beta logXi
  | .zgsa => zgsaProfileFloat d n q beta logXi
  | .cn11 => pnjBkzProfileHomogFloat d n q beta 1 logXi 8 dual
  | .pnjBkz j => pnjBkzProfileHomogFloat d n q beta (if j == 0 then 4 else j) logXi 8 dual
  | _ =>
    let profI := Simulator.simulateProfile sim d n q beta xi none (min prec 16)
    profI.map fun x => ratToFloat x.mid

/-! ### 4. Concrete Homogeneous NTRU Primal uSVP Estimator (`estimateUSVP`) -/

/-- Output of the homogeneous NTRU primal uSVP estimator (`NTRU.primal_usvp`). -/
structure NTRUUSVPResult where
  found : Bool
  ropLog2 : Interval
  delta : Interval
  beta : Nat
  d : Nat
  simName : String
  witnessStrict : Bool
  lowerBoundLog2 : Rat
  deriving Repr

/-- Homogeneous NTRU Primal uSVP estimator (`Vol = q^{d-n} ξ^n`, `d ∈ [n, 2n]`, `tau = none`),
supporting `GSA`, `ZGSA`, `CN11`, `PnJBKZ` (and all other `SimulatorKind`s).
Matches `lattice-estimator/estimator/ntru_primal.py: NTRUPrimalUSVP`. -/
def estimateUSVP (rawParams : NTRUParams) (model : RedCostModel := .MATZOV)
    (sim : SimulatorKind := .gsa) (optimizeD : Bool := true)
    (prec : Nat := defaultPrec) : NTRUUSVPResult :=
  let p := rawParams.normalize prec
  let pre := precompute p prec
  let dMax := 2 * p.n
  let maxBeta := max 40 (min maxBetaGlobal dMax)
  let empty : NTRUUSVPResult :=
    { found := false, ropLog2 := Interval.point 0, delta := Interval.point 1,
      beta := 0, d := 0, simName := sim.name, witnessStrict := false, lowerBoundLog2 := 0 }
  if p.n == 0 || p.q < 2 || pre.sigmaESq.lo ≤ 0 then empty
  else
    -- Step 1: Exhaustive certified GSA solve over `β ∈ [2, maxBeta]`
    let gsaRes : NTRUUSVPResult :=
      let rec sweep (beta : Nat) (bestFound : Bool) (bestBeta bestD : Nat)
          (bestCost bestDelta : Interval) (bestStrict : Bool)
          (globalLo : Option Rat) : NTRUUSVPResult :=
        if beta > maxBeta then
          { found := bestFound
          , ropLog2 := bestCost
          , delta := bestDelta
          , beta := bestBeta
          , d := bestD
          , simName := SimulatorKind.gsa.name
          , witnessStrict := bestStrict
          , lowerBoundLog2 := globalLo.getD bestCost.lo }
        else
          let logD := logDeltaInterval beta prec
          if noDSucceedsWithLogD pre beta beta logD prec then
            sweep (beta + 1) bestFound bestBeta bestD bestCost bestDelta bestStrict globalLo
          else
            let dMin := certifiedDLowerBoundWithLogD pre beta logD prec
            let lbHere := (model.log2Cost beta dMin prec).lo
            let nextLo := some (match globalLo with | none => lbHere | some prev => min prev lbHere)
            match solveForDHomog pre beta prec with
            | none => sweep (beta + 1) bestFound bestBeta bestD bestCost bestDelta bestStrict nextLo
            | some (d, isStrict) =>
              let cI := model.log2Cost beta d prec
              let dI := deltaInterval beta prec
              if !bestFound || cI.mid < bestCost.mid then
                sweep (beta + 1) true beta d cI dI isStrict nextLo
              else if lbHere > bestCost.hi && beta > bestBeta + 16 then
                { found := bestFound, ropLog2 := bestCost, delta := bestDelta,
                  beta := bestBeta, d := bestD, simName := SimulatorKind.gsa.name,
                  witnessStrict := bestStrict, lowerBoundLog2 := nextLo.getD bestCost.lo }
              else
                sweep (beta + 1) bestFound bestBeta bestD bestCost bestDelta bestStrict nextLo
      termination_by maxBeta + 1 - beta
      sweep 2 false 0 0 (Interval.point 0) (Interval.point 1) false none
    match sim with
    | .gsa => gsaRes
    | _ =>
      -- Step 2: Simulator-based NTRU uSVP (ZGSA / CN11 / PnJBKZ / ...), matching
      -- `PrimalUSVP.cost_simulator` with homogeneous `tau = False`!
      let xiI := p.xiInterval prec
      let sigESqF := ratToFloat pre.sigmaESq.mid
      let logQF := natLogFloat p.q
      let simSucceeds (beta d : Nat) : Bool :=
        if beta < 2 || d < max p.n beta || d > dMax then false
        else
          let prof := simulateHomogProfileFloat sim d p.n p.q beta xiI false prec
          if prof.size < beta then false
          else
            -- Matches `lwe_primal.py: cost_simulator` (`r[d - beta] > sigma_e^2 * (beta - 1)`)
            let lhsLog := 0.5 * Float.log (sigESqF * Float.ofNat (max 1 (beta - 1)))
            lhsLog < prof[d - beta]!
      let initDForBeta (beta : Nat) : Nat :=
        let logD := max 1e-9 (logDeltaFloat beta)
        let dEst := (Float.sqrt (Float.ofNat p.n * logQF / logD)).ceil.toUInt64.toNat
        max (max p.n beta) (min dEst dMax)
      let baseBeta := if gsaRes.found then gsaRes.beta else min maxBeta (max 40 (p.n / 2))
      let bLo := max 2 (baseBeta - max 16 (baseBeta * 15 / 100))
      let bHi := min maxBeta (baseBeta + max 20 (baseBeta * 25 / 100))
      let bestBetaOpt : Option (Nat × Nat × Interval) := Id.run do
        let mut best : Option (Nat × Nat × Interval) := none
        for beta in [bLo:bHi + 1] do
          let d0 := initDForBeta beta
          -- Also check `dMax` if `d0` didn't succeed
          let dOk? : Option Nat :=
            if simSucceeds beta d0 then some d0
            else if d0 < dMax && simSucceeds beta dMax then some dMax
            else none
          match dOk? with
          | none => pure ()
          | some d =>
            let cI := model.log2Cost beta d prec
            match best with
            | none => best := some (beta, d, cI)
            | some (_, _, bc) => if cI.mid < bc.mid then best := some (beta, d, cI)
        return best
      match bestBetaOpt with
      | none => empty
      | some (optBeta, optD0, optCost0) =>
        let (finalD, finalCost) :=
          if !optimizeD then (optD0, optCost0)
          else
            -- Optimize `d ∈ [max p.n optBeta, optD0]` for minimal cost (ties broken by smallest `d`,
            -- matching `NTRUHPS2048509Enc` rough `ADPS16`/`ZGSA`: `β = 374, d = 643`!).
            let dMin := max p.n optBeta
            let loD := Id.run do
              -- Binary search for smallest succeeding `d` in `[dMin, optD0]`
              let mut lo := dMin
              let mut hi := optD0
              while lo < hi do
                let mid := (lo + hi) / 2
                if simSucceeds optBeta mid then hi := mid
                else lo := mid + 1
              return lo
            -- Scan small neighborhood `[loD, optD0]` (step 1 if small, else sample + refine)
            let span := optD0 - loD
            let step := max 1 (span / 32)
            Id.run do
              let mut bd := loD
              let mut bc := model.log2Cost optBeta loD prec
              let mut d := loD
              while d ≤ optD0 do
                if simSucceeds optBeta d then
                  let cI := model.log2Cost optBeta d prec
                  if cI.mid < bc.mid then
                    bd := d; bc := cI
                d := d + step
              return (bd, bc)
        { found := true
        , ropLog2 := finalCost
        , delta := deltaInterval optBeta prec
        , beta := optBeta
        , d := finalD
        , simName := sim.name
        , witnessStrict := true
        , lowerBoundLog2 := finalCost.lo }

/-! ### 5. Dense Sublattice Discovery Estimator (`PrimalDSD`, `estimateDSD`) -/

/-- Exact `PrimalDSD.DSL_logvol_matrix(n, sigmasq)`. -/
def dslLogVolMatrix (n : Nat) (sigmasq : Float) : Float :=
  if n == 0 || sigmasq ≤ 0.0 then 0.0
  else
    let nf := Float.ofNat n
    let dgN := digammaFloat nf
    let total := nf * (Float.log sigmasq + flLn2 + dgN) / 2.0
    let projLoss := Id.run do
      let mut s := 0.0
      for i in [0:n] do
        s := s + (digammaFloat (Float.ofNat (2 * n - i) / 2.0) - dgN)
      return s / 2.0
    total + projLoss

/-- Exact `PrimalDSD.DSL_logvol_circulant(n, sigmasq)`. -/
def dslLogVolCirculant (n : Nat) (sigmasq : Float) : Float :=
  if n == 0 || sigmasq ≤ 0.0 then 0.0
  else
    let nf := Float.ofNat n
    let lnN := Float.log nf
    let lnS := Float.log sigmasq
    let lambda0 := (flLn2 - eulerGammaFloat + lnN + lnS) / 2.0
    let lambdai := Float.ofNat (n - 1) * (1.0 - eulerGammaFloat + lnN + lnS) / 2.0
    lambda0 + lambdai

/-- Exact `PrimalDSD.DSL_logvol_circulant_fixed(n, R)`. -/
def dslLogVolCirculantFixed (n : Nat) (R : Float) : Float :=
  if n == 0 || R ≤ 0.0 then 0.0
  else
    let lnR := Float.log R
    let lambda0 := (-eulerGammaFloat + lnR) / 2.0
    let lambdai := Float.ofNat (n - 1) * (1.0 - eulerGammaFloat + lnR - flLn2) / 2.0
    lambda0 + lambdai

/-- Dispatch `PrimalDSD.DSL_logvol(n, sigmasq, ntru_type)`.
For `.fixed` NTRU (`‖(f, g)‖² = R = 2 n σ²`), passes `R = 2 n σ²` so estimator and certifier agree. -/
def dslLogVol (n : Nat) (sigmasq : Float) (t : NTRUType := .circulant) : Float :=
  match t with
  | .matrix => dslLogVolMatrix n sigmasq
  | .circulant => dslLogVolCirculant n sigmasq
  | .fixed => dslLogVolCirculantFixed n (2.0 * Float.ofNat n * sigmasq)

/-- Exact `PrimalDSD.proj_logloss(d, k)`: `(ψ((d - k)/2) - ψ(d/2)) / 2`. -/
def projLoglossFloat (d k : Nat) : Float :=
  if d ≤ k then 0.0
  else (digammaFloat (Float.ofNat (d - k) / 2.0) - digammaFloat (Float.ofNat d / 2.0)) / 2.0

/-- Exact `PrimalDSD.DSLI_vols(dsl_logvol, FL_shape)`: returns array of size `2n + 1` where
entry `s` (`n + 1 ≤ s ≤ 2n`) holds the expected log-volume of the `(s - n)`-dim intersection. -/
def dsliVolsFloat (dslLogVolInit : Float) (bShape : Array Float) : Array Float :=
  let n := bShape.size / 2
  if n == 0 then #[]
  else
    Id.run do
      let mut vols := Array.replicate (2 * n + 1) 0.0
      vols := vols.set! (2 * n) dslLogVolInit
      let mut curLv := dslLogVolInit
      let mut dslDim := n
      for idx in [0:n - 1] do
        let s := 2 * n - 1 - idx
        let x := -bShape[s]! + projLoglossFloat (s + 1) n + zetaLogDerivFloat dslDim
        curLv := curLv + x
        vols := vols.set! s curLv
        dslDim := dslDim - 1
      return vols

/-- Exact `PrimalDSD.prob_dsd(beta, params, ...)`: returns `(probTotal, probPosArray)` of size `2n`. -/
def probDsdFloat (beta : Nat) (p : NTRUParams) (dslLv : Float)
    (sim : SimulatorKind := .gsa) (prec : Nat := 16) : (Float × Array Float) :=
  let n := p.n
  let d := 2 * n
  if n == 0 || beta < 2 || beta ≥ d then (0.0, Array.replicate d 0.0)
  else
    let xi := p.xiInterval prec
    let bShape := simulateHomogProfileFloat sim d n p.q beta xi false prec
    let dsliVols := dsliVolsFloat dslLv bShape
    let tenLn10 : Float := 23.025850929940457
    Id.run do
      let mut probAllNot := 1.0
      let mut probPos := Array.replicate d 0.0
      for i in [1:n + 1] do
        let s := n + i
        if s ≥ beta then
          let dslvLen := logGHExactFloat i dsliVols[s]!
          let logSigmaSq := 2.0 * dslvLen - Float.log (Float.ofNat s)
          if logSigmaSq ≤ tenLn10 then
            let logNt := 2.0 * bShape[s - beta]! - logSigmaSq
            let nt := if logNt > 500.0 then Float.exp 500.0
                      else if logNt < -500.0 then 0.0
                      else Float.exp logNt
            let mut probaOne := chiSquaredCdfFloat beta nt
            if probaOne > 10e-8 then
              if beta ≤ 20 then
                let jMax := s / beta
                for j in [2:jMax + 1] do
                  if probaOne < 1e-6 then
                    probaOne := 0.0
                    break
                  let subAmt := j * (beta - 1) + 1
                  if subAmt > s then break
                  let ind := s - subAmt
                  let d2 := s - ind - (beta - 1)
                  let logBt := 2.0 * bShape[ind]! - logSigmaSq
                  let logB2 := 2.0 * bShape[ind + beta - 1]! - logSigmaSq
                  let normBt := if logBt > 500.0 then Float.exp 500.0
                                else if logBt < -500.0 then 0.0
                                else Float.exp logBt
                  let normB2 := if logB2 > 500.0 then Float.exp 500.0
                                else if logB2 < -500.0 then 0.0
                                else Float.exp logB2
                  probaOne := probaOne * conditionalChiSquaredFloat (beta - 1) d2 normBt normB2
              probPos := probPos.set! (s - beta) probaOne
              let oneMinus := 1.0 - probaOne
              probAllNot := probAllNot * (if oneMinus > 0.0 then oneMinus else 0.0)
      return (1.0 - probAllNot, probPos)

/-- Output of the Dense Sublattice Discovery estimator (`NTRU.primal_dsd`). -/
structure DSDResult where
  found : Bool
  predicate : Bool
  ropLog2 : Interval
  delta : Interval
  avgBeta : Float
  beta : Nat
  d : Nat
  remainingProb : Float
  simName : String
  deriving Repr

/-- Exact port of `lattice-estimator/estimator/ntru_primal.py: PrimalDSD.__call__`.
Returns `found := false` when `xs.stddev ≠ xe.stddev` (unsupported in `PrimalDSD`) or when
DSD probability remains zero across all `β ∈ [2, n - 1]`. -/
def estimateDSD (rawParams : NTRUParams) (model : RedCostModel := .MATZOV)
    (sim : SimulatorKind := .gsa) (prec : Nat := defaultPrec) : DSDResult :=
  let p := rawParams.normalize prec
  let m := 2 * p.n
  let empty : DSDResult :=
    { found := false, predicate := false, ropLog2 := Interval.point 0, delta := Interval.point 1,
      avgBeta := Float.ofNat m, beta := m, d := m, remainingProb := 1.0, simName := sim.name }
  if p.n < 2 || p.q < 2 || !(p.sameStddev prec) then empty
  else
    let sigSq := ratToFloat (p.xs.varianceInterval p.n prec).mid
    if sigSq ≤ 0.0 then empty
    else
      let dslLv := dslLogVol p.n sigSq p.ntruType
      let (avgBetaF, remProbF) := Id.run do
        let mut remainingProba := 1.0
        let mut averageBeta := 0.0
        for beta in [2:p.n] do
          let tours := (p.n * p.n) / (beta * beta) + 3
          let (dsdProb, dsdProbPos) := probDsdFloat beta p dslLv sim (min prec 16)
          if dsdProb > 10e-8 then
            let bf := Float.ofNat beta
            for _ in [0:tours] do
              for idx in [0:m] do
                let pp := dsdProbPos[idx]!
                if pp > 0.0 then
                  averageBeta := averageBeta + bf * remainingProba * pp
                  remainingProba := remainingProba * (1.0 - pp)
          if remainingProba < 0.001 then
            averageBeta := averageBeta + Float.ofNat beta * remainingProba
            break
        return (averageBeta, remainingProba)
      if avgBetaF ≤ 0.0 then empty
      else
        -- Match `lattice-estimator`: `beta = round(average_beta)` for `delta` and `costf`
        let betaNat := max 2 (min m ((avgBetaF + 0.5).floor.toUInt64.toNat))
        let costI := model.log2Cost betaNat m prec
        let deltaI := deltaInterval betaNat prec
        { found := true
        , predicate := true
        , ropLog2 := costI
        , delta := deltaI
        , avgBeta := avgBetaF
        , beta := betaNat
        , d := m
        , remainingProb := remProbF
        , simName := sim.name }

/-! ### 6. Homogeneous NTRU Primal BDD & Primal Hybrid (`estimateBDD`, `estimateHybrid`) -/

/-- Fast `O(log d)` homogeneous NTRU SVP dimension finder under GSA (NO Kannan `tau`, `svp_dim = eta`):
`log_proj_vol(η) = η · (log V / d) - η (d - η) log δ(β)`, condition
`log σ_e + (1/2) log η ≤ log_gh(η, log_proj_vol(η))`. -/
def svpDimensionHomogGSA (d nRem q beta : Nat) (xi sigmaE : Interval)
    (prec : Nat := defaultPrec) : Nat :=
  let logD := logDeltaInterval beta prec
  let logV := gsaLogVol d nRem q xi none prec
  let baseTerm := Interval.divPos logV (Interval.ofNat d) prec
  let logSigmaE := Interval.log sigmaE prec
  let logPi := Interval.log Interval.pi prec
  let logTwoPi := Interval.scaleNonneg 2 (Interval.log Interval.sqrtTwoPi prec)
  let projVol (eta : Nat) : Interval :=
    let posTerm := Interval.scaleNonneg (eta : Rat) baseTerm
    let negTerm := Interval.scaleNonneg ((eta * (d - eta) : Nat) : Rat) logD
    (Interval.sub posTerm negTerm).roundOut prec
  let succeeds (eta : Nat) : Bool :=
    let lpv := projVol eta
    let lhs := Interval.add logSigmaE
      (Interval.scaleNonneg (1 / 2) (Interval.logRat (eta : Rat) prec))
    let rhs := PrimalHybrid.logGHFastWith eta lpv logPi logTwoPi prec
    lhs.mid ≤ rhs.mid
  let hiLim := min d maxBetaGlobal
  if hiLim < 2 then d + 1
  else if !succeeds hiLim then d + 1
  else
    let rec bsearch (lo hi : Nat) : Nat :=
      if lo ≥ hi then lo
      else
        let mid := (lo + hi) / 2
        if succeeds mid then bsearch lo mid
        else bsearch (mid + 1) hi
    termination_by hi - lo
    bsearch 2 hiLim

/-- Homogeneous SVP dimension finder on an arbitrary `Float` simulated profile `logNorms`
(matching `PrimalHybrid.svp_dimension(r, beta, Xe, is_homogeneous=True)`). -/
def svpDimensionHomogProfileFloat (logNorms : Array Float) (beta : Nat) (sigmaEF : Float) : Nat :=
  let d := logNorms.size
  if d < 2 || sigmaEF ≤ 0.0 then d + 1
  else
    let logSig := Float.log sigmaEF
    let initEta := max 2 (min beta d)
    -- Suffix sum `∑_{j = d - eta}^{d - 1} logNorms[j]`
    let initVol := Id.run do
      let mut s := 0.0
      for j in [d - initEta:d] do s := s + logNorms[j]!
      return s
    let succeeds (eta : Nat) (vol : Float) : Bool :=
      eta ≥ 2 && logSig + 0.5 * Float.log (Float.ofNat eta) ≤ logGHExactFloat eta vol
    if succeeds initEta initVol then
      Id.run do
        let mut eta := initEta
        let mut vol := initVol
        while eta ≥ 2 && succeeds eta vol do
          vol := vol - logNorms[d - eta]!
          eta := eta - 1
        return eta + 1
    else
      Id.run do
        let mut eta := initEta
        let mut vol := initVol
        while eta < d && eta < maxBetaGlobal && !(succeeds eta vol) do
          eta := eta + 1
          vol := vol + logNorms[d - eta]!
        return if succeeds eta vol then eta else d + 1

/-- Homogeneous NTRU `betaParams` matching `PrimalHybrid.beta_params` with `_homogeneous = True`
(NO Kannan `tau`, `eta = svp_dim`, `d_max = 2n - zeta`). -/
def ntruBetaParams (beta : Nat) (p : NTRUParams) (zeta : Nat := 0)
    (babai : Bool := false) (mitm : Bool := false)
    (dOpt : Option Nat := none) (model : RedCostModel := .MATZOV)
    (sim : SimulatorKind := .gsa) (prec : Nat := defaultPrec) : Option PrimalHybrid.BetaParams :=
  let nRem := p.n - zeta
  let dMin := nRem + 1
  let dMax := 2 * p.n - zeta
  if dMax < beta || dMax < dMin then none
  else
    let xi := p.xiInterval prec
    let d : Nat :=
      match dOpt with
      | some dGiven => dGiven
      | none =>
        let logD := logDeltaInterval beta prec
        let logQOverXi := Interval.sub (Interval.logRat (p.q : Rat) prec) (Interval.log xi prec)
        let num := Interval.scaleNonneg (nRem : Rat) logQOverXi
        let dGsa := Interval.sqrt (Interval.divPos num logD prec) prec
        let dEst := (Interval.ratCeil dGsa.mid).toNat
        max dMin (max beta (min dEst dMax))
    if d < beta || d < dMin || d > dMax then none
    else
      let bkzLog2 := model.log2Cost beta d prec
      let sigmaE := p.xe.stddevInterval p.effectiveM prec
      let (eta, svpLog2, okSvp) :=
        if babai then (2, PrimalHybrid.babaiLog2Cost d prec, true)
        else
          let svpDim :=
            match sim with
            | .gsa => svpDimensionHomogGSA d nRem p.q beta xi sigmaE prec
            | _ =>
              let prof := simulateHomogProfileFloat sim d nRem p.q beta xi true prec
              svpDimensionHomogProfileFloat prof beta (ratToFloat sigmaE.mid)
          -- Homogeneous: `eta = svpDim` (no `- 1`!)
          if svpDim > d || svpDim > maxBetaGlobal then (svpDim, Interval.point 0, false)
          else
            let cSvp := model.log2Cost svpDim svpDim prec
            let cLift := PrimalHybrid.babaiLog2Cost (d - svpDim) prec
            (svpDim, RedCostModel.log2Add cSvp cLift prec, true)
      if !okSvp then none
      else if !babai && eta > 20 then
        some { bkzLog2, d, svpLog2, eta,
               babaiProbLog2 := Interval.point 0,
               mitmProbLog2 := Interval.point 0 }
      else
        let logNorms := PrimalHybrid.gsaLogNorms d nRem p.q beta xi prec
        let liftSlice := if babai then logNorms else logNorms.take (d - eta)
        let liftDim := if babai then d else d - eta
        let targetNorm := Interval.mulRound (Interval.sqrtRat (liftDim : Rat) prec) sigmaE prec
        match babaiProbLog2 liftSlice targetNorm prec with
        | none => none
        | some bProb =>
          let mProbOpt :=
            if mitm && zeta > 0 && babai then mitmBabaiLog2 logNorms sigmaE prec
            else some (Interval.point 0)
          match mProbOpt with
          | none => none
          | some mProb =>
            some { bkzLog2, d, svpLog2, eta, babaiProbLog2 := bProb, mitmProbLog2 := mProb }

/-- Optimize `(beta, hw, d)` for a fixed guessing dimension `zeta` in homogeneous NTRU BDD/Hybrid.
When `grover = true`, applies Grover square-root speedup `√|S|` on the guessing search space. -/
def optimizeForZeta (p : NTRUParams) (zeta : Nat) (babai mitm : Bool)
    (maxBeta : Nat) (model : RedCostModel) (sim : SimulatorKind) (tag : String)
    (prec : Nat := defaultPrec) (grover : Bool := false) : PrimalHybrid.HybridResult :=
  let h := p.xs.hammingWeight p.n
  let base := match p.xs.bounds with
    | some (a, b) => (b - a).toNat
    | none => 0
  let minHw := if zeta + h > p.n then zeta + h - p.n else 0
  let maxHw := min zeta h
  -- Precompute `(ss, hp)` once per `hw` and hoist `ntruBetaParams` outside `hw`!
  -- `ntruBetaParams` is independent of `hw`, so evaluating it once per `beta` avoids
  -- up to `h ≈ 255×` redundant `babaiProbLog2` / simulator calls.
  let hwPairs : Array (Nat × Rat) :=
    if zeta == 0 then #[(1, 1)]
    else Id.run do
      let mut arr : Array (Nat × Rat) := Array.mkEmpty (maxHw - minHw + 1)
      for hw in [minHw : maxHw + 1] do
        arr := arr.push (guessingSetAndHitProb zeta p.n h base hw)
      return arr
  let evalBeta (beta : Nat) (dOpt : Option Nat) : Option PrimalHybrid.HybridResult :=
    match ntruBetaParams beta p zeta babai mitm dOpt model sim prec with
    | none => none
    | some bp =>
      let rec hwLoop (idx : Nat) (best : Option PrimalHybrid.HybridResult) : Option PrimalHybrid.HybridResult :=
        if hIdx : idx < hwPairs.size then
          let (ss, hp) := hwPairs[idx]
          match PrimalHybrid.evalWithSearch bp beta zeta mitm ss hp tag prec 1 grover with
          | none => hwLoop (idx + 1) best
          | some cur =>
            match best with
            | none => hwLoop (idx + 1) (some cur)
            | some b =>
              if cur.ropLog2.mid < b.ropLog2.mid then hwLoop (idx + 1) (some cur)
              else best
        else best
      termination_by hwPairs.size - idx
      hwLoop 0 none
  let bestOverHw : PrimalHybrid.HybridResult :=
    let score (b : Nat) : Option Rat := (evalBeta b none).map (·.ropLog2.mid)
    let bMin := min 40 maxBeta
    let rec tsearch (lo hi : Nat) : (Nat × Nat) :=
      if hi ≤ lo + 8 then (lo, hi)
      else
        let m1 := lo + (hi - lo) / 3
        let m2 := hi - (hi - lo) / 3
        match score m1, score m2 with
        | none, none => tsearch m1 hi
        | none, some _ => tsearch m1 hi
        | some _, none => tsearch lo m2
        | some s1, some s2 =>
          if s1 ≤ s2 then tsearch lo m2 else tsearch m1 hi
    termination_by hi - lo
    let (loB, hiB) := tsearch bMin maxBeta
    let rec fine (b : Nat) (best : PrimalHybrid.HybridResult) : PrimalHybrid.HybridResult :=
      if b > hiB then best
      else
        let nextBest :=
          match evalBeta b none with
          | some r => if !best.found || r.ropLog2.mid < best.ropLog2.mid then r else best
          | none => best
        fine (b + 1) nextBest
    termination_by hiB + 1 - b
    fine loB (PrimalHybrid.emptyResult tag)
  if !bestOverHw.found then bestOverHw
  else if zeta != 0 then bestOverHw
  else
    let dMin := p.n + 1
    let dStart := max dMin (bestOverHw.d - 24)
    let dEnd := min (2 * p.n) (bestOverHw.d + 8)
    let rec dLoop (d : Nat) (best : PrimalHybrid.HybridResult) : PrimalHybrid.HybridResult :=
      if d > dEnd then best
      else
        let nextBest :=
          match evalBeta best.beta (some d) with
          | some r => if r.ropLog2.mid < best.ropLog2.mid then r else best
          | none => best
        dLoop (d + 1) nextBest
    termination_by dEnd + 1 - d
    dLoop dStart bestOverHw

/-- Estimate homogeneous NTRU Primal BDD (`zeta = 0, babai = false, mitm = false`),
matching `NTRU.primal_bdd`. -/
def estimateBDD (rawParams : NTRUParams) (model : RedCostModel := .MATZOV)
    (sim : SimulatorKind := .gsa) (prec : Nat := defaultPrec) : PrimalHybrid.HybridResult :=
  let p := rawParams.normalize prec
  let usvp := estimateUSVP p model sim false prec
  let maxBeta := if usvp.found then max 40 usvp.beta else min (2 * p.n) maxBetaGlobal
  optimizeForZeta p 0 false false maxBeta model sim "bdd" prec

/-- Estimate homogeneous NTRU Primal Hybrid (`bdd_hybrid` or `bdd_mitm_hybrid`, or Grover
`qbdd_hybrid` when `grover = true`), matching `NTRU.primal_hybrid`. -/
def estimateHybrid (rawParams : NTRUParams) (babai : Bool := false) (mitm : Bool := false)
    (model : RedCostModel := .MATZOV) (sim : SimulatorKind := .gsa)
    (prec : Nat := defaultPrec) (grover : Bool := false) : PrimalHybrid.HybridResult :=
  let p := rawParams.normalize prec
  let tag :=
    if grover then (if mitm then "qbdd_mitm_hybrid" else "qbdd_hybrid")
    else (if mitm then "bdd_mitm_hybrid" else "bdd_hybrid")
  let usvp := estimateUSVP p model sim false prec
  let maxBeta := if usvp.found then max 40 usvp.beta else min (2 * p.n) maxBetaGlobal
  let maxZeta := min (p.n - 1) (p.n * 3 / 4)
  if !p.xs.isBounded || p.n < 4 then
    optimizeForZeta p 0 babai mitm maxBeta model sim tag prec grover
  else
    let step := max 1 (maxZeta / 16)
    let rec coarseZ (z : Nat) (best : PrimalHybrid.HybridResult) : PrimalHybrid.HybridResult :=
      if z > maxZeta then best
      else
        let cur := optimizeForZeta p z babai mitm maxBeta model sim tag prec grover
        let nextBest := if cur.found && (!best.found || cur.ropLog2.mid < best.ropLog2.mid)
          then cur else best
        coarseZ (z + max 1 step) nextBest
    termination_by maxZeta + 1 - z
    let cBest := coarseZ 0 (PrimalHybrid.emptyResult tag)
    if !cBest.found then cBest
    else
      let loZ := if cBest.zeta > step then cBest.zeta - step else 0
      let hiZ := min maxZeta (cBest.zeta + step)
      let fineStep := max 1 (step / 4)
      let rec fineZ (z : Nat) (best : PrimalHybrid.HybridResult) : PrimalHybrid.HybridResult :=
        if z > hiZ then best
        else
          let cur := optimizeForZeta p z babai mitm maxBeta model sim tag prec grover
          let nextBest := if cur.found && (!best.found || cur.ropLog2.mid < best.ropLog2.mid)
            then cur else best
          fineZ (z + max 1 fineStep) nextBest
      termination_by hiZ + 1 - z
      fineZ loZ cBest

/-! ### 6b. Homogeneous NTRU Two-Step BDD & Probabilistic uSVP (`estimateTwoStepBDD`, `estimateProbUSVP`) -/

/-- Homogeneous NTRU Two-Step BDD estimator (`d ∈ [n, 2n]`, `tau = none`, `Vol = q^{d-n} ξ^n`),
supporting `GSA`, `ZGSA`, `CN11`, `PnJBKZ` (reusing `TwoStep`'s Pareto-pruned DP `PSSearch`
and progressive sieve scanner) and all other `SimulatorKind`s! -/
def estimateTwoStepBDD (rawParams : NTRUParams) (model : RedCostModel := .MATZOV)
    (sim : SimulatorKind := .gsa) (prec : Nat := defaultPrec) : TwoStep.TwoStepResult :=
  let p := rawParams.normalize prec
  let empty : TwoStep.TwoStepResult :=
    { found := false, ropLog2 := Interval.point 0, redLog2 := Interval.point 0,
      sieveLog2 := Interval.point 0, memLog2 := Interval.point 0, betaStop := 0,
      dSvpExp := 0, dOpt := 0, mOpt := 0, successProb := Interval.point 0, jumpOpt := 1 }
  let sigmaE := p.xe.stddevInterval p.effectiveM prec
  let xi := p.xiInterval prec
  if p.n == 0 || p.q < 2 || sigmaE.lo ≤ 0 || xi.lo ≤ 0 then empty
  else
    let usvp := estimateUSVP p model .gsa false prec
    let sigmaEF := ratToFloat sigmaE.mid
    let logSigmaEF := Float.log sigmaEF
    let logQF := natLogFloat p.q
    let logXiF := Float.log (max 1e-12 (ratToFloat xi.mid))
    let dMax := 2 * p.n
    let dBase : Nat :=
      if usvp.found then max (p.n + 1) (min usvp.d dMax)
      else dMax
    let mBase := dBase - p.n
    let simPrec := min prec 16
    match sim with
    | .pnjBkz jumpReq =>
      let mMin := max 1 (min mBase (p.n / 4))
      let rawMCands : List Nat :=
        if jumpReq == 1 then [min p.n mBase]
        else
          let c1 := if mBase > 64 then max mMin (mBase - 64) else mMin
          let c2 := if mBase > 32 then max mMin (mBase - 32) else mMin
          let c3 := min p.n mBase
          let c4 := min p.n (mBase + 32)
          [c1, c2, c3, c4].eraseDups
      let maxD := rawMCands.foldl (fun acc mU => max acc (mU + p.n)) dBase
      let hiBetaMax := min (if usvp.found then usvp.beta + 40 else min maxD maxBetaGlobal) (min (maxD - 1) maxBetaGlobal)
      let loBeta := if usvp.found && usvp.beta > 80 then usvp.beta - 60 else 40
      let blocksF := cn11BlockOffsetsFloat hiBetaMax
      let tailsF := cn11TailOffsetsFloat (min 45 hiBetaMax)
      let preBeta := max 40 (loBeta - 1)
      let bestOpt := rawMCands.foldl (fun accM mU =>
        let d := mU + p.n
        let hiBeta := min hiBetaMax (d - 1)
        if loBeta ≥ hiBeta then accM
        else
          let initProfF := Array.ofFn (n := d) fun i => if i.val < mU then logQF else logXiF
          let rec preReduce (cur : Array Float) : Nat → Array Float
            | 0 => cur
            | rem + 1 => preReduce (Simulator.pnjBkzTourFloat cur preBeta 1 blocksF tailsF) rem
          let preProf := preReduce initProfF 8
          let dpRes := TwoStep.runPnjPSSearchDP model preProf blocksF tailsF d loBeta hiBeta jumpReq logSigmaEF
          let candJumps : List Nat := if jumpReq > 0 then [jumpReq] else [1, 4, 8, 9]
          let candStrides : List Nat := if jumpReq == 1 then [1] else [1, 2, 4, 6]
          let sweepRes := candStrides.foldl (fun acc0 st =>
            candJumps.foldl (fun acc j =>
              match TwoStep.evalPnjBkzJumpSweep model preProf blocksF tailsF d loBeta hiBeta j st logSigmaEF with
              | none => acc
              | some res@(_, _, _, cost, _, _, _) =>
                match acc with
                | none => some res
                | some (_, _, _, bCost, _, _, _) => if cost < bCost then some res else acc
            ) acc0
          ) dpRes
          match sweepRes with
          | none => accM
          | some (wB, wJ, wK, wTot, wGC, wSv, wPr) =>
            match accM with
            | none => some (wB, wJ, wK, wTot, wGC, wSv, wPr, d, mU)
            | some (_, _, _, bTot, _, _, _, _, _) =>
              if wTot < bTot then some (wB, wJ, wK, wTot, wGC, wSv, wPr, d, mU) else accM
      ) none
      match bestOpt with
      | none => empty
      | some (wB, wJ, wK, wTot, _, _, wProb, wD, wM) =>
        let bkzI := model.log2CostWithJump wB wD wJ prec
        let svpI := model.log2SingleProgSieve wK prec
        let memI := Interval.point ((2075 / 10000 : Rat) * ((max wB wK : Nat) : Rat))
        let maxCostI := RedCostModel.log2Add bkzI svpI prec
        let expRat : Rat := (Int.ofNat (max 0 (wTot * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
        let ropLo := min expRat maxCostI.lo
        let ropHi := min maxCostI.hi (expRat + 1 / 128)
        let pRat : Rat := min 1 ((Int.ofNat (max 0 (wProb * 10000.0).floor.toUInt64.toNat) : Rat) / 10000)
        { found := true
        , ropLog2 := ⟨ropLo, max ropLo ropHi⟩
        , redLog2 := bkzI
        , sieveLog2 := svpI
        , memLog2 := memI
        , betaStop := wB
        , dSvpExp := wK
        , dOpt := wD
        , mOpt := wM
        , successProb := Interval.point pRat
        , jumpOpt := wJ }
    | _ =>
      let d := dBase
      let logV := Float.ofNat mBase * logQF + Float.ofNat p.n * logXiF
      let logVolPerD := logV / Float.ofNat d
      let df := Float.ofNat d
      let hiBeta := min (if usvp.found then usvp.beta + 40 else min d maxBetaGlobal) (min (d - 1) maxBetaGlobal)
      let loBeta := if usvp.found && usvp.beta > 80 then usvp.beta - 60 else 40
      let cn11BlocksF := if sim == .cn11 then cn11BlockOffsetsFloat hiBeta else #[]
      let cn11TailsF := if sim == .cn11 then cn11TailOffsetsFloat (min 45 hiBeta) else #[]
      let cn11InitF := if sim == .cn11 then Array.ofFn (n := d) fun i => if i.val < mBase then logQF else logXiF else #[]
      let bkzTourF (b : Nat) : Float := model.log2CostFloat b d
      let rec sweepBeta (b : Nat) (pTot gCum g1Log2 : Float) (hasGCum hasG1 : Bool)
          (best : Option (Nat × Nat × Float × Float × Float × Float)) :
          Option (Nat × Nat × Float × Float × Float × Float) :=
        if b > hiBeta then best
        else if pTot ≥ 0.999 then best
        else
          let tourCost := bkzTourF b
          let nextGCum := if !hasGCum then tourCost else log2AddFloat gCum tourCost
          let prof : Array Float :=
            match sim with
            | .gsa => gsaProfileFloat d p.n p.q b logXiF
            | .cn11 => TwoStep.runCn11ToursFloat cn11BlocksF cn11TailsF b cn11InitF 8
            | _ => simulateHomogProfileFloat sim d p.n p.q b xi false simPrec
          let logBStar :=
            if d - b < prof.size then prof[d - b]!
            else (2.0 * Float.ofNat b - df - 1.0) * logDeltaFloat b + logVolPerD
          let xBkz := Float.exp (2.0 * (logBStar - logSigmaEF))
          let pBkz := TwoStep.chiSqCdfFloat b xBkz
          let w1 := (1.0 - pTot) * pBkz
          let (nextG1, nextHasG1) :=
            if w1 ≤ 1e-30 then (g1Log2, hasG1)
            else
              let term := flLog2 w1 + nextGCum
              if !hasG1 then (term, true) else (log2AddFloat g1Log2 term, true)
          let nextPTot := pTot + w1
          let remProb := 1.0 - nextPTot
          let maxSvp := min d (b + 100)
          let (g2Log2, hasG2, kUsed, pFinal) :=
            TwoStep.scanPnjSvpFloat model prof logSigmaEF nextGCum nextPTot remProb b maxSvp
          let nextBest :=
            if pFinal < 0.90 || (!nextHasG1 && !hasG2) then best
            else
              let totLog2 :=
                if nextHasG1 && hasG2 then log2AddFloat nextG1 g2Log2
                else if nextHasG1 then nextG1 else g2Log2
              let normCost := totLog2 - flLog2 pFinal
              let sievePart := model.log2SingleProgSieveFloat kUsed
              match best with
              | none => some (b, kUsed, normCost, nextGCum, sievePart, pFinal)
              | some (_, _, bc, _, _, _) =>
                if normCost < bc then some (b, kUsed, normCost, nextGCum, sievePart, pFinal) else best
          sweepBeta (b + 1) nextPTot nextGCum nextG1 true nextHasG1 nextBest
      termination_by hiBeta + 1 - b
      match sweepBeta loBeta 0.0 0.0 0.0 false false none with
      | none => empty
      | some (wB, wK, wTot, _, _, wProb) =>
        let bkzI := model.log2Cost wB d prec
        let svpI := model.log2SingleProgSieve wK prec
        let memI := Interval.point ((2075 / 10000 : Rat) * ((max wB wK : Nat) : Rat))
        let maxCostI := RedCostModel.log2Add bkzI svpI prec
        let expRat : Rat := (Int.ofNat (max 0 (wTot * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
        let ropLo := min expRat maxCostI.lo
        let ropHi := min maxCostI.hi (expRat + 1 / 128)
        let pRat : Rat := min 1 ((Int.ofNat (max 0 (wProb * 10000.0).floor.toUInt64.toNat) : Rat) / 10000)
        { found := true
        , ropLog2 := ⟨ropLo, max ropLo ropHi⟩
        , redLog2 := bkzI
        , sieveLog2 := svpI
        , memLog2 := memI
        , betaStop := wB
        , dSvpExp := wK
        , dOpt := d
        , mOpt := mBase
        , successProb := Interval.point pRat
        , jumpOpt := 1 }

/-- Homogeneous NTRU Probabilistic uSVP estimator (`PV21`, `ePrint 2020/1308`):
uses the exact homogeneous projection norm distribution `‖π_{d-β}(e, ξ s)‖² / σ_e² ~ χ²_β`
on `Vol(Λ_d) = q^{d-n} ξ^n` (`d ∈ [n, 2n]`) to minimize expected cost `cost(β, d) / p(β, d)`! -/
def estimateProbUSVP (rawParams : NTRUParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) : PrimalUSVP.ProbUSVPResult :=
  let empty : PrimalUSVP.ProbUSVPResult :=
    { found := false, ropLog2 := Interval.point 0, baseCostLog2 := Interval.point 0,
      successProb := 0, beta := 0, d := 0, betaDet := 0, beta99 := 0, gainBits := 0 }
  let p := rawParams.normalize prec
  let det := estimateUSVP p model .gsa true prec
  if !det.found then empty
  else
    let pre := precompute p prec
    let dMax := 2 * p.n
    let maxBeta := max 40 (min maxBetaGlobal dMax)
    let logQF := ratToFloat pre.logQ.mid
    let logXiF := ratToFloat pre.logXi.mid
    let logSigEF := ratToFloat pre.logSigmaE.mid
    let nF := Float.ofNat pre.n
    let rhsFloat (beta d : Nat) : Float :=
      let logD := logDeltaFloat beta
      let coeff := Float.ofNat (2 * beta) - Float.ofNat d - 1.0
      let mQ := if d > pre.n then Float.ofNat (d - pre.n) else 0.0
      let logVol := mQ * logQF + nF * logXiF
      coeff * logD + logVol / Float.ofNat d
    let probFloat (beta d : Nat) : Float :=
      if beta < 2 then 0.0
      else
        let diff := 2.0 * (rhsFloat beta d - logSigEF)
        if diff ≤ -40.0 then 0.0
        else if diff ≥ 40.0 then 1.0
        else chiSquaredCdfFloat beta (Float.exp diff)
    let optDForBeta (beta : Nat) : Nat :=
      let dMin := max pre.n beta
      let logD := logDeltaFloat beta
      let cVol := nF * (logQF - logXiF)
      let dEst : Nat :=
        if logD ≤ 1e-12 || cVol ≤ 0.0 then dMin
        else max dMin (Float.sqrt (cVol / logD)).round.toUInt64.toNat
      min dMax (max dMin dEst)
    let bStart := max 40 (if det.beta > 50 then det.beta - 50 else 40)
    let bEnd := min maxBeta (det.beta + 40)
    let evalBeta (beta : Nat) : Option (Nat × Float × Float × Float) :=
      let dCenter := optDForBeta beta
      let dMin := max pre.n beta
      let dLo := max dMin (if dCenter > 48 then dCenter - 48 else dMin)
      let dHi := min dMax (dCenter + 48)
      if dLo > dHi then none
      else
        let stepM1 := (dHi - dLo) / 32
        let rec scanD (d : Nat) (best : Option (Nat × Float × Float × Float)) :
            Option (Nat × Float × Float × Float) :=
          if d > dHi then best
          else
            let pr := probFloat beta d
            let nextBest :=
              if pr < 1e-15 then best
              else
                let cBase := model.log2CostFloat beta d
                let cExp := cBase - flLog2 pr
                match best with
                | none => some (d, cExp, cBase, pr)
                | some (_, bExp, _, _) => if cExp < bExp then some (d, cExp, cBase, pr) else best
            scanD (d + stepM1 + 1) nextBest
        termination_by dHi + 1 - d
        scanD dLo none
    let rec sweep (beta : Nat) (best : Option (Nat × Nat × Float × Float × Float))
        (b99Opt : Option Nat) : (Option (Nat × Nat × Float × Float × Float) × Option Nat) :=
      if beta > bEnd then (best, b99Opt)
      else
        let nextB99 := match b99Opt with
          | some _ => b99Opt
          | none =>
            let dC := optDForBeta beta
            if probFloat beta dC ≥ 0.99 then some beta else none
        let nextBest := match evalBeta beta with
          | none => best
          | some (d, cExp, cBase, pr) =>
            match best with
            | none => some (beta, d, cExp, cBase, pr)
            | some (_, _, bExp, _, _) =>
              if cExp < bExp then some (beta, d, cExp, cBase, pr) else best
        sweep (beta + 1) nextBest nextB99
    termination_by bEnd + 1 - beta
    let (bestOpt, b99Opt) := sweep bStart none none
    match bestOpt with
    | none => empty
    | some (wBeta, wD, _, _, wProb) =>
      let baseI := model.log2Cost wBeta wD prec
      let pNum : Nat := max 1 (min 1000000 ((wProb * 1000000.0).floor.toUInt64.toNat))
      let pRat : Rat := (pNum : Rat) / 1000000
      let penaltyI := Interval.neg (Interval.log2 (Interval.point pRat) prec)
      let ropI := Interval.add baseI penaltyI
      let gain := det.ropLog2.mid - ropI.mid
      { found := true
      , ropLog2 := ropI
      , baseCostLog2 := baseI
      , successProb := pRat
      , beta := wBeta
      , d := wD
      , betaDet := det.beta
      , beta99 := b99Opt.getD det.beta
      , gainBits := gain }

/-! ### 7. Top-Level NTRU Estimators (`estimateRough`, `estimateFull`, `estimateTight`) -/

/-- Unified attack summary entry for NTRU estimation reports. -/
structure NTRUAttackSummary where
  name : String
  found : Bool
  ropLog2 : Interval
  details : String
  deriving Repr

/-- Top-level NTRU estimation report. -/
structure NTRUEstimateReport where
  params : NTRUParams
  mode : String
  costModel : RedCostModel
  sim : SimulatorKind
  attacks : List NTRUAttackSummary
  deriving Repr

namespace NTRUEstimateReport

def minRopLog2 (r : NTRUEstimateReport) : Option Interval :=
  (r.attacks.filter (·.found)).foldl (fun acc a =>
    match acc with
    | none => some a.ropLog2
    | some best => if a.ropLog2.mid < best.mid then some a.ropLog2 else some best) none

def formatSummary (a : NTRUAttackSummary) : String :=
  if !a.found then s!"{a.name}: rop: ≈2^inf"
  else s!"{a.name} :: rop: ≈2^{Interval.formatRat a.ropLog2.mid 1}, {a.details}"

def formatReport (r : NTRUEstimateReport) : String :=
  let header := s!"=== NTRU Estimate ({r.mode}, {r.costModel.name}, {r.sim.name}) [{r.params.tag}] ==="
  let lines := r.attacks.map formatSummary
  String.intercalate "\n" (header :: lines)

end NTRUEstimateReport

def summarizeUSVP (r : NTRUUSVPResult) : NTRUAttackSummary :=
  { name := "usvp"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"δ: {Interval.formatRat r.delta.mid 6}, β: {r.beta}, d: {r.d}" }

def summarizeDSD (r : DSDResult) : NTRUAttackSummary :=
  { name := "dsd"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"δ: {Interval.formatRat r.delta.mid 6}, β: {r.beta}, d: {r.d}" }

def summarizeHybrid (r : PrimalHybrid.HybridResult) : NTRUAttackSummary :=
  { name := r.tag
  , found := r.found
  , ropLog2 := r.ropLog2
  , details :=
      if r.tag == "bdd" then
        s!"red: ≈2^{Interval.formatRat r.redLog2.mid 1}, svp: ≈2^{Interval.formatRat r.svpLog2.mid 1}, β: {r.beta}, η: {r.eta}, d: {r.d}"
      else
        s!"red: ≈2^{Interval.formatRat r.redLog2.mid 1}, svp: ≈2^{Interval.formatRat r.svpLog2.mid 1}, β: {r.beta}, η: {r.eta}, ζ: {r.zeta}, |S|: ≈2^{Interval.formatRat r.searchSpaceLog2.mid 1}, d: {r.d}" }

/-- `NTRU.estimate.rough`: `ADPS16` + `ZGSA` (`usvp`, conditional `dsd` when `possiblyOverstretched`,
conditional `bdd_hybrid` when `xs.isSparse`), matching `ntru.py: Estimate.rough`. -/
def estimateRough (rawParams : NTRUParams) (prec : Nat := defaultPrec) : NTRUEstimateReport :=
  let p := rawParams.normalize prec
  let model := RedCostModel.ADPS16 .classical
  let sim := SimulatorKind.zgsa
  let usvp := estimateUSVP p model sim true prec
  let attacks0 := [summarizeUSVP usvp]
  let attacks1 :=
    if p.possiblyOverstretched && p.sameStddev prec then
      attacks0 ++ [summarizeDSD (estimateDSD p model sim prec)]
    else attacks0
  let attacks2 :=
    if p.xs.isSparse p.n then
      attacks1 ++ [summarizeHybrid (estimateHybrid p false false model sim prec)]
    else attacks1
  { params := p, mode := "rough", costModel := model, sim, attacks := attacks2 }

/-- `NTRU.estimate`: full primal NTRU estimation (`usvp`, `dsd`, `bdd`, `bdd_hybrid`,
`bdd_mitm_hybrid`), matching `ntru.py: Estimate.__call__`. -/
def estimateFull (rawParams : NTRUParams) (model : RedCostModel := .MATZOV)
    (sim : SimulatorKind := .gsa) (prec : Nat := defaultPrec) : NTRUEstimateReport :=
  let p := rawParams.normalize prec
  let usvp := estimateUSVP p model sim true prec
  let dsd := estimateDSD p model sim prec
  let bdd := estimateBDD p model sim prec
  let bddHyb := estimateHybrid p false false model sim prec
  let bddMitm := estimateHybrid p true true model sim prec
  let attacks :=
    [summarizeUSVP usvp] ++
    (if dsd.found then [summarizeDSD dsd] else []) ++
    [summarizeHybrid bdd, summarizeHybrid bddHyb, summarizeHybrid bddMitm]
  { params := p, mode := "full", costModel := model, sim, attacks }

def summarizeTwoStep (r : TwoStep.TwoStepResult) (tagName : String := "two_step_bdd") : NTRUAttackSummary :=
  let jStr := if r.jumpOpt > 1 then s!", J: {r.jumpOpt}" else ""
  { name := tagName
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"red: ≈2^{Interval.formatRat r.redLog2.mid 1}, sieve: ≈2^{Interval.formatRat r.sieveLog2.mid 1}, β_stop: {r.betaStop}, d_svp: {r.dSvpExp}, d: {r.dOpt}{jStr}, p: {Interval.formatRat r.successProb.mid 3}" }

def summarizeProbUSVP (r : PrimalUSVP.ProbUSVPResult) : NTRUAttackSummary :=
  { name := "prob_usvp"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"base: ≈2^{Interval.formatRat r.baseCostLog2.mid 1}, p: {Interval.formatRat r.successProb 4}, β: {r.beta} (det: {r.betaDet}, β_99: {r.beta99}), d: {r.d}, gain: {Interval.formatRat r.gainBits 2}b" }

def summarizePrimalMeetLWE (r : PrimalHybrid.PrimalMeetLWEResult)
    (tagName : String := "rot_primal_meet_lwe") : NTRUAttackSummary :=
  let rotStr := if r.rotationsR > 1 then s!", R_rot: {r.rotationsR}" else ""
  { name := tagName
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"red: ≈2^{Interval.formatRat r.redLog2.mid 1}, meet: ≈2^{Interval.formatRat r.meetLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, β: {r.beta}, d_guess: {r.dGuess}, w: ({r.w0},{r.w1},{r.w2}), r1: {r.r1}, d: {r.dLat}{rotStr}" }

def summarizeSlicerHybrid (r : PrimalHybrid.SlicerHybridResult) : NTRUAttackSummary :=
  { name := "slicer_hybrid"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"offline: ≈2^{Interval.formatRat r.bkzLog2.mid 1}, slicer: ≈2^{Interval.formatRat r.slicerLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, β: {r.beta}, κ: {r.sieveDim}, ζ: {r.zeta}, d: {r.d}" }

def summarizeRestrictedSVP (r : PrimalHybrid.RestrictedSVPResult) : NTRUAttackSummary :=
  { name := "restricted_svp"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"bkz: ≈2^{Interval.formatRat r.bkzLog2.mid 1}, sieve+lift: ≈2^{Interval.formatRat r.sieveLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, β: {r.beta}, κ: {r.sieveDim}, d: {r.d}" }

def summarizeMay21Rep0 (r : Guess.GuessResult) : NTRUAttackSummary :=
  { name := "may21_mitm"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, ε: {r.k}" }

def summarizeMay21Rep1 (r : Guess.MayRep1Result) : NTRUAttackSummary :=
  { name := "may21_rep1"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"T_list: ≈2^{Interval.formatRat r.listLog2.mid 1}, T_guess: ≈2^{Interval.formatRat r.guessLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, depth: {r.depth}, r1: {r.r1}, ε: ({r.eps1},{r.eps2},{r.eps3})" }

def summarizeKM21LSH (r : Guess.KM21LSHResult) : NTRUAttackSummary :=
  { name := "km21_lsh_mitm"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"list: ≈2^{Interval.formatRat r.listLog2.mid 1}, lsh_ov: +{Interval.formatRat r.lshOverheadLog2.mid 1}b, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, d: {r.depth}, k: {r.kCoords}, ε₁: {r.eps1}, ε₂: {r.eps2}" }

def summarizeEM23 (r : Guess.EM23Result) : NTRUAttackSummary :=
  { name := "em23_mitm"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, poly: ≈2^{Interval.formatRat r.polyMemRopLog2.mid 1}, c={Interval.formatRat r.exponentC.mid 4}, regime={r.regime}" }

/-- `NTRU.estimateTight`: combines `estimateFull` with homogeneous `two_step_bdd`,
homogeneous `prob_usvp`, rotational/isometric hybrids (`egv`, `ehg_unbal`, `rot_primal_meet_lwe`),
`slicer_hybrid`, `restricted_svp`, sparse/bounded MITM (`may21_mitm`, `may21_rep1`, `km21_lsh_mitm`,
`em23_mitm`), and classical overstretched/algebraic attacks (`ntru_fatigue`, `subfield`,
classical `twisted_phs`). -/
def estimateTight (rawParams : NTRUParams) (model : RedCostModel := .MATZOV)
    (sim : SimulatorKind := .gsa) (prec : Nat := defaultPrec) : NTRUEstimateReport :=
  let base := estimateFull rawParams model sim prec
  let p := base.params
  let lwe := p.toLWEParams
  let twoStep := estimateTwoStepBDD p model sim prec
  let twoStepList := if twoStep.found then [summarizeTwoStep twoStep "two_step_bdd"] else []
  let probUsvp := estimateProbUSVP p model prec
  let probUsvpList := if probUsvp.found && probUsvp.gainBits > 0 then [summarizeProbUSVP probUsvp] else []
  let h := p.xs.hammingWeight p.n
  let rotList :=
    if p.ntruType != .matrix && p.xs.isBounded then
      let egv := PrimalHybrid.estimateEnhancedHybrid lwe false false true false model prec
      let ehgU := PrimalHybrid.estimateEnhancedHybrid lwe true true true false model prec none true
      let rotPmlList :=
        if h ≥ 4 && 2 * h < p.n then
          let rp := PrimalHybrid.estimatePrimalMeetLWE lwe model prec none true false true
          if rp.found then [summarizePrimalMeetLWE rp "rot_primal_meet_lwe"] else []
        else []
      (if egv.found then [summarizeHybrid egv] else []) ++
      (if ehgU.found then [summarizeHybrid ehgU] else []) ++
      rotPmlList
    else []
  let boundedLatList :=
    if p.xs.isBounded then
      let sl := PrimalHybrid.estimateSlicerHybrid lwe model prec
      let rs := PrimalHybrid.estimateRestrictedSVP lwe model prec
      (if sl.found then [summarizeSlicerHybrid sl] else []) ++
      (if rs.found then [summarizeRestrictedSVP rs] else [])
    else []
  let mitmList :=
    if p.xs.isBounded then
      let m0 := Guess.estimateMay21Rep0 lwe prec
      let m1 := Guess.estimateMay21Rep1 lwe prec
      let km := Guess.estimateKM21LSH lwe prec none false
      let em := Guess.estimateEM23 lwe none prec
      (if m0.found then [summarizeMay21Rep0 m0] else []) ++
      (if m1.found then [summarizeMay21Rep1 m1] else []) ++
      (if km.found then [summarizeKM21LSH km] else []) ++
      (if em.found then [summarizeEM23 em] else [])
    else []
  let fat := Simulator.estimateNTRUFatigue lwe model prec
  let sub := Simulator.estimateSubfieldAttack lwe model prec
  let tw := Simulator.estimateTwistedPHS lwe false model prec
  let extra : List NTRUAttackSummary :=
    twoStepList ++ probUsvpList ++ rotList ++ boundedLatList ++ mitmList ++
    [ { name := "ntru_fatigue"
      , found := fat.found
      , ropLog2 := fat.ropLog2
      , details := s!"β_DSD: {fat.betaDSD}, k*: {fat.intersectK}, q_fat: ≈2^{Interval.formatRat fat.log2QFatigue.mid 1}, belowFatigue: {fat.belowFatigue}" }
    , { name := "subfield"
      , found := sub.found
      , ropLog2 := sub.ropLog2
      , details := s!"immune: {sub.immune}, r: {sub.subfieldRelDeg}, subDim: {sub.subfieldDim}, β: {sub.beta}" }
    , { name := "twisted_phs"
      , found := tw.applicable && tw.beatsBKZ
      , ropLog2 := tw.ropLog2
      , details := s!"{tw.status}" } ]
  { base with mode := "tight", attacks := base.attacks ++ extra }

/-- `NTRU.estimateQuantum`: quantum NTRU security estimation mode (`BCSS23_d4f` + `PnJBKZ` by
default), evaluating quantum `usvp`, quantum `dsd` (if applicable), quantum `bdd`, Grover
`qbdd_hybrid` (`√|S|`), and when `tight = true`, also quantum `qtwo_step_bdd`, quantum rotational
hybrids (`qegv`, `qehg`, `qrot_primal_meet_lwe` for circulant/fixed NTRU), quantum `qtwisted_phs`,
`ntru_fatigue`, and `subfield` under `model`. -/
def estimateQuantum (rawParams : NTRUParams) (tight : Bool := true)
    (model : RedCostModel := .BCSS23_d4f) (sim : SimulatorKind := .pnjBkz 0)
    (useQram : Bool := true) (prec : Nat := defaultPrec) : NTRUEstimateReport :=
  let p := rawParams.normalize prec
  let lwe := p.toLWEParams
  let usvp := estimateUSVP p model sim true prec
  let dsd := estimateDSD p model sim prec
  let bdd := estimateBDD p model sim prec
  let qBddHyb := estimateHybrid p false false model sim prec true
  let baseAttacks : List NTRUAttackSummary :=
    [summarizeUSVP usvp] ++
    (if dsd.found then [summarizeDSD dsd] else []) ++
    [summarizeHybrid bdd, summarizeHybrid qBddHyb]
  let tightAttacks : List NTRUAttackSummary :=
    if !tight then []
    else
      let qts := estimateTwoStepBDD p model sim prec
      let qtsList := if qts.found then [summarizeTwoStep qts "qtwo_step_bdd"] else []
      let h := p.xs.hammingWeight p.n
      let qRotList :=
        if p.ntruType != .matrix && p.xs.isBounded then
          let qegv := PrimalHybrid.estimateEnhancedHybrid lwe false false true true model prec
          let qehg := PrimalHybrid.estimateEnhancedHybrid lwe true false true true model prec
          let qRotPmlList :=
            if h ≥ 4 && 2 * h < p.n then
              let qTag := if useQram then "qrot_primal_meet_lwe" else "qrot_primal_meet_lwe_noqram"
              let qp := PrimalHybrid.estimatePrimalMeetLWE lwe model prec none true true useQram
              if qp.found then [summarizePrimalMeetLWE qp qTag] else []
            else []
          (if qegv.found then [summarizeHybrid qegv] else []) ++
          (if qehg.found then [summarizeHybrid qehg] else []) ++
          qRotPmlList
        else []
      let fat := Simulator.estimateNTRUFatigue lwe model prec
      let sub := Simulator.estimateSubfieldAttack lwe model prec
      let qtw := Simulator.estimateTwistedPHS lwe true model prec
      qtsList ++ qRotList ++
      [ { name := "ntru_fatigue"
        , found := fat.found
        , ropLog2 := fat.ropLog2
        , details := s!"β_DSD: {fat.betaDSD}, k*: {fat.intersectK}, q_fat: ≈2^{Interval.formatRat fat.log2QFatigue.mid 1}, belowFatigue: {fat.belowFatigue}" }
      , { name := "subfield"
        , found := sub.found
        , ropLog2 := sub.ropLog2
        , details := s!"immune: {sub.immune}, r: {sub.subfieldRelDeg}, subDim: {sub.subfieldDim}, β: {sub.beta}" }
      , { name := "qtwisted_phs"
        , found := qtw.applicable && qtw.beatsBKZ
        , ropLog2 := qtw.ropLog2
        , details := s!"{qtw.status}" } ]
  let modeStr := if tight then s!"quantum-tight ({sim.name}, qram={useQram})" else "quantum"
  { params := p, mode := modeStr, costModel := model, sim, attacks := baseAttacks ++ tightAttacks }

/-! ### 8. Kernel-Certified Unbounded NTRU Lower-Bound Checkers (Pure `Rat` `Interval`, ALL 31 Models) -/

/-- Small-`β` (`2 ≤ β ≤ 39`) homogeneous NTRU uSVP impossibility check (GSA `logDeltaInterval`). -/
def checkUSVPSmallBeta (pre : NTRUPrecomp) (prec bStart : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if noDSucceedsWithLogD pre bStart bStart (logDeltaInterval bStart prec) prec then
      checkUSVPSmallBeta pre prec (bStart + 1) rem
    else false

/-- Point-by-point homogeneous NTRU uSVP check over `[beta, beta + rem - 1]` across all 31 models. -/
def checkUSVPPt (model : RedCostModel) (targetBits : Rat) (pre : NTRUPrecomp)
    (prec beta : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let dMinBase := max pre.n beta
    if targetBits ≤ model.unboundedCostBlockLower beta beta dMinBase prec then
      checkUSVPPt model targetBits pre prec (beta + 1) rem
    else
      let logD := logDeltaInterval beta prec
      if noDSucceedsWithLogD pre beta beta logD prec then
        checkUSVPPt model targetBits pre prec (beta + 1) rem
      else
        let dMin := certifiedDLowerBoundWithLogD pre beta logD prec
        if targetBits ≤ model.unboundedCostBlockLower beta beta dMin prec then
          checkUSVPPt model targetBits pre prec (beta + 1) rem
        else false

/-- Block sweep over `[bLo, bCut - 1]` for homogeneous NTRU uSVP across all 31 models. -/
def checkUSVPBlocks (model : RedCostModel) (targetBits : Rat) (pre : NTRUPrecomp)
    (bCut step prec bLo : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if bLo ≥ bCut then true
    else
      let bHi := min (bCut - 1) (bLo + step - 1)
      let okBlk : Bool :=
        decide (targetBits ≤ model.unboundedCostBlockLower bLo bHi (max pre.n bLo) prec) ||
        noDSucceedsWithLogD pre bLo bHi (logDeltaBlockInterval bLo bHi prec) prec ||
        checkUSVPPt model targetBits pre prec bLo (bHi + 1 - bLo)
      if okBlk then checkUSVPBlocks model targetBits pre bCut step prec (bHi + 1) rem
      else false

/-- **Kernel-Certified Unbounded Homogeneous NTRU uSVP Checker (`∀ β ≥ 2, ∀ d ∈ [max n β, 2n]`,
ALL 31 `RedCostModel`s, `decide +kernel`-ready)**:
Certifies the homogeneous NTRU lattice (`Vol = q^{d-n} ξ^n`, `lhs(β) = (1/2) ln(β σ_e²)`,
`rhs(β, d) = (2β - d - 1) ln δ(β) + ((d - n) ln q + n ln ξ) / d`). -/
def certifyUSVPUnbounded (rawParams : NTRUParams) (model : RedCostModel)
    (targetBits : Rat) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  if targetBits ≤ 0 then true
  else
    let pre := precompute rawParams prec
    if !checkUSVPSmallBeta pre prec 2 38 then false
    else
      let ok40 : Bool :=
        decide (targetBits ≤ model.unboundedCostBlockLower 40 40 (max pre.n 40) prec) ||
        noDSucceedsWithLogD pre 40 40 (logDeltaInterval 40 prec) prec ||
        decide (targetBits ≤ model.unboundedCostBlockLower 40 40
          (certifiedDLowerBoundWithLogD pre 40 (logDeltaInterval 40 prec) prec) prec)
      if !ok40 then false
      else
        let bCut := model.unboundedBetaCutoff targetBits
        if bCut ≤ 41 then true
        else
          let step := max 1 blockStep
          let numBlocks := (bCut - 41 + step - 1) / step
          checkUSVPBlocks model targetBits pre bCut step prec 41 numBlocks

/-- Small-`β` (`2 ≤ β ≤ 39`) GH-free Blichfeldt–Stirling / Li–Nguyen NTRU uSVP impossibility check. -/
def checkUSVPProvableSmallBeta (pre : NTRUPrecomp) (prec bStart : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if noDSucceedsWithLogD pre bStart bStart (logDeltaLiNguyenInterval bStart prec) prec then
      checkUSVPProvableSmallBeta pre prec (bStart + 1) rem
    else false

/-- Point-by-point GH-free Blichfeldt–Stirling NTRU uSVP check over `[beta, beta + rem - 1]`. -/
def checkUSVPProvablePt (model : RedCostModel) (targetBits : Rat) (pre : NTRUPrecomp)
    (prec beta : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let dMinBase := max pre.n beta
    if targetBits ≤ model.unboundedCostBlockLower beta beta dMinBase prec then
      checkUSVPProvablePt model targetBits pre prec (beta + 1) rem
    else
      let logD := logDeltaLiNguyenInterval beta prec
      if noDSucceedsWithLogD pre beta beta logD prec then
        checkUSVPProvablePt model targetBits pre prec (beta + 1) rem
      else
        let dMin := certifiedDLowerBoundWithLogD pre beta logD prec
        if targetBits ≤ model.unboundedCostBlockLower beta beta dMin prec then
          checkUSVPProvablePt model targetBits pre prec (beta + 1) rem
        else false

/-- Block sweep over `[bLo, bCut - 1]` for GH-free Blichfeldt–Stirling NTRU uSVP across all 31 models. -/
def checkUSVPProvableBlocks (model : RedCostModel) (targetBits : Rat) (pre : NTRUPrecomp)
    (bCut step prec bLo : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if bLo ≥ bCut then true
    else
      let bHi := min (bCut - 1) (bLo + step - 1)
      let okBlk : Bool :=
        decide (targetBits ≤ model.unboundedCostBlockLower bLo bHi (max pre.n bLo) prec) ||
        noDSucceedsWithLogD pre bLo bHi (logDeltaLiNguyenBlockInterval bLo bHi prec) prec ||
        checkUSVPProvablePt model targetBits pre prec bLo (bHi + 1 - bLo)
      if okBlk then checkUSVPProvableBlocks model targetBits pre bCut step prec (bHi + 1) rem
      else false

/-- **Kernel-Certified Unbounded GH-Free & GSA-Free Blichfeldt–Stirling / Li–Nguyen NTRU uSVP Checker
(`∀ β ≥ 2, ∀ d ∈ [max n β, 2n]`, ALL 31 `RedCostModel`s, `decide +kernel`-ready)**:
Uses the provable non-asymptotic Blichfeldt–Stirling `logDeltaLiNguyenBlockInterval` and discharges
BOTH `P.succeedsLiNguyen` AND the genuine GSA-free `PrimalUSVP.IsBKZMordellProfile` condition! -/
def certifyUSVPProvableProfileUnbounded (rawParams : NTRUParams) (model : RedCostModel)
    (targetBits : Rat) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  if targetBits ≤ 0 then true
  else
    let pre := precompute rawParams prec
    if !checkUSVPProvableSmallBeta pre prec 2 38 then false
    else
      let bCut := model.unboundedBetaCutoff targetBits
      if bCut ≤ 40 then true
      else
        let step := max 1 blockStep
        let numBlocks := (bCut - 40 + step - 1) / step
        checkUSVPProvableBlocks model targetBits pre bCut step prec 40 numBlocks

/-! #### Kernel-Certified Homogeneous NTRU BDD Checker (`certifyBDDUnbounded`) -/

/-- Homogeneous NTRU BDD quadratic coefficients `(A, B, C)` on `[bLo, bHi] × [sLo, sHi]`:
since homogeneous NTRU BDD has NO Kannan `tau`, `η` cancels out of `logProjVol / η`, leaving:
- `A = -ln δ(β)`
- `B = η · ln δ(β) + ln q + ghOffset(η) - lhs(η)`
- `C = n · (ln ξ - ln q)`.
Returns `none` if no `d ∈ [max n (max bLo sLo), 2 n]` can satisfy `A d² + B d + C ≥ 0`,
else `some dTight` (`≥ max n (max bLo sLo)`). -/
def ntruBddTightDMinBlock (n : Nat) (logQ quadC : Interval)
    (logD : Interval) (bLo sLo sHi : Nat) (lhsI ghHull : Interval)
    (prec : Nat) (computeRoot : Bool) : Option Nat :=
  let a := Interval.neg logD
  if a.hi ≥ 0 then some (max n (max bLo sLo))
  else
    let etaI : Interval := ⟨(sLo : Rat), (sHi : Rat)⟩
    let b := (Interval.sub
      (Interval.add (Interval.add (Interval.mulRound etaI logD prec) logQ) ghHull)
      lhsI).roundOut prec
    let c := quadC
    let dMinNat := max n (max bLo sLo)
    let dMaxNat := 2 * n
    if dMaxNat < dMinNat then none
    else
      let fourAC := Interval.mulRound (Interval.scaleNonneg 4 a) c prec
      let disc := Interval.sub (Interval.mulRound b b prec) fourAC
      if disc.hi < 0 then none
      else
        let negTwoA := Interval.scaleNonneg 2 (Interval.neg a)
        if negTwoA.lo ≤ 0 then some dMinNat
        else
          let dPeak := Interval.divPos b negTwoA prec
          let dMin : Rat := (dMinNat : Rat)
          let dMax : Rat := (dMaxNat : Rat)
          let evalQ (dI : Interval) : Interval :=
            let ad2 := Interval.mulRound a (Interval.mulRound dI dI prec) prec
            let bd := Interval.mulRound b dI prec
            Interval.add (Interval.add ad2 bd) c
          if dPeak.hi ≤ dMin && (evalQ (Interval.point dMin)).hi < 0 then none
          else if dMax ≤ dPeak.lo && (evalQ (Interval.point dMax)).hi < 0 then none
          else if !computeRoot then some dMinNat
          else
            let sqrtDisc := Interval.sqrt ⟨max 0 disc.lo, max 0 disc.hi⟩ prec
            let d1 := Interval.divPos (Interval.sub b sqrtDisc) negTwoA prec
            if d1.lo ≤ dMin then some dMinNat
            else some (max dMinNat (Interval.ratCeil d1.lo).toNat)

/-- Small-`β` (`2 ≤ β ≤ 39`) adaptive `η`-bisection check for homogeneous NTRU BDD. -/
def ntruBddCheckSmallBetaS (n : Nat) (logQ quadC logSigmaE logDS : Interval)
    (prec : Nat) : Nat → Nat → Nat → Interval → List Interval → List Interval → Interval → Bool
  | fuel, sLo, sHi, lhsI, logSl, ghSl, ghH =>
    match ntruBddTightDMinBlock n logQ quadC logDS 2 sLo sHi lhsI ghH prec false with
    | none => true
    | some _ =>
      match fuel with
      | 0 => false
      | fNext + 1 =>
        if sLo < sHi then
          let sMid := (sLo + sHi) / 2
          let leftLen := sMid - sLo + 1
          let logSl1 := logSl.take leftLen
          let logSl2 := logSl.drop leftLen
          let ghSl1 := ghSl.take leftLen
          let ghSl2 := ghSl.drop leftLen
          ntruBddCheckSmallBetaS n logQ quadC logSigmaE logDS prec fNext sLo sMid
            (PrimalHybrid.bddLhsFromLogSlice logSigmaE logSl1) logSl1 ghSl1 (PrimalHybrid.bddGhListHull ghSl1) &&
          ntruBddCheckSmallBetaS n logQ quadC logSigmaE logDS prec fNext (sMid + 1) sHi
            (PrimalHybrid.bddLhsFromLogSlice logSigmaE logSl2) logSl2 ghSl2 (PrimalHybrid.bddGhListHull ghSl2)
        else false

/-- All-31-model cost-aware adaptive quadtree block checker for homogeneous NTRU BDD on
`[bLo, bHi] × [sLo, sHi]`. -/
def ntruBddCheckRectAllModels (model : RedCostModel) (targetBits : Rat)
    (n : Nat) (logQ quadC logSigmaE : Interval) (prec : Nat) :
    Nat → Nat → Nat → Nat → Nat → Interval → Rat → Rat →
      Interval → List Interval → List Interval → Interval → Bool
  | depth, bLo, bHi, sLo, sHi, logD, bkzLo, svpLo, lhsI, logSlice, ghSlice, ghHull =>
    if targetBits ≤ bkzLo then true
    else if 40 ≤ sLo && targetBits ≤ svpLo then true
    else if 40 ≤ sLo && targetBits ≤ max bkzLo svpLo + 1 &&
        targetBits ≤ (RedCostModel.log2Add (Interval.point bkzLo) (Interval.point svpLo) prec).lo then
      true
    else
      let narrowCell : Bool := decide (depth == 0) || (decide (sHi ≤ sLo + 1) && decide (bHi ≤ bLo + 1))
      let wantTighten : Bool :=
        narrowCell &&
          (decide (targetBits ≤ bkzLo + 4) ||
            (decide (40 ≤ sLo) && decide (targetBits ≤ max (bkzLo + 4) svpLo + 1)))
      match ntruBddTightDMinBlock n logQ quadC logD bLo sLo sHi lhsI ghHull prec wantTighten with
      | none => true
      | some dTight =>
        let bkzTight :=
          if dTight > max n bLo then model.unboundedCostBlockLower bLo bHi dTight prec
          else bkzLo
        if targetBits ≤ bkzTight then true
        else if 40 ≤ sLo && targetBits ≤ max bkzTight svpLo + 1 &&
            targetBits ≤ (RedCostModel.log2Add (Interval.point bkzTight) (Interval.point svpLo) prec).lo then
          true
        else match depth with
          | 0 => false
          | dNext + 1 =>
            if decide (bLo < bHi) && (!decide (sLo < sHi) || (decide (targetBits ≤ bkzTight + 10) && decide (sHi - sLo < bHi - bLo))) then
              let bMid := (bLo + bHi) / 2
              let bkz1 := model.unboundedCostBlockLower bLo bMid (max n bLo) prec
              let bkz2 := model.unboundedCostBlockLower (bMid + 1) bHi (max n (bMid + 1)) prec
              ntruBddCheckRectAllModels model targetBits n logQ quadC logSigmaE prec dNext bLo bMid sLo sHi
                (logDeltaBlockInterval bLo bMid prec) bkz1 svpLo lhsI logSlice ghSlice ghHull &&
              ntruBddCheckRectAllModels model targetBits n logQ quadC logSigmaE prec dNext (bMid + 1) bHi sLo sHi
                (logDeltaBlockInterval (bMid + 1) bHi prec) bkz2 svpLo lhsI logSlice ghSlice ghHull
            else if sLo < sHi then
              let sMid := (sLo + sHi) / 2
              let leftLen := sMid - sLo + 1
              let logSlice1 := logSlice.take leftLen
              let logSlice2 := logSlice.drop leftLen
              let ghSlice1 := ghSlice.take leftLen
              let ghSlice2 := ghSlice.drop leftLen
              let svp1 := if 40 ≤ sLo then model.unboundedCostBlockLower sLo sMid sLo prec else 0
              let svp2 := if 40 ≤ sMid + 1 then model.unboundedCostBlockLower (sMid + 1) sHi (sMid + 1) prec else 0
              ntruBddCheckRectAllModels model targetBits n logQ quadC logSigmaE prec dNext bLo bHi sLo sMid
                logD bkzLo svp1 (PrimalHybrid.bddLhsFromLogSlice logSigmaE logSlice1) logSlice1 ghSlice1 (PrimalHybrid.bddGhListHull ghSlice1) &&
              ntruBddCheckRectAllModels model targetBits n logQ quadC logSigmaE prec dNext bLo bHi (sMid + 1) sHi
                logD bkzLo svp2 (PrimalHybrid.bddLhsFromLogSlice logSigmaE logSlice2) logSlice2 ghSlice2 (PrimalHybrid.bddGhListHull ghSlice2)
            else false

/-- **Kernel-Certified Unbounded Homogeneous NTRU BDD Checker
(`∀ β ≥ 2, ∀ η ≥ 2, ∀ d ∈ [max n (max β η), 2n]`, ALL 31 `RedCostModel`s, `decide +kernel`-ready)**:
Certifies the homogeneous NTRU BDD model (NO Kannan `tau`) across ALL 31 cost models! -/
def certifyBDDUnbounded (rawParams : NTRUParams) (model : RedCostModel)
    (targetBits : Rat) (svpStep : Nat := 16) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  if targetBits ≤ 0 then true
  else
    let pre := precompute rawParams prec
    let bStep := max 1 blockStep
    let sStep := max 1 svpStep
    let bCut := PrimalHybrid.bddEffectiveCutoffAllModels model targetBits bStep prec
    let sMax := max 49 bCut
    let logList := PrimalHybrid.bddFastLogList sMax prec
    let ghFrom2 := (PrimalHybrid.bddGhOffsetListFromLogList sMax logList prec).drop 2
    let logSFrom2 := logList.drop 2
    let smallDeltas := ([2, 5, 10, 15, 20, 25, 28] : List Nat).map fun bRep => logDeltaInterval bRep prec
    let numS := if bCut ≤ 2 then 0 else (bCut - 2 + sStep - 1) / sStep
    let sBlocks := PrimalHybrid.bddBuildSBlocksAllModels model targetBits pre.logSigmaE bCut sStep prec 2 logSFrom2 ghFrom2 numS
    let smallOk := smallDeltas.all fun logDS =>
      sBlocks.all fun (sLo, sHi, _, lhsI, logSl, ghSl, ghH) =>
        ntruBddCheckSmallBetaS pre.n pre.logQ pre.quadC pre.logSigmaE logDS prec 6 sLo sHi lhsI logSl ghSl ghH
    if !smallOk then false
    else
      let logD40 := logDeltaInterval 40 prec
      let bkz40 := model.unboundedCostBlockLower 40 40 (max pre.n 40) prec
      let ok40 :=
        if targetBits ≤ bkz40 then true
        else sBlocks.all fun (sLo, sHi, svpLo, lhsI, logSl, ghSl, ghH) =>
          ntruBddCheckRectAllModels model targetBits pre.n pre.logQ pre.quadC pre.logSigmaE prec 8
            40 40 sLo sHi logD40 bkz40 svpLo lhsI logSl ghSl ghH
      if !ok40 then false
      else if bCut ≤ 41 then true
      else
        let numB := (bCut - 41 + bStep - 1) / bStep
        let bMeta := PrimalHybrid.bddBuildBMetaAllModels bCut bStep prec 41 numB
        bMeta.all fun (bLo, bHi, logD) =>
          if bLo ≥ bCut then true
          else
            let bkzLo := model.unboundedCostBlockLower bLo bHi (max pre.n bLo) prec
            if targetBits ≤ bkzLo then true
            else
              sBlocks.all fun (sLo, sHi, svpLo, lhsI, logSl, ghSl, ghH) =>
                ntruBddCheckRectAllModels model targetBits pre.n pre.logQ pre.quadC pre.logSigmaE prec 8
                  bLo bHi sLo sHi logD bkzLo svpLo lhsI logSl ghSl ghH

/-! #### Kernel-Certified Unbounded NTRU DSD Volume-Threshold Checker (`certifyDSDUnbounded`) -/

/-- Certified rational enclosure of Euler-Mascheroni constant `γ ≈ 0.5772156649015329`. -/
def eulerGammaInterval : Interval :=
  ⟨5772156649 / 10000000000, 5772156650 / 10000000000⟩

/-- Certified rational enclosure of the circulant dense sublattice log-volume (`[AC:DucWoe21]` Lemma 4.4):
`dslLogVol = (n / 2) * (ln n + ln σ_s² - γ) + (ln 2 + (n - 1)) / 2`. -/
def dslLogVolCirculantInterval (n : Nat) (sigmaSSq : Interval) (prec : Nat := 16) : Interval :=
  let lnN := Interval.logRat (n : Rat) prec
  let lnS := Interval.log sigmaSSq prec
  let base := Interval.sub (Interval.add lnN lnS) eulerGammaInterval
  let term1 := Interval.scaleNonneg ((n : Rat) / 2) base
  let term2 := Interval.scaleNonneg (1 / 2) (Interval.add Interval.ln2 (Interval.ofNat (n - 1)))
  (Interval.add term1 term2).roundOut prec

/-- `O(k)` pure-`Rat` `Interval` enclosure of the even harmonic sum `∑_{j = 1}^{k - 1} 1 / j`. -/
def harmonicEvenLoop (prec : Nat) (acc : Interval) (j : Nat) : Nat → Interval
  | 0 => acc
  | rem + 1 =>
    let next := (Interval.add acc (Interval.divNat (Interval.point 1) j prec)).roundOut prec
    harmonicEvenLoop prec next (j + 1) rem

/-- `O(k)` pure-`Rat` `Interval` enclosure of the odd harmonic sum `∑_{j = 0}^{k - 1} 2 / (2 j + 1)`. -/
def harmonicOddLoop (prec : Nat) (acc : Interval) (j : Nat) : Nat → Interval
  | 0 => acc
  | rem + 1 =>
    let next := (Interval.add acc (Interval.divNat (Interval.point 2) (2 * j + 1) prec)).roundOut prec
    harmonicOddLoop prec next (j + 1) rem

/-- Pure-`Rat` `Interval` enclosure of the exact half-integer Gauss digamma function `ψ(m / 2)`:
- Even `m = 2 k`: `ψ(k) = -γ + ∑_{j = 1}^{k - 1} 1 / j`
- Odd `m = 2 k + 1`: `ψ(k + 1 / 2) = -γ - 2 ln 2 + ∑_{j = 0}^{k - 1} 2 / (2 j + 1)`. -/
def digammaHalfIntInterval (m : Nat) (prec : Nat := 16) : Interval :=
  let negGamma := Interval.neg eulerGammaInterval
  if m % 2 == 0 then
    let k := m / 2
    let hSum := if k ≤ 1 then Interval.point 0 else harmonicEvenLoop prec (Interval.point 0) 1 (k - 1)
    (Interval.add negGamma hSum).roundOut prec
  else
    let k := m / 2
    let hSum := harmonicOddLoop prec (Interval.point 0) 0 k
    let base := Interval.sub negGamma (Interval.scaleNonneg 2 Interval.ln2)
    (Interval.add base hSum).roundOut prec

/-- `O(n)` running-sum loop accumulating `∑_{k = a}^{kStart + rem - 1} E(k)` where
`E(k) = ∑_{j = 1}^{k - 1} 1 / j`. -/
def dslMatrixEvenSumLoop (a prec : Nat) (curE accE : Interval) (k : Nat) : Nat → Interval
  | 0 => accE
  | rem + 1 =>
    let nextAcc := if a ≤ k then (Interval.add accE curE).roundOut prec else accE
    let nextCur := (Interval.add curE (Interval.divNat (Interval.point 1) k prec)).roundOut prec
    dslMatrixEvenSumLoop a prec nextCur nextAcc (k + 1) rem

/-- `O(n)` running-sum loop accumulating `∑_{k = c}^{kStart + rem - 1} O(k)` where
`O(k) = ∑_{j = 0}^{k - 1} 2 / (2 j + 1)`. -/
def dslMatrixOddSumLoop (c prec : Nat) (curO accO : Interval) (k : Nat) : Nat → Interval
  | 0 => accO
  | rem + 1 =>
    let nextAcc := if c ≤ k then (Interval.add accO curO).roundOut prec else accO
    let nextCur := (Interval.add curO (Interval.divNat (Interval.point 2) (2 * k + 1) prec)).roundOut prec
    dslMatrixOddSumLoop c prec nextCur nextAcc (k + 1) rem

/-- `O(n)` pure-`Rat` `Interval` enclosure of the exact matrix dense-sublattice log-volume
`dslLogVolMatrixReal n sigmaS² γ` (`PrimalDSD.DSL_logvol_matrix`):
using the exact algebraic identity
`dslLogVolMatrixReal n σ² γ = (1 / 2) * (n (ln σ² - γ) + (n % 2) ln 2 + ∑_{k=⌊n/2⌋+1}^n E(k) + ∑_{k=⌈n/2⌉}^{n-1} O(k))`. -/
def dslLogVolMatrixInterval (n : Nat) (sigmaSSq : Interval) (prec : Nat := 16) : Interval :=
  if n == 0 then Interval.point 0
  else
    let lnS := Interval.log sigmaSSq prec
    let termBase := Interval.scaleNonneg (n : Rat) (Interval.sub lnS eulerGammaInterval)
    let termLn2 := if n % 2 == 1 then Interval.ln2 else Interval.point 0
    let sumEven := dslMatrixEvenSumLoop (n / 2 + 1) prec (Interval.point 0) (Interval.point 0) 1 n
    let sumOdd := dslMatrixOddSumLoop ((n + 1) / 2) prec (Interval.point 0) (Interval.point 0) 0 n
    let total := Interval.add (Interval.add termBase termLn2) (Interval.add sumEven sumOdd)
    (Interval.scaleNonneg (1 / 2) total).roundOut prec

/-- Dispatch certified dense-sublattice log-volume interval by `NTRUType`:
`.matrix` uses `dslLogVolMatrixInterval`, while `.circulant`/`.fixed` use `dslLogVolCirculantInterval`. -/
def dslLogVolForTypeInterval (t : NTRUType) (n : Nat) (sigmaSSq : Interval)
    (prec : Nat := 16) : Interval :=
  match t with
  | .matrix => dslLogVolMatrixInterval n sigmaSSq prec
  | .circulant | .fixed => dslLogVolCirculantInterval n sigmaSSq prec

/-- Certified conservative primitivity lower-bound correction `-1` (`∑_{d=2}^∞ ζ'(d)/ζ(d) ≈ -0.6305 > -1`)
so `ntruDsdThresholdReal` is conservative relative to `PrimalDSD.DSLI_vols`. -/
def dsdPrimitivityFloor : Rat := -1

/-- Tail-recursive `O(len)` running list `[ψ((m + len - 1)/2), ..., ψ(m/2)]` (in reverse order)
using the exact recurrence `ψ((m + 2)/2) = ψ(m/2) + 2/m` (`m ≥ 1`), starting from
`curOdd = ψ(1/2)` / `curEven = ψ(1)`. Returns `(revList, nextOdd, nextEven)` so the caller can
continue from `m + len` with zero `List.take`/`List.drop`/`List.reverse` and `O(1)` kernel stack depth! -/
def digammaHalfIntRevAux (prec : Nat) (m : Nat) (curOdd curEven : Interval)
    (acc : List Interval) : Nat → (List Interval × Interval × Interval)
  | 0 => (acc, curOdd, curEven)
  | rem + 1 =>
    if m % 2 == 1 then
      let nextOdd := (Interval.add curOdd (Interval.divNat (Interval.point 2) m prec)).roundOut prec
      digammaHalfIntRevAux prec (m + 1) nextOdd curEven (curOdd :: acc) rem
    else
      let nextEven := (Interval.add curEven (Interval.divNat (Interval.point 2) m prec)).roundOut prec
      digammaHalfIntRevAux prec (m + 1) curOdd nextEven (curEven :: acc) rem

/-- Build the suffix-sum list `[projLoss(n, 1), projLoss(n, 2), ..., projLoss(n, n)]` in `O(n)`
where `projLoss(n, k) = dsdPrimitivityFloor + (1/2) ∑_{l = k+1}^n (ψ(l/2) - ψ((n + l)/2))`
(`PrimalDSD.proj_logloss` + conservative primitivity floor `-1`), walking reversed
`[ψ(n/2), ..., ψ(1/2)]` and `[ψ((2n)/2), ..., ψ((n+1)/2)]` in `O(1)` per step! -/
def dsdProjLossListAux (prec : Nat) :
    List Interval → List Interval → Interval → List Interval → List Interval
  | [], _, _, acc => acc
  | _, [], _, acc => acc
  | dgK :: dgKRest, dgNK :: dgNKRest, curAcc, acc =>
    let accAtK := curAcc :: acc
    match dgKRest with
    | [] => accAtK
    | _ :: _ =>
      let term := Interval.scaleNonneg (1 / 2) (Interval.sub dgK dgNK)
      let nextAcc := (Interval.add curAcc term).roundOut prec
      dsdProjLossListAux prec dgKRest dgNKRest nextAcc accAtK

/-- Build the `β`-independent DSD constant term list `[constTerm(1), ..., constTerm(n)]`:
`constTerm(k) = ghOffset(k) + (dslLogVol + projLoss(n, k)) / k - (n / (2k)) (ln q + ln ξ) - (1/2) ln(n + k)`,
walking `ghRem`, `plRem`, and `logNKRem = [log(n+1), ..., log(2n)]` in `O(1)` lockstep! -/
def dsdConstTermListAux (n prec : Nat) (dslLv logQPlusXi : Interval) :
    Nat → List Interval → List Interval → List Interval → List Interval
  | _, [], _, _ => []
  | _, _, [], _ => []
  | _, _, _, [] => []
  | k, ghK :: ghRest, plK :: plRest, logNK :: logNKRest =>
    let volNum := Interval.add dslLv plK
    let volDivK := Interval.divNat volNum k prec
    let qCoeff : Rat := (n : Rat) / ((2 * k : Nat) : Rat)
    let qTerm := Interval.scaleNonneg qCoeff logQPlusXi
    let halfLogNK := Interval.scaleNonneg (1 / 2) logNK
    let ct := (Interval.sub (Interval.sub (Interval.add ghK volDivK) qTerm) halfLogNK).roundOut prec
    ct :: dsdConstTermListAux n prec dslLv logQPlusXi (k + 1) ghRest plRest logNKRest

/-- Group `constTerm` entries `[1..n]` into blocks `(kLo, kHi, constSlice, constHull)` of width `kStep`. -/
def dsdBuildKBlocks (n kStep kLo : Nat) (ctRem : List Interval) :
    Nat → List (Nat × Nat × List Interval × Interval)
  | 0 => []
  | rem + 1 =>
    if kLo > n then []
    else
      let kHi := min n (kLo + kStep - 1)
      let len := kHi - kLo + 1
      let sl := ctRem.take len
      let nxt := ctRem.drop len
      (kLo, kHi, sl, PrimalHybrid.bddGhListHull sl) :: dsdBuildKBlocks n kStep (kHi + 1) nxt rem

/-- Check that for ALL `β ∈ [bLo, bHi]` (`ln δ(β) ∈ logD`) and ALL `k ∈ [kLo, kHi]`
(`constTerm(k) ∈ ctHull`), the DSD margin `slopeCoeff(n, k, β) · ln δ(β) + (1/2) ln β + constTerm(k)`
is strictly positive (`> 0`), bisecting on `k` or `β` when needed.
Uses exact antitonicity of `(n² + k² + k) / k` on `1 ≤ k ≤ n`! -/
def dsdCheckBlock (n prec : Nat) :
    Nat → Nat → Nat → Interval → Interval → Nat → Nat → List Interval → Interval → Bool
  | fuel, bLo, bHi, logD, halfLogBeta, kLo, kHi, ctSl, ctHull =>
    let fLo : Rat := ((n * n + kHi * kHi + kHi : Nat) : Rat) / (kHi : Rat)
    let fHi : Rat := ((n * n + kLo * kLo + kLo : Nat) : Rat) / (kLo : Rat)
    let slopeI : Interval := ⟨fLo - ((2 * bHi : Nat) : Rat), fHi - ((2 * bLo : Nat) : Rat)⟩
    let margin := Interval.add (Interval.add (Interval.mulRound slopeI logD prec) halfLogBeta) ctHull
    if 0 < margin.lo then true
    else match fuel with
      | 0 => false
      | fNext + 1 =>
        if kLo < kHi then
          let kMid := (kLo + kHi) / 2
          let leftLen := kMid - kLo + 1
          let sl1 := ctSl.take leftLen
          let sl2 := ctSl.drop leftLen
          dsdCheckBlock n prec fNext bLo bHi logD halfLogBeta kLo kMid sl1 (PrimalHybrid.bddGhListHull sl1) &&
          dsdCheckBlock n prec fNext bLo bHi logD halfLogBeta (kMid + 1) kHi sl2 (PrimalHybrid.bddGhListHull sl2)
        else if bLo < bHi && 41 ≤ bLo then
          let bMid := (bLo + bHi) / 2
          let hl1 := Interval.scaleNonneg (1 / 2) ⟨(Interval.logRat (bLo : Rat) prec).lo, (Interval.logRat (bMid : Rat) prec).hi⟩
          let hl2 := Interval.scaleNonneg (1 / 2) ⟨(Interval.logRat ((bMid + 1 : Nat) : Rat) prec).lo, (Interval.logRat (bHi : Rat) prec).hi⟩
          dsdCheckBlock n prec fNext bLo bMid (logDeltaBlockInterval bLo bMid prec) hl1 kLo kHi ctSl ctHull &&
          dsdCheckBlock n prec fNext (bMid + 1) bHi (logDeltaBlockInterval (bMid + 1) bHi prec) hl2 kLo kHi ctSl ctHull
        else false

/-- **Kernel-Certified Unbounded NTRU DSD Claim 3.1 Volume-Threshold Lower-Bound Checker
(`∀ β ∈ [2, 2n], ∀ k ∈ [1, n]`, ALL 31 `RedCostModel`s, `decide +kernel`-ready)**:
Certifies via pure-`Rat` `Interval` arithmetic that for EVERY `β ≥ 2` with
`log2CostReal model β (2 n) < targetBits` and EVERY dense-sublattice intersection dimension
`k ∈ [1, n]`, the `[AC:DucWoe21]` Claim 3.1 projected dense-sublattice GH volume threshold
(with exact half-integer digamma projection loss + conservative primitivity floor `-1`)
strictly exceeds the BKZ-`β` GSA Gram-Schmidt norm at `κ = n + k - β`, so the Claim 3.1 DSD
volume-threshold trigger cannot fire below `targetBits`! -/
def certifyDSDUnbounded (rawParams : NTRUParams) (model : RedCostModel)
    (targetBits : Rat) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  if targetBits ≤ 0 then true
  else
    let pre := precompute rawParams prec
    let n := pre.n
    if n == 0 then false
    else
      let d := 2 * n
      let bStep := max 1 blockStep
      let bCut := min (d + 1) (PrimalHybrid.bddEffectiveCutoffAllModels model targetBits bStep prec)
      let logMax := max 49 d
      let logList := PrimalHybrid.bddFastLogList logMax prec
      let logFrom1 := Interval.point 0 :: logList.drop 2
      let logNKList := (logFrom1.drop n).take n
      let ghFrom1 := Interval.point 0 :: (PrimalHybrid.bddGhOffsetListFromLogList logMax logList prec).drop 2
      let ghForN := ghFrom1.take n
      let negGamma := Interval.neg eulerGammaInterval
      let curOdd0 := Interval.sub negGamma (Interval.scaleNonneg 2 Interval.ln2)
      let (dgKRev, oddMid, evenMid) := digammaHalfIntRevAux prec 1 curOdd0 negGamma [] n
      let (dgNKRev, _, _) := digammaHalfIntRevAux prec (n + 1) oddMid evenMid [] n
      let projLosses := dsdProjLossListAux prec dgKRev dgNKRev (Interval.point dsdPrimitivityFloor) []
      let dslLv := dslLogVolForTypeInterval rawParams.ntruType n pre.sigmaSSq prec
      let logQPlusXi := Interval.add pre.logQ pre.logXi
      let constTerms := dsdConstTermListAux n prec dslLv logQPlusXi 1 ghForN projLosses logNKList
      let kStep := max 1 blockStep
      let numK := (n + kStep - 1) / kStep
      let kBlocks := dsdBuildKBlocks n kStep 1 constTerms numK
      let halfLogBetaRange (bLo bHi : Nat) : Interval :=
        let lLo := (Interval.logRat (bLo : Rat) prec).lo
        let lHi := if bLo == bHi then (Interval.logRat (bLo : Rat) prec).hi
                   else (Interval.logRat (bHi : Rat) prec).hi
        Interval.scaleNonneg (1 / 2) ⟨lLo, max lLo lHi⟩
      -- Small `β ∈ [2, 39]` grouped by the 7 exact `deltaSmall` buckets
      let smallBuckets : List (Nat × Nat × Interval) :=
        [ (2, 4, logDeltaInterval 2 prec)
        , (5, 9, logDeltaInterval 5 prec)
        , (10, 14, logDeltaInterval 10 prec)
        , (15, 19, logDeltaInterval 15 prec)
        , (20, 24, logDeltaInterval 20 prec)
        , (25, 27, logDeltaInterval 25 prec)
        , (28, 39, logDeltaInterval 28 prec) ]
      let smallOk := smallBuckets.all fun (bLo, bHi, logDS) =>
        if bLo ≥ bCut then true
        else
          let bHiEff := min (bCut - 1) bHi
          let hl := halfLogBetaRange bLo bHiEff
          kBlocks.all fun (kLo, kHi, ctSl, ctH) =>
            dsdCheckBlock n prec 8 bLo bHiEff logDS hl kLo kHi ctSl ctH
      if !smallOk then false
      else if bCut ≤ 40 then true
      else
        let logD40 := logDeltaInterval 40 prec
        let bkz40 := model.unboundedCostBlockLower 40 40 d prec
        let ok40 :=
          if targetBits ≤ bkz40 then true
          else
            let hl40 := halfLogBetaRange 40 40
            kBlocks.all fun (kLo, kHi, ctSl, ctH) =>
              dsdCheckBlock n prec 8 40 40 logD40 hl40 kLo kHi ctSl ctH
        if !ok40 then false
        else if bCut ≤ 41 then true
        else
          let numB := (bCut - 41 + bStep - 1) / bStep
          let bMeta := PrimalHybrid.bddBuildBMetaAllModels bCut bStep prec 41 numB
          bMeta.all fun (bLo, bHi, logD) =>
            if bLo ≥ bCut then true
            else
              let bkzLo := model.unboundedCostBlockLower bLo bHi d prec
              if targetBits ≤ bkzLo then true
              else
                let hl := halfLogBetaRange bLo bHi
                kBlocks.all fun (kLo, kHi, ctSl, ctH) =>
                  dsdCheckBlock n prec 8 bLo bHi logD hl kLo kHi ctSl ctH

/-! #### Kernel-Certified Unbounded Homogeneous NTRU Primal Hybrid Checker (`certifyHybridUnbounded`) -/

/-- Parameterized homogeneous NTRU BDD quadratic checker on `[bLo, bHi] × [sLo, sHi]` at residual
secret dimension `nRem` and dimension ceiling `dMax` (NO Kannan `tau`):
- `A = -ln δ(β)`
- `B = η · ln δ(β) + ln q + ghOffset(η) - lhs(η)`
- `C = nRem · (ln ξ - ln q)`.
Returns `none` if no `d ∈ [max nRem (max bLo sLo), dMax]` can satisfy `A d² + B d + C ≥ 0`,
else `some dTight` (`≥ max nRem (max bLo sLo)`). -/
def ntruBddTightDMinBlockAt (nRem dMax : Nat) (logQ quadC : Interval)
    (logD : Interval) (bLo sLo sHi : Nat) (lhsI ghHull : Interval)
    (prec : Nat) (computeRoot : Bool) : Option Nat :=
  let a := Interval.neg logD
  if a.hi ≥ 0 then some (max nRem (max bLo sLo))
  else
    let etaI : Interval := ⟨(sLo : Rat), (sHi : Rat)⟩
    let b := (Interval.sub
      (Interval.add (Interval.add (Interval.mulRound etaI logD prec) logQ) ghHull)
      lhsI).roundOut prec
    let c := quadC
    let dMinNat := max nRem (max bLo sLo)
    if dMax < dMinNat then none
    else
      let fourAC := Interval.mulRound (Interval.scaleNonneg 4 a) c prec
      let disc := Interval.sub (Interval.mulRound b b prec) fourAC
      if disc.hi < 0 then none
      else
        let negTwoA := Interval.scaleNonneg 2 (Interval.neg a)
        if negTwoA.lo ≤ 0 then some dMinNat
        else
          let dPeak := Interval.divPos b negTwoA prec
          let dMin : Rat := (dMinNat : Rat)
          let dMaxR : Rat := (dMax : Rat)
          let evalQ (dI : Interval) : Interval :=
            let ad2 := Interval.mulRound a (Interval.mulRound dI dI prec) prec
            let bd := Interval.mulRound b dI prec
            Interval.add (Interval.add ad2 bd) c
          if dPeak.hi ≤ dMin && (evalQ (Interval.point dMin)).hi < 0 then none
          else if dMaxR ≤ dPeak.lo && (evalQ (Interval.point dMaxR)).hi < 0 then none
          else if !computeRoot then some dMinNat
          else
            let sqrtDisc := Interval.sqrt ⟨max 0 disc.lo, max 0 disc.hi⟩ prec
            let d1 := Interval.divPos (Interval.sub b sqrtDisc) negTwoA prec
            if d1.lo ≤ dMin then some dMinNat
            else some (max dMinNat (Interval.ratCeil d1.lo).toNat)

/-- Small-`β` (`2 ≤ β ≤ 39`) adaptive `η`-bisection check for parameterized homogeneous NTRU BDD
at `(nRem, dMax)`. -/
def ntruBddCheckSmallBetaSAt (nRem dMax : Nat) (logQ quadC logSigmaE logDS : Interval)
    (prec : Nat) : Nat → Nat → Nat → Interval → List Interval → List Interval → Interval → Bool
  | fuel, sLo, sHi, lhsI, logSl, ghSl, ghH =>
    match ntruBddTightDMinBlockAt nRem dMax logQ quadC logDS 2 sLo sHi lhsI ghH prec false with
    | none => true
    | some _ =>
      match fuel with
      | 0 => false
      | fNext + 1 =>
        if sLo < sHi then
          let sMid := (sLo + sHi) / 2
          let leftLen := sMid - sLo + 1
          let logSl1 := logSl.take leftLen
          let logSl2 := logSl.drop leftLen
          let ghSl1 := ghSl.take leftLen
          let ghSl2 := ghSl.drop leftLen
          ntruBddCheckSmallBetaSAt nRem dMax logQ quadC logSigmaE logDS prec fNext sLo sMid
            (PrimalHybrid.bddLhsFromLogSlice logSigmaE logSl1) logSl1 ghSl1 (PrimalHybrid.bddGhListHull ghSl1) &&
          ntruBddCheckSmallBetaSAt nRem dMax logQ quadC logSigmaE logDS prec fNext (sMid + 1) sHi
            (PrimalHybrid.bddLhsFromLogSlice logSigmaE logSl2) logSl2 ghSl2 (PrimalHybrid.bddGhListHull ghSl2)
        else false

/-- All-31-model cost-aware adaptive quadtree block checker for parameterized homogeneous NTRU BDD
at `(nRem, dMax)` on `[bLo, bHi] × [sLo, sHi]`. -/
def ntruBddCheckRectAllModelsAt (model : RedCostModel) (targetBits : Rat)
    (nRem dMax : Nat) (logQ quadC logSigmaE : Interval) (prec : Nat) :
    Nat → Nat → Nat → Nat → Nat → Interval → Rat → Rat →
      Interval → List Interval → List Interval → Interval → Bool
  | depth, bLo, bHi, sLo, sHi, logD, bkzLo, svpLo, lhsI, logSlice, ghSlice, ghHull =>
    if targetBits ≤ bkzLo then true
    else if 40 ≤ sLo && targetBits ≤ svpLo then true
    else if 40 ≤ sLo && targetBits ≤ max bkzLo svpLo + 1 &&
        targetBits ≤ (RedCostModel.log2Add (Interval.point bkzLo) (Interval.point svpLo) prec).lo then
      true
    else
      let narrowCell : Bool := decide (depth == 0) || (decide (sHi ≤ sLo + 1) && decide (bHi ≤ bLo + 1))
      let wantTighten : Bool :=
        narrowCell &&
          (decide (targetBits ≤ bkzLo + 4) ||
            (decide (40 ≤ sLo) && decide (targetBits ≤ max (bkzLo + 4) svpLo + 1)))
      match ntruBddTightDMinBlockAt nRem dMax logQ quadC logD bLo sLo sHi lhsI ghHull prec wantTighten with
      | none => true
      | some dTight =>
        let bkzTight :=
          if dTight > max nRem bLo then model.unboundedCostBlockLower bLo bHi dTight prec
          else bkzLo
        if targetBits ≤ bkzTight then true
        else if 40 ≤ sLo && targetBits ≤ max bkzTight svpLo + 1 &&
            targetBits ≤ (RedCostModel.log2Add (Interval.point bkzTight) (Interval.point svpLo) prec).lo then
          true
        else match depth with
          | 0 => false
          | dNext + 1 =>
            if decide (bLo < bHi) && (!decide (sLo < sHi) || (decide (targetBits ≤ bkzTight + 10) && decide (sHi - sLo < bHi - bLo))) then
              let bMid := (bLo + bHi) / 2
              let bkz1 := model.unboundedCostBlockLower bLo bMid (max nRem bLo) prec
              let bkz2 := model.unboundedCostBlockLower (bMid + 1) bHi (max nRem (bMid + 1)) prec
              ntruBddCheckRectAllModelsAt model targetBits nRem dMax logQ quadC logSigmaE prec dNext bLo bMid sLo sHi
                (logDeltaBlockInterval bLo bMid prec) bkz1 svpLo lhsI logSlice ghSlice ghHull &&
              ntruBddCheckRectAllModelsAt model targetBits nRem dMax logQ quadC logSigmaE prec dNext (bMid + 1) bHi sLo sHi
                (logDeltaBlockInterval (bMid + 1) bHi prec) bkz2 svpLo lhsI logSlice ghSlice ghHull
            else if sLo < sHi then
              let sMid := (sLo + sHi) / 2
              let leftLen := sMid - sLo + 1
              let logSlice1 := logSlice.take leftLen
              let logSlice2 := logSlice.drop leftLen
              let ghSlice1 := ghSlice.take leftLen
              let ghSlice2 := ghSlice.drop leftLen
              let svp1 := if 40 ≤ sLo then model.unboundedCostBlockLower sLo sMid sLo prec else 0
              let svp2 := if 40 ≤ sMid + 1 then model.unboundedCostBlockLower (sMid + 1) sHi (sMid + 1) prec else 0
              ntruBddCheckRectAllModelsAt model targetBits nRem dMax logQ quadC logSigmaE prec dNext bLo bHi sLo sMid
                logD bkzLo svp1 (PrimalHybrid.bddLhsFromLogSlice logSigmaE logSlice1) logSlice1 ghSlice1 (PrimalHybrid.bddGhListHull ghSlice1) &&
              ntruBddCheckRectAllModelsAt model targetBits nRem dMax logQ quadC logSigmaE prec dNext bLo bHi (sMid + 1) sHi
                logD bkzLo svp2 (PrimalHybrid.bddLhsFromLogSlice logSigmaE logSlice2) logSlice2 ghSlice2 (PrimalHybrid.bddGhListHull ghSlice2)
            else false

/-- Universal All-31-Model precomputed-table `∀ β ≥ 2, ∀ η ≥ 2, ∀ d ∈ [max nRem (max β η), dMax]`
homogeneous NTRU BDD checker at `(nRem, dMax)`. -/
def certifyNTRUBDDAtNRemPrecompAllModels (nRem dMax : Nat)
    (model : RedCostModel) (targetBits : Rat) (bCut : Nat)
    (logQ logXi logSigmaE : Interval)
    (smallDeltas : List Interval)
    (logD40 : Interval)
    (sBlocks : List (Nat × Nat × Rat × Interval × List Interval × List Interval × Interval))
    (bMeta : List (Nat × Nat × Interval))
    (prec : Nat := 16) : Bool :=
  if targetBits ≤ 0 then true
  else
    let quadC := (Interval.scaleNonneg (nRem : Rat) (Interval.sub logXi logQ)).roundOut prec
    let smallOk := smallDeltas.all fun logDS =>
      sBlocks.all fun (sLo, sHi, _, lhsI, logSl, ghSl, ghH) =>
        ntruBddCheckSmallBetaSAt nRem dMax logQ quadC logSigmaE logDS prec 6 sLo sHi lhsI logSl ghSl ghH
    if !smallOk then false
    else
      let bkz40 := model.unboundedCostBlockLower 40 40 (max nRem 40) prec
      let ok40 :=
        if targetBits ≤ bkz40 then true
        else sBlocks.all fun (sLo, sHi, svpLo, lhsI, logSl, ghSl, ghH) =>
          ntruBddCheckRectAllModelsAt model targetBits nRem dMax logQ quadC logSigmaE prec 8
            40 40 sLo sHi logD40 bkz40 svpLo lhsI logSl ghSl ghH
      if !ok40 then false
      else if bCut ≤ 41 then true
      else
        bMeta.all fun (bLo, bHi, logD) =>
          if bLo ≥ bCut then true
          else
            let bkzLo := model.unboundedCostBlockLower bLo bHi (max nRem bLo) prec
            if targetBits ≤ bkzLo then true
            else
              sBlocks.all fun (sLo, sHi, svpLo, lhsI, logSl, ghSl, ghH) =>
                ntruBddCheckRectAllModelsAt model targetBits nRem dMax logQ quadC logSigmaE prec 8
                  bLo bHi sLo sHi logD bkzLo svpLo lhsI logSl ghSl ghH

def checkNTRUHybridZBlockAllModels (n : Nat) (model : RedCostModel)
    (targetBits hSplitBits guessScale rotBitsHi : Rat)
    (logQ logXi logSigmaE : Interval) (tbl : PrimalHybrid.PrimalHybridBDDTablesAllModels)
    (prec zLo zHi : Nat) : Bool :=
  if zHi ≥ n then false
  else
    let guessLo : Rat := max 0 (guessScale * (zLo : Rat) * hSplitBits - rotBitsHi)
    if targetBits ≤ guessLo then true
    else
      let nRem := n - zHi
      let dMax := 2 * n - zLo
      if decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (targetBits - 1)) (Interval.point guessLo) prec).lo) then
        certifyNTRUBDDAtNRemPrecompAllModels nRem dMax model (targetBits - 1) tbl.bCut1
          logQ logXi logSigmaE tbl.smallDeltas tbl.logD40 tbl.sBlocks1 tbl.bMeta prec
      else if decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (targetBits - 1 / 4)) (Interval.point guessLo) prec).lo) then
        certifyNTRUBDDAtNRemPrecompAllModels nRem dMax model (targetBits - 1 / 4) tbl.bCutQ
          logQ logXi logSigmaE tbl.smallDeltas tbl.logD40 tbl.sBlocksQ tbl.bMeta prec
      else
        decide (targetBits ≤ (RedCostModel.log2Add (Interval.point targetBits) (Interval.point guessLo) prec).lo) &&
        certifyNTRUBDDAtNRemPrecompAllModels nRem dMax model targetBits tbl.bCut0
          logQ logXi logSigmaE tbl.smallDeltas tbl.logD40 tbl.sBlocks0 tbl.bMeta prec

def checkNTRUHybridZBisectAllModels (n : Nat) (model : RedCostModel)
    (targetBits hSplitBits guessScale rotBitsHi : Rat)
    (logQ logXi logSigmaE : Interval) (tbl : PrimalHybrid.PrimalHybridBDDTablesAllModels)
    (prec zLo zHi : Nat) : Nat → Bool
  | 0 =>
    checkNTRUHybridZBlockAllModels n model targetBits hSplitBits guessScale rotBitsHi
      logQ logXi logSigmaE tbl prec zLo zHi
  | fuel + 1 =>
    if checkNTRUHybridZBlockAllModels n model targetBits hSplitBits guessScale rotBitsHi
        logQ logXi logSigmaE tbl prec zLo zHi then true
    else if zLo ≥ zHi then false
    else
      let mid := (zLo + zHi) / 2
      checkNTRUHybridZBisectAllModels n model targetBits hSplitBits guessScale rotBitsHi
        logQ logXi logSigmaE tbl prec zLo mid fuel &&
      checkNTRUHybridZBisectAllModels n model targetBits hSplitBits guessScale rotBitsHi
        logQ logXi logSigmaE tbl prec (mid + 1) zHi fuel

def checkNTRUHybridLoopZAllModels (n zLim zStep : Nat) (model : RedCostModel)
    (targetBits hSplitBits guessScale rotBitsHi : Rat)
    (logQ logXi logSigmaE : Interval) (tbl : PrimalHybrid.PrimalHybridBDDTablesAllModels)
    (prec z0 : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if z0 > zLim then true
    else
      let zHi := min zLim (z0 + zStep - 1)
      if checkNTRUHybridZBisectAllModels n model targetBits hSplitBits guessScale rotBitsHi
          logQ logXi logSigmaE tbl prec z0 zHi 4 then
        checkNTRUHybridLoopZAllModels n zLim zStep model targetBits hSplitBits guessScale rotBitsHi
          logQ logXi logSigmaE tbl prec (zHi + 1) rem
      else false

/-- **Kernel-Certified Unbounded Homogeneous NTRU Primal Hybrid Checker
(`∀ ζ ≤ n`, including Pure Guessing `ζ = n` AND `0 ≤ ζ < n`, `∀ β ≥ 2`, `∀ η ≥ 2`,
`∀ d ∈ [max (n - ζ) (max β η), 2n - ζ]`, ALL 31 `RedCostModel`s, `decide +kernel`-ready)**:
Supports both classical (`guessScale = 1` or `1/2`, `ampScale = 1`) and quantum Grover
(`guessScale = 1/2`, `ampScale = 1/2`) modes, with optional circulant rotational speedup
(`useRingRot = true`, crediting `rotScaleOf ampScale · log₂(rotDim)` where `rotDim = 1` for
`.matrix` and `n` for `.circulant`/`.fixed`). -/
def certifyHybridUnbounded (rawParams : NTRUParams) (model : RedCostModel)
    (targetBits : Rat) (hSplitBits : Rat) (guessScale : Rat := 1)
    (useRingRot : Bool := false) (zStep : Nat := 16)
    (svpStep : Nat := 16) (blockStep : Nat := 16) (prec : Nat := 16)
    (ampScale : Rat := 1) : Bool :=
  if hSplitBits ≤ 0 || guessScale ≤ 0 then false
  else
    let p := rawParams.normalize prec
    if p.n < 2 then false
    else
      let pre := precompute rawParams prec
      let xi := p.xiInterval prec
      if xi.hi > (p.q : Rat) then false
      else
        let rotDim : Nat := if p.ntruType == .matrix then 1 else p.n
        let rotRawHi : Rat :=
          if useRingRot && decide (1 < rotDim) then
            max 0 (Interval.log2 (Interval.ofNat rotDim) prec).hi
          else 0
        let rotScale : Rat := PrimalHybrid.rotScaleOf ampScale
        let rotBitsHi : Rat := rotScale * rotRawHi
        let pureGuessLo : Rat := max 0 (guessScale * (p.n : Rat) * hSplitBits - rotBitsHi)
        if !(targetBits ≤ pureGuessLo) then false
        else
          let zCutNat : Nat :=
            (Interval.ratCeil (max 0 ((targetBits + rotBitsHi) / (guessScale * hSplitBits)))).toNat
          let zLim : Nat := min (p.n - 1) zCutNat
          let cutoffOk : Bool :=
            zLim == p.n - 1 ||
            decide (targetBits ≤ max 0 (guessScale * ((zLim + 1 : Nat) : Rat) * hSplitBits - rotBitsHi))
          if !cutoffOk then false
          else
            let tbl := PrimalHybrid.buildPrimalHybridBDDTablesAllModels model targetBits pre.logSigmaE svpStep blockStep prec
            let zSt := max 1 zStep
            let numZ := (zLim + 1 + zSt - 1) / zSt
            checkNTRUHybridLoopZAllModels p.n zLim zSt model targetBits hSplitBits guessScale rotBitsHi
              pre.logQ pre.logXi pre.logSigmaE tbl prec 0 numZ

/-! #### Kernel-Certified Unbounded Homogeneous NTRU Babai Nearest-Plane (`η = 1`) Hybrid Checker (`certifyBabaiHybridUnbounded`) -/

/-- Closed-form `O(1)` upper bound on the homogeneous NTRU GSA last Gram-Schmidt log-norm
`ntruGsaLastLogBStarReal d nRem q β ξ = ((d - nRem) ln q + nRem ln ξ) / d - (d - 1) ln δ(β)`
across ALL `nRem ∈ [nRemMin, nRemMax]` and ALL `d ∈ [dMin, dMax]` (`2 ≤ dMin ≤ dMax`),
using exact endpoint monotonicity on `[dMin, dMax]` plus AM-GM when the interior optimum lies in
`(dMin, dMax)`. -/
def ntruGsaLastLogBStarBlockUpper (nRemMin nRemMax dMin dMax : Nat)
    (logQ logXi : Interval) (logDLo : Rat) (prec : Nat := 16) : Rat :=
  let diffHi : Rat := logXi.hi - logQ.lo
  let cHi : Rat :=
    if 0 ≤ diffHi then (nRemMax : Rat) * diffHi else (nRemMin : Rat) * diffHi
  if 0 ≤ cHi then
    logQ.hi + cHi / (dMin : Rat) - ((dMin - 1 : Nat) : Rat) * logDLo
  else
    let negC : Rat := -cHi
    if negC ≤ (dMin : Rat) * (dMin : Rat) * logDLo then
      logQ.hi - negC / (dMin : Rat) - ((dMin - 1 : Nat) : Rat) * logDLo
    else if (dMax : Rat) * (dMax : Rat) * logDLo ≤ negC then
      logQ.hi - negC / (dMax : Rat) - ((dMax - 1 : Nat) : Rat) * logDLo
    else
      let sqrtProdLo : Rat := (Interval.sqrtRat (negC * logDLo) prec).lo
      logQ.hi + logDLo - 2 * sqrtProdLo

/-- Adaptive 1D `β`-bisection check on `[bLo, bHi]` (`41 ≤ bLo ≤ bHi`) for homogeneous NTRU
Babai Nearest-Plane (`η = 1`) hybrid at a fixed `[zLo, zHi]` block. -/
def checkNTRUBabaiBBisect (model : RedCostModel)
    (targetBits guessRawLo rotBitsHi ampScale logSqrt2PiSigLo : Rat)
    (nRemMin nRemMax dMax : Nat) (logQ logXi : Interval)
    (prec : Nat) : Nat → Nat → Nat → Interval → Bool
  | fuel, bLo, bHi, logD =>
    let dMin := max nRemMin bLo
    if dMax < dMin then true
    else if logD.lo ≤ 0 then false
    else
      let bStarHi := ntruGsaLastLogBStarBlockUpper nRemMin nRemMax dMin dMax logQ logXi logD.lo prec
      let tailSumLo : Rat := PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logD.hi
      let ampLo : Rat := ampScale * (tailSumLo / Interval.ln2.hi)
      let onlineLo : Rat := max 0 (guessRawLo + ampLo - rotBitsHi)
      if targetBits ≤ onlineLo then true
      else
        let bkzLo := model.unboundedCostBlockLower bLo bHi dMin prec
        if targetBits ≤ bkzLo then true
        else if targetBits ≤ max bkzLo onlineLo + 1 &&
            targetBits ≤ (RedCostModel.log2Add (Interval.point bkzLo) (Interval.point onlineLo) prec).lo then
          true
        else match fuel with
          | 0 => false
          | fNext + 1 =>
            if bLo < bHi then
              let bMid := (bLo + bHi) / 2
              checkNTRUBabaiBBisect model targetBits guessRawLo rotBitsHi ampScale logSqrt2PiSigLo
                nRemMin nRemMax dMax logQ logXi prec fNext bLo bMid (logDeltaBlockInterval bLo bMid prec) &&
              checkNTRUBabaiBBisect model targetBits guessRawLo rotBitsHi ampScale logSqrt2PiSigLo
                nRemMin nRemMax dMax logQ logXi prec fNext (bMid + 1) bHi (logDeltaBlockInterval (bMid + 1) bHi prec)
            else false

/-- Single `[zLo, zHi]` block check across ALL `β ≥ 2` and ALL `d ∈ [max (n - ζ) β, 2n - ζ]`
for homogeneous NTRU Babai Nearest-Plane (`η = 1`) hybrid. -/
def checkNTRUBabaiZBlock (n : Nat) (model : RedCostModel)
    (targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo : Rat)
    (logQ logXi : Interval)
    (smallBuckets : List (Nat × Interval))
    (logD40 : Interval) (bCut : Nat) (bMeta : List (Nat × Nat × Interval))
    (prec zLo zHi : Nat) : Bool :=
  if zHi ≥ n then false
  else
    let guessRawLo : Rat := guessScale * (zLo : Rat) * hSplitBits
    let guessLo : Rat := max 0 (guessRawLo - rotBitsHi)
    if targetBits ≤ guessLo then true
    else
      let nRemMin := n - zHi
      let nRemMax := n - zLo
      let dMax := 2 * n - zLo
      let smallOk := smallBuckets.all fun (bBucketLo, logDI) =>
        let dMin := max nRemMin bBucketLo
        if dMax < dMin then true
        else if logDI.lo ≤ 0 then false
        else
          let bStarHi := ntruGsaLastLogBStarBlockUpper nRemMin nRemMax dMin dMax logQ logXi logDI.lo prec
          let tailSumLo : Rat := PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDI.hi
          let ampLo : Rat := ampScale * (tailSumLo / Interval.ln2.hi)
          let onlineLo : Rat := max 0 (guessRawLo + ampLo - rotBitsHi)
          decide (targetBits ≤ onlineLo) ||
            (decide (targetBits ≤ max 0 onlineLo + 1) &&
              decide (targetBits ≤ (RedCostModel.log2Add (Interval.point 0) (Interval.point onlineLo) prec).lo))
      if !smallOk then false
      else
        let dMin40 := max nRemMin 40
        let ok40 : Bool :=
          if dMax < dMin40 then true
          else if logD40.lo ≤ 0 then false
          else
            let bStarHi40 := ntruGsaLastLogBStarBlockUpper nRemMin nRemMax dMin40 dMax logQ logXi logD40.lo prec
            let tailSumLo40 : Rat := PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin40 logSqrt2PiSigLo bStarHi40 logD40.hi
            let ampLo40 : Rat := ampScale * (tailSumLo40 / Interval.ln2.hi)
            let onlineLo40 : Rat := max 0 (guessRawLo + ampLo40 - rotBitsHi)
            if targetBits ≤ onlineLo40 then true
            else
              let bkz40 := model.unboundedCostBlockLower 40 40 dMin40 prec
              decide (targetBits ≤ bkz40) ||
                (decide (targetBits ≤ max bkz40 onlineLo40 + 1) &&
                  decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkz40) (Interval.point onlineLo40) prec).lo))
        if !ok40 then false
        else if bCut ≤ 41 then true
        else
          bMeta.all fun (bLo, bHi, logD) =>
            if bLo ≥ bCut then true
            else
              checkNTRUBabaiBBisect model targetBits guessRawLo rotBitsHi ampScale logSqrt2PiSigLo
                nRemMin nRemMax dMax logQ logXi prec 5 bLo bHi logD

/-- Adaptive 1D `ζ`-bisection on `[zLo, zHi]` for `checkNTRUBabaiZBlock`. -/
def checkNTRUBabaiZBisect (n : Nat) (model : RedCostModel)
    (targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo : Rat)
    (logQ logXi : Interval)
    (smallBuckets : List (Nat × Interval))
    (logD40 : Interval) (bCut : Nat) (bMeta : List (Nat × Nat × Interval))
    (prec zLo zHi : Nat) : Nat → Bool
  | 0 =>
    checkNTRUBabaiZBlock n model targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo
      logQ logXi smallBuckets logD40 bCut bMeta prec zLo zHi
  | fuel + 1 =>
    if checkNTRUBabaiZBlock n model targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo
        logQ logXi smallBuckets logD40 bCut bMeta prec zLo zHi then true
    else if zLo ≥ zHi then false
    else
      let mid := (zLo + zHi) / 2
      checkNTRUBabaiZBisect n model targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo
        logQ logXi smallBuckets logD40 bCut bMeta prec zLo mid fuel &&
      checkNTRUBabaiZBisect n model targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo
        logQ logXi smallBuckets logD40 bCut bMeta prec (mid + 1) zHi fuel

def checkNTRUBabaiLoopZ (n zLim zStep : Nat) (model : RedCostModel)
    (targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo : Rat)
    (logQ logXi : Interval)
    (smallBuckets : List (Nat × Interval))
    (logD40 : Interval) (bCut : Nat) (bMeta : List (Nat × Nat × Interval))
    (prec z0 : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if z0 > zLim then true
    else
      let zHi := min zLim (z0 + zStep - 1)
      if checkNTRUBabaiZBisect n model targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo
          logQ logXi smallBuckets logD40 bCut bMeta prec z0 zHi 4 then
        checkNTRUBabaiLoopZ n zLim zStep model targetBits hSplitBits guessScale ampScale rotBitsHi
          logSqrt2PiSigLo logQ logXi smallBuckets logD40 bCut bMeta prec (zHi + 1) rem
      else false

/-- **Kernel-Certified Unbounded Homogeneous NTRU Babai Nearest-Plane (`η = 1`) Hybrid Checker
(`∀ ζ ≤ n`, including Pure Guessing `ζ = n` AND `0 ≤ ζ < n`, `∀ β ≥ 2`,
`∀ d ∈ [max (n - ζ) β, 2n - ζ]`, ALL 31 `RedCostModel`s, `decide +kernel`-ready)**:
Certifies the exact multi-coordinate Babai Nearest-Plane survival product
`∏_{j < d} erf(‖b*_j‖ / (2√2 σ_e))` (NO Kannan `τ`) with zero `bddSucceeds` assumption.
Supports classical plain (`guessScale = 1, ampScale = 1`), classical Odlyzko/MITM hybrid
(`guessScale = 1/2, ampScale = 1`), and quantum Grover hybrid (`guessScale = 1/2, ampScale = 1/2`),
with optional circulant rotational speedup (`useRingRot = true`).
At `ζ = 0`, also covers pure homogeneous NTRU BDD with Babai Nearest-Plane (`η = 1`). -/
def certifyBabaiHybridUnbounded (rawParams : NTRUParams) (model : RedCostModel)
    (targetBits hSplitBits : Rat) (guessScale : Rat := 1)
    (useRingRot : Bool := false) (zStep : Nat := 16)
    (blockStep : Nat := 16) (prec : Nat := 16) (ampScale : Rat := 1) : Bool :=
  if hSplitBits ≤ 0 || guessScale ≤ 0 || ampScale < 0 then false
  else if targetBits ≤ 0 then true
  else
    let p := rawParams.normalize prec
    if p.n < 2 then false
    else
      let pre := precompute rawParams prec
      let rotDim : Nat := if p.ntruType == .matrix then 1 else p.n
      let rotRawHi : Rat :=
        if useRingRot && decide (1 < rotDim) then
          max 0 (Interval.log2 (Interval.ofNat rotDim) prec).hi
        else 0
      let rotBitsHi : Rat := PrimalHybrid.rotScaleOf ampScale * rotRawHi
      let pureGuessLo : Rat := max 0 (guessScale * (p.n : Rat) * hSplitBits - rotBitsHi)
      if !(targetBits ≤ pureGuessLo) then false
      else
        let logSqrt2PiSigLo : Rat :=
          (Interval.add
            (Interval.scaleNonneg (1 / 2) (Interval.add Interval.ln2 (Interval.log Interval.pi prec)))
            pre.logSigmaE).lo
        let zCutNat : Nat :=
          (Interval.ratCeil (max 0 ((targetBits + rotBitsHi) / (guessScale * hSplitBits)))).toNat
        let zLim : Nat := min (p.n - 1) zCutNat
        let cutoffOk : Bool :=
          zLim == p.n - 1 ||
          decide (targetBits ≤ max 0 (guessScale * ((zLim + 1 : Nat) : Rat) * hSplitBits - rotBitsHi))
        if !cutoffOk then false
        else
          let bStep := max 1 blockStep
          let bCut := PrimalHybrid.bddEffectiveCutoffAllModels model targetBits bStep prec
          let smallBuckets : List (Nat × Interval) :=
            ([2, 5, 10, 15, 20, 25, 28] : List Nat).map fun bRep => (bRep, logDeltaInterval bRep prec)
          let logD40 := logDeltaInterval 40 prec
          let numB := if bCut ≤ 41 then 0 else (bCut - 41 + bStep - 1) / bStep
          let bMeta := PrimalHybrid.bddBuildBMetaAllModels bCut bStep prec 41 numB
          let zSt := max 1 zStep
          let numZ := (zLim + 1 + zSt - 1) / zSt
          checkNTRUBabaiLoopZ p.n zLim zSt model targetBits hSplitBits guessScale ampScale rotBitsHi
            logSqrt2PiSigLo pre.logQ pre.logXi smallBuckets logD40 bCut bMeta prec 0 numZ

/-! #### Kernel-Certified NTRU MITM & Secret-Support Checker (`certifyMITMAndSupportUnbounded`) -/

/-- **Kernel-Certified NTRU Secret-Support & MITM/Rep-0 Lower-Bound Checker (`decide +kernel`-ready)**:
Wraps `Guess.certifySupportLowerBound` (full support `log₂ |S|`) together with
`Guess.certifyMITMAndRep0LowerBound` (`quantumCert = false`) or
`Guess.certifyQuantumMITMAndRep0LowerBound` (`quantumCert = true`) on
`(rawParams.normalize prec).toLWEParams`.
For non-matrix NTRU (`.circulant` / `.fixed`), accounts for cyclic rotation speedup by checking
against `targetBits + (if quantumCert then 1/2 else 1) * log₂(n)`! -/
def certifyMITMAndSupportUnbounded (rawParams : NTRUParams) (targetBits : Rat)
    (quantumCert : Bool := false) (prec : Nat := 16) : Bool :=
  let lwe := (rawParams.normalize prec).toLWEParams
  if lwe.n == 0 then false
  else
    let rotShift : Rat :=
      if rawParams.ntruType == .matrix then 0
      else
        let rotHi := (Interval.log2 (Interval.ofNat lwe.n) prec).hi
        if quantumCert then rotHi / 2 else rotHi
    let effTarget : Rat := targetBits + rotShift
    Guess.certifySupportLowerBound lwe effTarget false prec &&
      if quantumCert then
        Guess.certifyQuantumMITMAndRep0LowerBound lwe effTarget prec
      else
        Guess.certifyMITMAndRep0LowerBound lwe effTarget prec

end FormalProof4FHE.LWE.Estimator.NTRU
