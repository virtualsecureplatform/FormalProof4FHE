/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.PrimalUSVP
public import FormalProof4FHE.LWE.Estimator.PrimalHybrid
public import FormalProof4FHE.LWE.Estimator.Dual
public import FormalProof4FHE.LWE.Estimator.DualProvable
public import FormalProof4FHE.LWE.Estimator.CodedBKW
public import FormalProof4FHE.LWE.Estimator.AroraGB
public import FormalProof4FHE.LWE.Estimator.Guess
public import FormalProof4FHE.LWE.Estimator.Simulator
public import FormalProof4FHE.LWE.Estimator.TwoStep
public import FormalProof4FHE.LWE.Estimator.LWR
public import FormalProof4FHE.LWE.Estimator.NTRU
public import FormalProof4FHE.LWE.Estimator.SIS
public import FormalProof4FHE.LWE.Estimator.LPN

@[expose] public section

/-!
# Top-Level Verified LWE Security Estimator (`LWE.estimate` and `LWE.estimate.rough`)

Pure `Std`-only unified entry point combining all LWE attacks in `lattice-estimator`:
- `estimateRough`: GSA + `ADPS16` (`usvp`, `dual_hybrid` via MATZOV, and conditional `arora-gb`)
- `estimateFull`: default GSA + `MATZOV` (`usvp`, `bdd`, `bdd_hybrid`, `bdd_mitm_hybrid`,
  `dual`, `dual_hybrid` via MATZOV, `bkw`, `arora-gb`)
- `certifySecurity`: decidable certificate check verifying that the certified lower bound
  of the estimator meets a target bit-security level `λ`.
-/

namespace FormalProof4FHE.LWE.Estimator

/-- Unified attack summary entry for reporting and cross-attack minimization. -/
structure AttackSummary where
  name : String
  found : Bool
  ropLog2 : Interval
  memLog2 : Option Interval := none
  certifiedLowerBoundLog2 : Option Rat := none
  details : String
  deriving Repr

/-- Full report from `estimateRough` or `estimateFull`. -/
structure EstimateReport where
  params : LWEParams
  mode : String
  costModel : RedCostModel
  attacks : List AttackSummary
  deriving Repr

namespace EstimateReport

/-- Minimum attack cost (`ropLog2.mid`) across all finite attacks found. -/
def minRopLog2 (r : EstimateReport) : Option Interval :=
  let founds := r.attacks.filter (·.found)
  founds.foldl (fun acc a =>
    match acc with
    | none => some a.ropLog2
    | some best => if a.ropLog2.mid < best.mid then some a.ropLog2 else some best) none

/-- Format an `AttackSummary` in `lattice-estimator`-compatible style with certified interval. -/
def formatSummary (a : AttackSummary) : String :=
  if !a.found then
    s!"{a.name}: rop: ≈2^inf"
  else
    let midStr := Interval.formatRat a.ropLog2.mid 1
    let loStr := Interval.formatRat a.ropLog2.lo 2
    let hiStr := Interval.formatRat a.ropLog2.hi 2
    let certStr := match a.certifiedLowerBoundLog2 with
      | some lb => s!", cert_lb: ≥2^{Interval.formatRat lb 2}"
      | none => ""
    s!"{a.name} :: rop: ≈2^{midStr} [2^{loStr}, 2^{hiStr}]{certStr}, {a.details}"

end EstimateReport

def summarizeUSVP (r : PrimalUSVP.USVPResult) : AttackSummary :=
  { name := "usvp"
  , found := r.found
  , ropLog2 := r.ropLog2
  , certifiedLowerBoundLog2 := some r.lowerBoundLog2
  , details := s!"δ: {Interval.formatRat r.delta.mid 6}, β: {r.beta}, d: {r.d}" }

def summarizeHybrid (r : PrimalHybrid.HybridResult) : AttackSummary :=
  { name := r.tag
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := if r.memLog2.hi > 0 then some r.memLog2 else none
  , details :=
      if r.tag == "bdd" then
        s!"red: ≈2^{Interval.formatRat r.redLog2.mid 1}, svp: ≈2^{Interval.formatRat r.svpLog2.mid 1}, β: {r.beta}, η: {r.eta}, d: {r.d}"
      else
        s!"red: ≈2^{Interval.formatRat r.redLog2.mid 1}, svp: ≈2^{Interval.formatRat r.svpLog2.mid 1}, β: {r.beta}, η: {r.eta}, ζ: {r.zeta}, |S|: ≈2^{Interval.formatRat r.searchSpaceLog2.mid 1}, d: {r.d}" }

def summarizeDual (r : Dual.DualResult) : AttackSummary :=
  { name := "dual"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, m: {r.m}, β: {r.beta}, d: {r.d}" }

def summarizeMatzov (r : Dual.MatzovResult)
    (diagOpt : Option DualProvable.DualSieveDiagnostic := none) : AttackSummary :=
  let dpStr := match diagOpt with
    | none => ""
    | some d => s!", dp23: {d.regime.label}"
  let memEst :=
    if r.memLog2.hi > 0 then r.memLog2
    else
      let sieveMem := Interval.point ((2075 / 10000 : Rat) * (r.betaSieve : Rat))
      RedCostModel.log2Add r.log2N sieveMem
  { name := "dual_hybrid"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some memEst
  , details := s!"red: ≈2^{Interval.formatRat r.redLog2.mid 1}, guess: ≈2^{Interval.formatRat r.guessLog2.mid 1}, mem: ≈2^{Interval.formatRat memEst.mid 1}, β: {r.beta}, p: {r.pFft}, ζ: {r.zeta}, t: {r.t}, β': {r.betaSieve}, N: ≈2^{Interval.formatRat r.log2N.mid 1}, m: {r.m}{dpStr}" }

def summarizeRotDual (r : Dual.RotDualResult) : AttackSummary :=
  { name := "rot_dual_hybrid"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"base: ≈2^{Interval.formatRat r.baseRopLog2.mid 1}, gain: {Interval.formatRat r.gainBits.mid 2}b, β: {r.beta}, n_lat: {r.nLat}, n_enu: {r.nEnu}, R: {r.trialsR}, η_plain: {Interval.formatRat r.etaPlain.mid 3}, η_rot: {Interval.formatRat r.etaRot.mid 3}" }

def summarizeMay21 (r : Guess.GuessResult) : AttackSummary :=
  { name := "may21_mitm"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, ε: {r.k}" }

def summarizeMay21Rep1 (r : Guess.MayRep1Result) : AttackSummary :=
  { name := "may21_rep1"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"T_list: ≈2^{Interval.formatRat r.listLog2.mid 1}, T_guess: ≈2^{Interval.formatRat r.guessLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, depth: {r.depth}, r1: {r.r1}, ε: ({r.eps1},{r.eps2},{r.eps3})" }

def summarizeTwoStep (r : TwoStep.TwoStepResult) : AttackSummary :=
  let jStr := if r.jumpOpt > 1 then s!", J: {r.jumpOpt}" else ""
  { name := "two_step_bdd"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"red: ≈2^{Interval.formatRat r.redLog2.mid 1}, sieve: ≈2^{Interval.formatRat r.sieveLog2.mid 1}, β_stop: {r.betaStop}, d_svp: {r.dSvpExp}, d: {r.dOpt}{jStr}, p: {Interval.formatRat r.successProb.mid 3}" }

def summarizeTwoStepLB (r : TwoStep.TwoStepLBResult) : AttackSummary :=
  { name := if r.useD4f then "two_step_lb_d4f" else "two_step_lb"
  , found := r.found
  , ropLog2 := r.ropLog2
  , certifiedLowerBoundLog2 := some r.ropLog2.lo
  , details := s!"β: {r.betaOpt}, d_svp: {r.dSvp}, d: {r.dOpt}, m: {r.mOpt}, d4f: {r.useD4f}" }

def summarizeProvableDualFFT (r : DualProvable.ProvableDualFFTResult) : AttackSummary :=
  { name := "dual_provable_fft"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"bkz: ≈2^{Interval.formatRat r.bkzLog2.mid 1}, N: ≈2^{Interval.formatRat r.sampleLog2.mid 1}, 1/Δ: ≈2^{Interval.formatRat r.mcmcLog2.mid 1}, fft_guess: ≈2^{Interval.formatRat r.fftGuessLog2.mid 1}, m: {r.m}, n_guess: {r.nGuess}, n_fft: {r.nFft}, n_dual: {r.nDual}, β: {r.beta}, p: {r.pMod}, s: {Interval.formatRat r.sInterval.mid 4}, p_succ: {Interval.formatRat r.pSuccess.mid 4}" }

def summarizePrimalMeetLWE (r : PrimalHybrid.PrimalMeetLWEResult)
    (tagName : String := "primal_meet_lwe") : AttackSummary :=
  let rotStr := if r.rotationsR > 1 then s!", R_rot: {r.rotationsR}" else ""
  { name := tagName
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"red: ≈2^{Interval.formatRat r.redLog2.mid 1}, meet: ≈2^{Interval.formatRat r.meetLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, β: {r.beta}, d_guess: {r.dGuess}, w: ({r.w0},{r.w1},{r.w2}), r1: {r.r1}, d: {r.dLat}{rotStr}" }

def summarizeFHEHybridDual (r : Dual.FHEHybridDualResult)
    (tagName : String := "dual_mitm_fhe") : AttackSummary :=
  let rotStr := if r.rotationsR > 1 then s!", R_rot: {r.rotationsR}" else ""
  { name := tagName
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"bkz: ≈2^{Interval.formatRat r.bkzLog2.mid 1}, mitm: ≈2^{Interval.formatRat r.mitmLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, prob: 2^{Interval.formatRat r.probLog2.mid 1}, β: {r.beta}, r: {r.rGuess}, m: {r.mDual}, ŵ: {r.wHat}, M: {r.shortVecsM}, indep: {r.independentVectors}{rotStr}" }

def summarizeDualMSLSC (r : Dual.DualMSLSCResult) (tagName : String := "dual_ms_lsc") : AttackSummary :=
  let rotStr :=
    if r.rotVecFactor > 1 then
      s!", rot_vecs: ×{r.rotVecFactor}, rot_gain: {Interval.formatRat r.rotGainBits.mid 2}b"
    else ""
  let memStr :=
    if r.memLog2.hi > 0 then s!", mem: ≈2^{Interval.formatRat r.memLog2.mid 1}" else ""
  { name := tagName
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := if r.memLog2.hi > 0 then some r.memLog2 else none
  , details := s!"sample: ≈2^{Interval.formatRat r.sampleLog2.mid 1}, R·dec: ≈2^{Interval.formatRat r.decLog2.mid 1}, R·fft: ≈2^{Interval.formatRat r.fftLog2.mid 1}{memStr}, β: {r.betaBkz}, β': {r.betaSieve}, m: {r.m}, n_enu: {r.nEnu}, n_fft: {r.nFft}, k_fft: {r.kFft}, p: {r.pMod}, log2R: {Interval.formatRat r.log2R.mid 2}{rotStr}" }

def summarizeBKWSieve (r : CodedBKW.BKWSieveResult) : AttackSummary :=
  { name := "bkw_sieve"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, m: ≈2^{Interval.formatRat r.mLog2.mid 1}, b: {r.b}, t₁: {r.t1}, t_s: {r.tSieve}, n_s: {r.nSieve}, n_test: {r.nTest}, ρ: {Interval.formatRat r.rhoFactor.mid 2}" }

def summarizeTwoStepEnhancedHybrid (r : TwoStep.TwoStepEnhancedHybridResult) : AttackSummary :=
  { name := "two_step_egv"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"red: ≈2^{Interval.formatRat r.redLog2.mid 1}, online: ≈2^{Interval.formatRat r.sieveLog2.mid 1}, β_stop: {r.betaStop}, d_svp: {r.dSvp}, ζ: {r.zeta}, hw: {r.hw}, |S|: ≈2^{Interval.formatRat r.log2SearchSpace.mid 1}, B_rot: {r.ringBound}, J: {r.jumpOpt}, d: {r.dOpt}" }

/-- Evaluate **Galois-Symmetry Module Reduction (`ePrint 2026/1805`, Theorems 1, 3, 4)**:
Reduces a `G`-stable module of rank `n` fixed by `|G| = g > 1` automorphisms to dimension
`n / g` over the fixed subfield `K^G` (evaluating both lossless unramified HSVP and
ramified factor-`d` SVP)! -/
def summarizeGaloisModule (rawParams : LWEParams) (g : Nat)
    (model : RedCostModel := .MATZOV) (prec : Nat := defaultPrec) : AttackSummary :=
  let red := Simulator.galoisModuleReduce rawParams g prec
  if !red.applicable then
    { name := "galois_module", found := false, ropLog2 := Interval.point 0,
      details := s!"not applicable (|G|={g}, d={rawParams.ringDegree})" }
  else
    let uUnram := PrimalUSVP.estimate red.reducedParamsUnramified model none prec
    let uRam := PrimalUSVP.estimate red.reducedParamsRamified model none prec
    if !uUnram.found then
      { name := "galois_module", found := false, ropLog2 := Interval.point 0,
        details := s!"|G|={g}, dim {red.fullDim}→{red.reducedDim}, no reduced uSVP" }
    else
      let ramStr := if uRam.found then s!", ramified_SVP: ≈2^{Interval.formatRat uRam.ropLog2.mid 1} (β={uRam.beta})" else ""
      { name := "galois_module"
      , found := true
      , ropLog2 := uUnram.ropLog2
      , details := s!"|G|: {g}, dim: {red.fullDim}→{red.reducedDim}, deg: {red.fullRingDegree}→{red.reducedRingDegree}, unram_HSVP_β: {uUnram.beta}{ramStr}" }

/-- Evaluate **Subfield Lattice Attack (`Albrecht–Bai–Ducas CRYPTO 2016`, `ePrint 2016/127`)**
on overstretched ring moduli `q`. -/
def summarizeSubfieldAttack (rawParams : LWEParams)
    (model : RedCostModel := .MATZOV) (prec : Nat := defaultPrec) : AttackSummary :=
  let r := Simulator.estimateSubfieldAttack rawParams model prec
  if !r.found then
    { name := "subfield_ntru"
    , found := false
    , ropLog2 := Interval.point 0
    , details := s!"immune (need log₂ q > {Interval.formatRat r.log2QThreshold.mid 1}b)" }
  else
    { name := "subfield_ntru"
    , found := true
    , ropLog2 := r.ropLog2
    , details := s!"r=[K:L]: {r.subfieldRelDeg}, sub_dim: {r.subfieldDim}, β: {r.beta}, overstretched_thresh: {Interval.formatRat r.log2QThreshold.mid 1}b" }

/-- Summarize **Wang–Xia–Gu (`ePrint 2025/586`) Restricted-SVP (`restricted_svp`)**. -/
def summarizeRestrictedSVP (r : PrimalHybrid.RestrictedSVPResult) : AttackSummary :=
  { name := "restricted_svp"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"bkz: ≈2^{Interval.formatRat r.bkzLog2.mid 1}, sieve+lift: ≈2^{Interval.formatRat r.sieveLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, β: {r.beta}, κ: {r.sieveDim}, γ: {Interval.formatRat r.gamma.mid 3}, δ_opt: {Interval.formatRat r.rescalingDelta.mid 2}, log₂P_∞: {Interval.formatRat r.linfFilterLog2.mid 1}, d: {r.d}" }

/-- Summarize **Karenin et al. (`ePrint 2025/1002`) "Cool + Cruel = Dual" (`cool_cruel`)**. -/
def summarizeCoolCruel (r : Dual.CoolCruelResult) : AttackSummary :=
  { name := "cool_cruel"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"bkz: ≈2^{Interval.formatRat r.bkzLog2.mid 1}, score: ≈2^{Interval.formatRat r.scoreLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, β: {r.beta}, n_cruel: {r.nCruel}, n_cool: {r.nCool}, w_u: {r.wCruel}, M_cc: ≈2^{Interval.formatRat r.mScoreLog2.mid 1}, p_hw: ≈2^{Interval.formatRat r.probLog2.mid 1}" }

/-- Summarize **Kim (`ePrint 2026/3208`, Thm 1) Quasi-Polynomial Quantum Smooth-Cyclotomic RLWE**. -/
def summarizeSmoothQRLWE (r : Simulator.SmoothQRLWEResult) : AttackSummary :=
  if !r.found then
    { name := "smooth_qrlwe"
    , found := false
    , ropLog2 := Interval.point 0
    , details := s!"immune (M={r.conductorM}, b={r.smoothnessB}, H={r.errorBoundH}, need log₂ q ≥ {Interval.formatRat r.log2QThreshold.mid 1}b)" }
  else
    { name := "smooth_qrlwe"
    , found := true
    , ropLog2 := r.ropLog2
    , details := s!"M: {r.conductorM}, b=P⁺(φ(M)): {r.smoothnessB}, H: {r.errorBoundH}, S_M: {Interval.formatRat r.sParam.mid 2}, thresh: {Interval.formatRat r.log2QThreshold.mid 1}b, p_succ≥{Interval.formatRat r.successProbLower.mid 4} (exp(O(S_M²)) quasi-poly)" }

/-- Summarize **Bernstein (`2023/1892`) + Karenin–Kirshanova–May–Nowakowski (ASIACRYPT 2025 `2025/1910`)
Batch-CVP Randomized Slicer Primal Hybrid (`slicer_hybrid`)**. -/
def summarizeSlicerHybrid (r : PrimalHybrid.SlicerHybridResult) : AttackSummary :=
  { name := "slicer_hybrid"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"offline: ≈2^{Interval.formatRat r.bkzLog2.mid 1}, slicer: ≈2^{Interval.formatRat r.slicerLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, β: {r.beta}, κ: {r.sieveDim}, ζ: {r.zeta}, H(xs): {Interval.formatRat r.shannonH.mid 3}, K_asymp: {Interval.formatRat r.asymptoticK.mid 4}, d: {r.d}" }

/-- Summarize **Li & Zheng (`ePrint 2026/1048`, Thms 1 & 3) Covariance-Based Dual Score Analysis (`dual_cov`)**. -/
def formatDualCovAnalysis (c : DualProvable.DualCovAnalysis) : String :=
  if !c.found then "dual_cov :: not available (dual baseline failed)"
  else
    s!"dual_cov :: kind: {c.attackKind}, |W|: ≈2^{Interval.formatRat c.log2W.mid 1}, β_sieve: {c.betaSieve}, log₂ρ: {Interval.formatRat c.log2Rho.mid 2}, V_indep: ≈2^{Interval.formatRat c.log2VarIndep.mid 1}, V_cov: ≈2^{Interval.formatRat c.log2VarCov.mid 1}, inflation: +{Interval.formatRat c.inflationLog2.mid 2}b, SNR_indep: ≈2^{Interval.formatRat c.snrIndepLog2.mid 1}, SNR_cov: ≈2^{Interval.formatRat c.snrCovLog2.mid 1}, SNR_ceil: ≈2^{Interval.formatRat c.snrCeilingLog2.mid 1}"

/-- Summarize **Agrawal–Bagchi–Kumar (`ePrint 2026/1550` Thm 1.1/5.1 & `2026/614`) Kikuchi/Spectral
Sparse-Matrix LWE Distinguisher (`spectral_lwe`)**. -/
def summarizeSpectralSparse (r : DualProvable.SpectralSparseResult) : AttackSummary :=
  if !r.found then
    { name := "spectral_lwe", found := false, ropLog2 := Interval.point 0, details := r.reason }
  else
    { name := "spectral_lwe"
    , found := true
    , ropLog2 := r.ropLog2
    , details := s!"k: {r.matrixSparsityK}, ℓ: {r.kikuchiL}, m_req: ≈2^{Interval.formatRat r.samplesLog2.mid 1}, B: {r.secretBoundB}, D: {r.errorBoundD}, log₂q_min: {Interval.formatRat r.log2QMin.mid 1}b ({r.reason})" }

/-- **Multi-Target / Batch-LWE Amortization (`--targets T`)**:
When `T > 1` LWE/RLWE instances share the same public matrix `A` (e.g., multi-user ML-KEM or
FHE bootstrapping/key-switching keys), offline lattice preprocessing `T_bkz` is paid ONCE across
all `T` targets, yielding per-target amortized cost `log₂(2^{T_bkz}/T + 2^{T_online})`. -/
def summarizeMultiTargetAmortized (T : Nat)
    (matzov : Dual.MatzovResult) (msLsc : Dual.DualMSLSCResult)
    (slicer : PrimalHybrid.SlicerHybridResult) (prec : Nat := defaultPrec) : Option AttackSummary :=
  if T ≤ 1 then none
  else
    let log2T := Interval.log2 (Interval.ofNat T) prec
    let cands : List (String × Interval × Interval × Interval) :=
      (if matzov.found then
        let off := Interval.sub matzov.redLog2 log2T
        let tot := RedCostModel.log2Add off matzov.guessLog2 prec
        [("dual_hybrid", tot, matzov.ropLog2, matzov.memLog2)]
      else []) ++
      (if msLsc.found then
        let off := Interval.sub msLsc.sampleLog2 log2T
        let onl := RedCostModel.log2Add msLsc.decLog2 msLsc.fftLog2 prec
        let tot := RedCostModel.log2Add off onl prec
        [("dual_ms_lsc", tot, msLsc.ropLog2, msLsc.memLog2)]
      else []) ++
      (if slicer.found then
        let off := Interval.sub slicer.bkzLog2 log2T
        let tot := RedCostModel.log2Add off slicer.slicerLog2 prec
        [("slicer_hybrid", tot, slicer.ropLog2, slicer.memLog2)]
      else [])
    let bestOpt := cands.foldl (fun acc cand@(_, tot, _, _) =>
      match acc with
      | none => some cand
      | some (_, bTot, _, _) => if tot.mid < bTot.mid then some cand else acc) none
    match bestOpt with
    | none => none
    | some (src, tot, baseRop, mem) =>
      let gain := Interval.sub baseRop tot
      some
        { name := "multi_target_amortized"
        , found := true
        , ropLog2 := tot
        , memLog2 := some mem
        , details := s!"T: {T} (≈2^{Interval.formatRat log2T.mid 1}), base({src}): ≈2^{Interval.formatRat baseRop.mid 1}, amortized_gain: -{Interval.formatRat (max 0 gain.mid) 1}b/target, mem: ≈2^{Interval.formatRat mem.mid 1}" }

def summarizeProvableDualLaMS (r : DualProvable.ProvableDualLaMSResult) : AttackSummary :=
  { name := "dual_provable_lams"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"bkz: ≈2^{Interval.formatRat r.bkzLog2.mid 1}, N: ≈2^{Interval.formatRat r.sampleLog2.mid 1}, 1/Δ: ≈2^{Interval.formatRat r.mcmcLog2.mid 1}, guess: ≈2^{Interval.formatRat r.guessLog2.mid 1}, m: {r.m}, n_guess: {r.nGuess}, β: {r.beta}, p: {r.pMod}, ℓ: {r.layers}, s: {Interval.formatRat r.sInterval.mid 4}" }

/-- Evaluate Module-BKZ (`ePrint 2025/1904`) on an LWE/RLWE/MLWE instance over cyclotomic
conductor `c` (`d = φ(c)`), predicting the equivalent SVP blocksize `β_eq` matching
unstructured uSVP's Q-slope and its corresponding certified cost! -/
def summarizeModuleBKZ (rawParams : LWEParams) (conductor : Nat)
    (model : RedCostModel := .MATZOV) (prec : Nat := defaultPrec) : AttackSummary :=
  let usvp := PrimalUSVP.estimate rawParams model none prec
  if !usvp.found then
    { name := "module_bkz", found := false, ropLog2 := Interval.point 0, details := "no uSVP baseline" }
  else
    let cEff := max 3 conductor
    let pred := Simulator.moduleBkzPredict cEff usvp.beta prec
    let bEqLo := max 40 (max 0 (Interval.ratFloor pred.betaEq.lo).toNat)
    let bEqHi := max bEqLo (min maxBetaGlobal (Interval.ratCeil pred.betaEq.hi).toNat)
    let costLo := (model.log2Cost bEqLo usvp.d prec).lo
    let costHi := (model.log2Cost bEqHi usvp.d prec).hi
    let tag := if pred.isPowerOfTwo then "pow2 (no speedup)" else "non-pow2 (speedup)"
    { name := "module_bkz"
    , found := true
    , ropLog2 := ⟨costLo, max costLo costHi⟩
    , details := s!"c: {cEff}, d: {pred.degree}, t2: {Interval.formatRat pred.discriminantGapT2.mid 4}, β_unstruct: {usvp.beta}, β_eq: [{Interval.formatRat pred.betaEq.lo 1}, {Interval.formatRat pred.betaEq.hi 1}], Δβ: {Interval.formatRat pred.deltaBeta.mid 1}, {tag}" }

def summarizeProvableDual (r : DualProvable.ProvableDualResult) : AttackSummary :=
  { name := r.tag
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"bkz: ≈2^{Interval.formatRat r.bkzLog2.mid 1}, N: ≈2^{Interval.formatRat r.sampleLog2.mid 1}, 1/Δ: ≈2^{Interval.formatRat r.mcmcLog2.mid 1}, guess: ≈2^{Interval.formatRat r.guessLog2.mid 1}, m: {r.m}, n_guess: {r.nGuess}, n_dual: {r.nDual}, β: {r.beta}, s: {Interval.formatRat r.sInterval.mid 4}, p_ms: {r.guessMod}" }

def formatDualSieveDiagnostic (d : DualProvable.DualSieveDiagnostic) : String :=
  let snrStr := match d.scoreStats.snrLog2 with
    | none => "N/A (non-positive score)"
    | some s => s!"≈2^{Interval.formatRat s.mid 2}"
  s!"dual_sieve_check :: regime: {d.regime.label}, r_p: {Interval.formatRat d.rpNormalized.mid 4}, r_p·r_sat: {Interval.formatRat d.rpTimesRsat.mid 4} (limit e/2≈{Interval.formatRat d.eOverTwo.mid 4}), ξ(k/2, R_p·R_d): [{Interval.formatRat d.scoreStats.meanPerVec.lo 6}, {Interval.formatRat d.scoreStats.meanPerVec.hi 6}], var/N: {Interval.formatRat d.scoreStats.varPerVec.mid 4}, SNR: {snrStr}, k: {d.sieveDim}, m: {d.mUsed}"

def summarizeBKW (r : CodedBKW.BKWResult) : AttackSummary :=
  { name := "bkw"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"m: ≈2^{Interval.formatRat r.mLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, b: {r.b}, t1: {r.t1}, t2: {r.t2}, ℓ: {r.ell}, #cod: {r.ncod}, #top: {r.ntop}, #test: {r.ntest}" }

def summarizeGB (r : AroraGB.GBResult) : AttackSummary :=
  { name := "arora-gb"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"m: ≈2^{Interval.formatRat r.mLog2.mid 1}, dreg: {r.dreg}, t: {r.t}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}" }

def summarizeProbUSVP (r : PrimalUSVP.ProbUSVPResult) : AttackSummary :=
  { name := "prob_usvp"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"base: ≈2^{Interval.formatRat r.baseCostLog2.mid 1}, p: {Interval.formatRat r.successProb 4}, β: {r.beta} (det: {r.betaDet}, β_99: {r.beta99}), d: {r.d}, gain: {Interval.formatRat r.gainBits 2}b [PV21 2020/1308]" }

def summarizeNTRUFatigue (r : Simulator.NTRUFatigueResult) : AttackSummary :=
  { name := "ntru_fatigue"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details :=
      let regime := if r.belowFatigue then "below fatigue (SKR regime)" else "OVERSTRETCHED (DSD-PT regime)"
      if r.found then
        s!"{regime}, β_DSD: {r.betaDSD}, k*: {r.intersectK}, κ*: {r.kappa}, dim: {2 * r.ringDim}, log₂(q_fatigue): {Interval.formatRat r.log2QFatigue.mid 1} [DvW21 2021/999]"
      else
        s!"{regime}, log₂(q_fatigue): {Interval.formatRat r.log2QFatigue.mid 1} [DvW21 2021/999]" }

def summarizeCFRAlgebraic (r : AroraGB.CFRAlgebraicResult) : AttackSummary :=
  { name := "cfr_algebraic"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details :=
      if r.found then
        s!"d: {r.errorSupportD}, m_req: ≈2^{Interval.formatRat r.mReqLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, ω: {Interval.formatRat r.omega 2}, p_succ≥{Interval.formatRat r.successProbLower 4} [CFR26 arXiv:2608.29977]"
      else if r.insufficientSamples then
        s!"insufficient samples (need m≥2^{Interval.formatRat r.mReqLog2.mid 1} for d={r.errorSupportD}) [CFR26 arXiv:2608.29977]"
      else
        s!"not applicable (d={r.errorSupportD}) [CFR26 arXiv:2608.29977]" }

def summarizeQuantumBKW (r : CodedBKW.QuantumBKWResult) : AttackSummary :=
  { name := "q_bkw"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"red: ≈2^{Interval.formatRat r.redLog2.mid 1}, grover_test: ≈2^{Interval.formatRat r.testLog2.mid 1}, m: ≈2^{Interval.formatRat r.mLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, b: {r.b}, t1: {r.t1}, t2: {r.t2}, #top: {r.ntop}, #test: {r.ntest}, qram: {r.qram}" }

def summarizeKF15BKW (r : CodedBKW.KF15BKWResult) : AttackSummary :=
  { name := "kf15_bkw"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details :=
      if r.found then
        s!"m: ≈2^{Interval.formatRat r.mLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, k: {r.stepsK}, table: ≈2^{Interval.formatRat r.tableBits.mid 1}, avg_log₂(p): {Interval.formatRat r.avgLog2P.mid 2}, σ_s: {Interval.formatRat r.secretRMS.mid 2} [KF15 2015/552]"
      else if r.insufficientSamples then
        "insufficient samples for lazy modulus-switching BKW [KF15 2015/552]"
      else
        "not applicable [KF15 2015/552]" }

def summarizeBatchedGV (r : PrimalHybrid.BatchedGVResult) : AttackSummary :=
  { name := "gv_batched"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"bkz: ≈2^{Interval.formatRat r.bkzLog2.mid 1}, online: ≈2^{Interval.formatRat r.onlineLog2.mid 1}, β: {r.beta}, ζ: {r.zeta}, hw: {r.hw}, d: {r.d}, ℓ_proj: {r.projDim} (-{Interval.formatRat r.projSpeedupBits 1}b/guess), rep: ≈2^{Interval.formatRat r.repLog2.mid 1} [PV25 2025/1990]" }

def summarizeIdealRepBDD (r : Simulator.IdealRepBDDResult) : AttackSummary :=
  { name := "ideal_rep_bdd"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details :=
      let radStr := if r.bddRadiusOk then "exact-BDD OK" else s!"radius exceeded (+{Interval.formatRat r.log2DistRatio.mid 1}b)"
      s!"d: {r.ringDim}, |H|: {r.subgroupOrder}, r_min: {r.subspaceRank}, β_sub: {r.betaSub}, usvp_sub: ≈2^{Interval.formatRat r.usvpSubspaceLog2.mid 1}, {radStr} [QX26 2026/2042]" }

def summarizeKCovRLWE (r : Simulator.KCovRLWEResult) : AttackSummary :=
  { name := "kcov_rlwe"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details :=
      if r.found then
        s!"{r.regime}, p: {r.oddPrimeP}, f: {r.residueDegF}, #factors: {r.numFactors} [Bka26 2026/2638]"
      else
        s!"{r.regime} [Bka26 2026/2638]" }

def summarizeSplitSieve (r : Simulator.SplitSieveResult) : AttackSummary :=
  { name := if r.useD4f then "split_sieve_d4f" else "split_sieve"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details :=
      let d4fTag := if r.useD4f then ", d4f" else ""
      s!"β: {r.beta}, k1: {r.k1}, L: {r.sumL}, τ: {Interval.formatRat r.tauCos.mid 2}, R_t/q: {Interval.formatRat r.finalRadiusOverQ.mid 2}, ρ₂: {Interval.formatRat r.rho2Barrier.mid 2}, s: {r.linfBound}, zshape: ≈2^{Interval.formatRat r.zshapeBaseLog2.mid 1}, rand: ≈2^{Interval.formatRat r.randBaseLog2.mid 1} (-{Interval.formatRat r.gainVsRandBits.mid 1}b){d4fTag} [Ram26 2026/3399]" }

def summarizeDualEnum (r : Dual.DualEnumResult) : AttackSummary :=
  { name := "dual_enum"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"bkz: ≈2^{Interval.formatRat r.bkzLog2.mid 1}, enum: ≈2^{Interval.formatRat r.enumLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, β: {r.beta}, n1: {r.n1}, n2: {r.n2}, |B|: {r.alphabetSize}, R: ≈2^{Interval.formatRat r.samplesRLog2.mid 1} [EJK20 2020/515]" }

def summarizeWagnerSIS (r : Simulator.WagnerSISResult) : AttackSummary :=
  { name := "wagner_sis"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, list: ≈2^{Interval.formatRat r.listBits.mid 1}, r: {r.stepsR}, m_req: {r.mRequired}, s: {r.linfBound}, f=q/s: {Interval.formatRat r.factorF.mid 1} [DEL25 2025/575]" }

def summarizeModuleEnum (r : Simulator.ModuleEnumResult) : AttackSummary :=
  { name := "module_enum"
  , found := r.found
  , ropLog2 := r.ropDetLog2
  , memLog2 := some (Interval.point 0)
  , details := s!"det: ≈2^{Interval.formatRat r.ropDetLog2.mid 1}, rand: ≈2^{Interval.formatRat r.ropRandLog2.mid 1}, gen_cvp: ≈2^{Interval.formatRat r.generalCvpLog2.mid 1} (-{Interval.formatRat r.speedupBits.mid 1}b), poly-space, {r.regime} [KLS25 2025/480]" }

def summarizeDualCoding (r : Dual.DualCodingResult) : AttackSummary :=
  { name := "dual_coding"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"sample: ≈2^{Interval.formatRat r.sampleLog2.mid 1}, dec: ≈2^{Interval.formatRat r.decodeLog2.mid 1}, fft: ≈2^{Interval.formatRat r.fftLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, β: {r.betaBkz}, m: {r.mDual}, n_lat: {r.nLat}, [n_fft={r.nFft},k_fft={r.kFft}], n_enu: {r.nEnu}, R: ≈2^{Interval.formatRat r.log2R.mid 1}, µ_lsc: {Interval.formatRat r.muLsc.mid 1}, P_wrong: ≈2^{Interval.formatRat r.log2PWrong.mid 1} [CMST25 2022/1750]" }

def summarizeQRAMSieve (r : QRAMSieveTradeoffResult) : AttackSummary :=
  { name := "qram_sieve"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.classicalMemLog2
  , details := s!"β: {r.beta}, d: {r.d}, c_t: {Interval.formatRat r.timeExp 4}, s_qram: {Interval.formatRat r.qramExp 4} (QRAM≈2^{Interval.formatRat r.qramUsedLog2.mid 1}, cRAM≈2^{Interval.formatRat r.classicalMemLog2.mid 1}), T5: ≈2^{Interval.formatRat r.t5Log2.mid 1}, T3: ≈2^{Interval.formatRat r.t3Log2.mid 1}, query_LB: ≈2^{Interval.formatRat r.queryLowerLog2.mid 1}, qram_free_circ: ≈2^{Interval.formatRat r.qramFreeCircuitLog2.mid 1} ({r.regime}) [CHKLS24 2410.15565]" }

def summarizeModulePrimalSim (r : Simulator.ModulePrimalSimResult) : AttackSummary :=
  { name := "mprimal_sim"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"c: {r.conductor} (d_K={r.fieldDegree}, ρ={r.moduleRank}), β_K: {r.betaK} (β_ℚ={r.betaQ} vs CN11 β={r.betaCN11}), τ: {r.tours}, CN11: ≈2^{Interval.formatRat r.cn11BaselineLog2.mid 1}, Δ: {Interval.formatRat r.gainBits.mid 1}b, d: {r.d} [DPT25 2025/2195 §4]" }

def summarizeWang24PnJBKZ (r : Simulator.Wang24PnJBKZResult) : AttackSummary :=
  { name := "wang24_pnjbkz"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"β: {r.beta}, J: {r.jump}, tours≤{r.toursBound}, pumps: ≈2^{Interval.formatRat r.log2TotalPumps.mid 1}, gap: {Interval.formatRat r.spectralGap.mid 6}, hf_exp: {Interval.formatRat r.hfExponent.mid 2}, d: {r.d} [Wang24 2024/713]" }

def summarizeTooManyHints (r : PrimalUSVP.TooManyHintsResult) : AttackSummary :=
  { name := "too_many_hints"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details :=
      let statusStr := if r.lllBreaks then "LLL-BREAK (β=2, poly-time)" else s!"BKZ β={r.residualBeta} (need +{r.remModQ} mod-q or +{r.remPerfect} perf for LLL)"
      s!"{statusStr}, k_LLL(mod-q): {r.kLLLModQ}, k_LLL(perf): {r.kLLLPerfect}, given(mod-q/perf): {r.givenModQ}/{r.givenPerfect}, d: {r.dEff} [MN23 2023/777]" }

def summarizeSlideRLB (r : Simulator.SlideRLBResult) : AttackSummary :=
  { name := "slide_rlb"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"prev_provable: ≈2^{Interval.formatRat r.prevBestLog2.mid 1} (-{Interval.formatRat r.speedupBits.mid 1}b), d: {r.d}, c: {Interval.formatRat r.approxExpC.mid 3}, k: {r.blocksizeK}, {r.regime} [Li25 2025/244]" }

def summarizeDualHybridArb (r : Dual.DualHybridArbResult) : AttackSummary :=
  { name := "dual_hybrid_arb"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"bkz: ≈2^{Interval.formatRat r.bkzLog2.mid 1}, guess: ≈2^{Interval.formatRat r.guessLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, β: {r.beta}, r: {r.rGuess}, B: {r.truncB}, m: {r.mDual}, p_c: {Interval.formatRat r.captureProb 4}, blocks: {r.blocksAvail} [BLLWZ21 2021/152]" }

def summarizeLWRDualSinc (r : LWR.LWRDualSincResult) : AttackSummary :=
  { name := "lwr_dual_sinc"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details :=
      let signStr := if r.deltaBits.mid ≤ 0 then s!"{Interval.formatRat r.deltaBits.mid 2}b" else s!"+{Interval.formatRat r.deltaBits.mid 2}b"
      s!"gauss_approx: ≈2^{Interval.formatRat r.gaussianRopLog2.mid 1} ({signStr}), β: {r.beta}, m: {r.m}, d: {r.d}, Δ=q/p: {r.roundingFactor}, σ²_exact: {Interval.formatRat r.exactVar.mid 2} vs σ²_cont: {Interval.formatRat r.contVar.mid 2}" }

def summarizeKM21LSH (r : Guess.KM21LSHResult) : AttackSummary :=
  { name := "km21_lsh_mitm"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details :=
      let gStr := if r.gainVsMay21Bits.mid ≥ 0 then s!"-{Interval.formatRat r.gainVsMay21Bits.mid 1}b" else s!"+{Interval.formatRat (-r.gainVsMay21Bits.mid) 1}b"
      s!"list: ≈2^{Interval.formatRat r.listLog2.mid 1}, lsh_ov: +{Interval.formatRat r.lshOverheadLog2.mid 1}b, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, may21: ≈2^{Interval.formatRat r.may21RefLog2.mid 1} ({gStr}), d: {r.depth}, k: {r.kCoords}, ε₁: {r.eps1}, ε₂: {r.eps2} [KM21 2021/1255]" }

def summarizeDualMeetLWE (r : Dual.DualMeetLWEResult) : AttackSummary :=
  { name := "dual_meet_lwe"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"bkz: ≈2^{Interval.formatRat r.bkzLog2.mid 1}, mitm: ≈2^{Interval.formatRat r.mitmLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, β: {r.beta}, r: {r.rGuess}, ŵ: {r.wHat}, k: {r.kCoords}, B: {r.errBoundB}, m: {r.mDual}, log₂p: {Interval.formatRat r.probLog2.mid 2} [BLLW22 2022/1330]" }

def summarizeLSFTradeoff (r : LSFTradeoffResult) : AttackSummary :=
  { name := "lsf_tradeoff"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"kl21_floor: ≈2^{Interval.formatRat r.lsfFloorLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, β: {r.beta}, d: {r.d}, c_t: {Interval.formatRat r.timeExp 4}, c_m: {Interval.formatRat r.memExp 4}, {r.regime} [KL21 2021/785]" }

def summarizeRefinedUSVP (r : PrimalUSVP.RefinedUSVPResult) : AttackSummary :=
  { name := "refined_usvp"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"base: ≈2^{Interval.formatRat r.baseCostLog2.mid 1}, p_beta: {Interval.formatRat r.refinedProb 4} (pv21: {Interval.formatRat r.pv21Prob 4}), β: {r.beta} (det: {r.betaDet}), d: {r.d}, ℓ: {r.ellEmbed}, |R|: {r.numShortVecs}, τ: {r.tours}, κ_V: {Interval.formatRat r.normVarRatio 3} [dPT25 2025/2195]" }

def summarizeDualExactEnum (r : Dual.DualExactEnumResult) : AttackSummary :=
  { name := "dual_exact_enum"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"red: ≈2^{Interval.formatRat r.redLog2.mid 1}, dist: ≈2^{Interval.formatRat r.distLog2.mid 1}, G: ≈2^{Interval.formatRat r.exactEnumLog2.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, β: {r.beta}, k_enum: {r.kEnum}, k_fft: {r.kFft}, p: {r.pMod}, m: {r.mDual}, buckets: {r.buckets} [BM23 2023/139]" }

def summarizeQAugDual (r : Dual.QAugDualResult) : AttackSummary :=
  { name := if r.useQRACM then "qaug_dual" else "qaug_dual_noqram"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details := s!"red: ≈2^{Interval.formatRat r.redLog2.mid 1}, qdist: ≈2^{Interval.formatRat r.qDistLog2.mid 1}, G_qc: ≈2^{Interval.formatRat r.gqcLog2.mid 1}, D: ≈2^{Interval.formatRat r.log2D.mid 1}, mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, β: {r.beta}, k_enum: {r.kEnum}, k_fft: {r.kFft}, qracm: {r.useQRACM} [AS22 2022/656 + BM23]" }

def summarizeProvableDualProj (r : DualProvable.ProvableDualProjResult) : AttackSummary :=
  { name := if r.useProbOrder then "dual_provable_proj" else "dual_provable_proj_alg1"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details := s!"bkz: ≈2^{Interval.formatRat r.bkzLog2.mid 1}, samp: ≈2^{Interval.formatRat r.samplingLog2.mid 1}, eval: ≈2^{Interval.formatRat r.fftGuessLog2.mid 1}, log₂N: {Interval.formatRat r.log2N.mid 1}, log₂G: {Interval.formatRat r.log2G.mid 1}, β: {r.beta}, m: {r.m}, t_proj: {r.tProj}, n_lat: {r.nLat}, n_fft: {r.nFft}, n_enu: {r.nEmu}, s: {Interval.formatRat r.sParam 4} [QTWX26 2026/2117]" }

/-- Apply optional physical random-access memory latency penalty (`memCostExp * c_mem * β`,
e.g. `1/3` for 3D mesh or `1/2` for 2D mesh): `0` for `BGJ15_Stream` (`2024/739`) and enumeration! -/
def applyMemAccessPenalty (model : RedCostModel) (beta : Nat) (memCostExp : Rat)
    (a : AttackSummary) : AttackSummary :=
  if !a.found || memCostExp ≤ 0 then a
  else
    let pen := model.memAccessPenalty beta memCostExp
    if pen ≤ 0 then
      { a with details := a.details ++ s!", ram_access: +0.0b (streamed, α={Interval.formatRat memCostExp 2})" }
    else
      let penI := Interval.point pen
      { a with
        ropLog2 := Interval.add a.ropLog2 penI
        details := a.details ++ s!", ram_access: +{Interval.formatRat pen 1}b (α={Interval.formatRat memCostExp 2})" }

/-- Run `tours` PnJBKZ/CN11 tours in `Float` starting from profile `cur`. -/
def runPnjToursFloat (blocksF tailsF : Array Float) (beta jump : Nat) (cur : Array Float) :
    Nat → Array Float
  | 0 => cur
  | rem + 1 => runPnjToursFloat blocksF tailsF beta jump
      (Simulator.pnjBkzTourFloat cur beta jump blocksF tailsF) rem

def summarizeDFHints (r : PrimalUSVP.DFHintsResult) : AttackSummary :=
  { name := "df_hints"
  , found := r.found
  , ropLog2 := r.ropLog2
  , details :=
      if r.found then
        let status := if r.bpRecovers then "BP-RECOVERED (LLL)" else s!"β_rem={r.residualBeta} (base β={r.baseBeta})"
        s!"{status}, ineq={r.numIneq}, I={Interval.formatRat r.infoPerIneqBits 3}b, var={Interval.formatRat r.varRatio 3}, k_IT={r.kITThreshold}, k_BP={r.kBPThreshold}, rec={r.recoveredCoords}, loss=-{Interval.formatRat r.lossBits 1}b"
      else "not found" }

def summarizeGvVW17 (r : PrimalHybrid.GvVW17Result) (tag : String := "gvvw17") : AttackSummary :=
  { name := tag
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := if r.found then some r.memLog2 else none
  , details :=
      if r.found then
        s!"split={r.splitTarget}, β={r.beta}, r={r.rGuess}, d={r.dRed}, red≈2^{Interval.formatRat r.redLog2.mid 1}, search≈2^{Interval.formatRat r.searchLog2.mid 1}, exp={Interval.formatRat r.perCoordExp 3}b/coord, log2(p_NP)={Interval.formatRat r.npProbLog2 2}"
      else "not found" }

/-- Map a small-modulus (`q ≤ 16`) or sparse-error LWE instance to its corresponding
`LPN.LPNParams` instance for automatic attack-side LPN cross-estimation in `estimateTight`
and `estimateQuantum`. Returns `none` for normal large-`q` dense-error LWE instances
(zero overhead on Kyber/Frodo/TFHE). -/
def lweToLPNParams? (p : LWEParams) : Option LPN.LPNParams :=
  let mEff := p.m.getD p.n
  if !(p.q == 2 || (p.q ≤ 16 && p.xe.isBounded) || p.xe.isSparse mEff) then none
  else if p.n == 0 || p.q < 2 then none
  else
    let mVal := p.m.getD 0
    let modLPN : LPN.LPNModulus :=
      if p.q == 2 then .f2
      else if p.q == 3 || p.q == 5 || p.q == 7 || p.q == 11 || p.q == 13 then .primeField p.q
      else if p.q > 2 && (p.q &&& (p.q - 1)) == 0 then .pow2Ring (Nat.log2 p.q)
      else .generalMod p.q
    let clampTau (t : Rat) : Rat :=
      let t0 := if p.q == 2 && t > 1 / 2 then 1 - t else t
      max (1 / 100000) (min (1 / 2) t0)
    let noiseOpt : Option LPN.LPNNoiseModel :=
      match p.xe with
      | .sparseTernary pos neg =>
        let hw := pos + neg
        if hw == 0 then none
        else if mVal > 0 then some (.exactWeight (min mVal hw))
        else some (.bernoulli (clampTau ((hw : Rat) / (max 1 p.n : Rat))))
      | .sparseBinomial _ hw =>
        if hw == 0 then none
        else if mVal > 0 then some (.exactWeight (min mVal hw))
        else some (.bernoulli (clampTau ((hw : Rat) / (max 1 p.n : Rat))))
      | .blockBinary k _ | .blockTernary k _ =>
        if k == 0 then none
        else if mVal > 0 then some (.regularWeight (min mVal k))
        else some (.bernoulli (clampTau ((k : Rat) / (max 1 p.n : Rat))))
      | .uniform a b =>
        let sz := if b ≥ a then (b - a + 1).toNat else 1
        if sz ≤ 1 then none
        else
          let tauRaw : Rat := ((sz - 1 : Nat) : Rat) / (sz : Rat)
          some (.bernoulli (clampTau tauRaw))
      | .centeredBinomial η =>
        if η == 0 then none
        else
          let p0 : Rat := ((choose (2 * η) η : Nat) : Rat) / ((4 ^ η : Nat) : Rat)
          some (.bernoulli (clampTau (1 - p0)))
      | .tUniform b =>
        let p0 : Rat := 1 / ((2 ^ (b + 1) : Nat) : Rat)
        some (.bernoulli (clampTau (1 - p0)))
      | .discreteGaussian s _ =>
        if s ≤ 0 then none
        else
          let denom : Nat := max 2 (Interval.ratCeil (3 * s)).toNat
          some (.bernoulli (clampTau (1 - 1 / (denom : Rat))))
      | .discreteGaussianAlpha α q _ =>
        let s := α * (q : Rat)
        if s ≤ 0 then none
        else
          let denom : Nat := max 2 (Interval.ratCeil (3 * s)).toNat
          some (.bernoulli (clampTau (1 - 1 / (denom : Rat))))
    match noiseOpt with
    | none => none
    | some noise =>
      some { n := p.n, m := mVal, modulus := modLPN, noise := noise, form := .primal, tag := p.tag }

/-- Evaluate attack-side LPN cross-estimation (`lpn_isd` / `lpn_pooled_gauss` / `lpn_sd2` /
`lpn_bkw` / `ring_halving`, classical or quantum) on small-`q` or sparse-error LWE instances. -/
def summarizeLPNCross (rawParams : LWEParams) (quantum : Bool := false)
    (prec : Nat := defaultPrec) : Option AttackSummary :=
  match lweToLPNParams? rawParams with
  | none => none
  | some lpnP =>
    let attacks : List LPN.LPNAttackResult :=
      if quantum then
        [ LPN.estimateQuantumPrange lpnP prec
        , LPN.estimateQuantumWalkISD lpnP prec
        , LPN.estimateQuantumBKW lpnP prec
        , LPN.estimateQuantumSD2 lpnP prec ] ++
        (if lpnP.modulus.isRing then [LPN.estimateRingHalving lpnP true prec] else [])
      else
        [ LPN.estimatePooledGauss lpnP prec
        , LPN.estimatePrange lpnP prec
        , LPN.estimateSternDumer lpnP prec
        , LPN.estimateBJMM lpnP prec
        , LPN.estimateLPNBKW lpnP prec
        , LPN.estimateSD2 lpnP prec ] ++
        (if lpnP.isRegular then [LPN.estimateRegularISD lpnP prec] else []) ++
        (if lpnP.modulus.isRing then [LPN.estimateRingHalving lpnP false prec] else [])
    let bestOpt : Option LPN.LPNAttackResult :=
      attacks.foldl (fun acc a =>
        if !a.found then acc
        else match acc with
          | none => some a
          | some cur => if a.ropLog2.mid < cur.ropLog2.mid then some a else acc) none
    match bestOpt with
    | none => none
    | some bestA =>
      let qTag := if quantum then "quantum " else ""
      some
        { name := "lpn_cross"
        , found := true
        , ropLog2 := bestA.ropLog2
        , memLog2 := bestA.memLog2
        , details := s!"{qTag}best={bestA.name} ({lpnP.modulus.name}, {lpnP.noise.name}), {bestA.details}" }

def summarizeMultiCiphertext (r : PrimalHybrid.MultiCiphertextResult) : AttackSummary :=
  { name := "multi_ct"
  , found := r.found
  , ropLog2 := r.multiRopLog2
  , details :=
      s!"winner={r.winnerMethod}, T=2^{Interval.formatRat r.log2Targets 1}, single=2^{Interval.formatRat r.singleRopLog2.mid 1} (Δ=-{Interval.formatRat r.degradationBits 1}b), primal_1ofT=2^{Interval.formatRat r.primalMultiLog2.mid 1}, dual_cvpp_T=2^{Interval.formatRat r.dualMultiLog2.mid 1}, β={r.betaMulti} (single={r.betaSingle}), √γ={Interval.formatRat r.normScale 3}, rate={Interval.formatRat r.tailRatePerCoord 4}/coord [B22 2022/1580 + LW21 2021/557]" }

def summarizeSteinerGB (r : AroraGB.SteinerGBResult) : AttackSummary :=
  { name := "arora_steiner"
  , found := r.found
  , ropLog2 := r.ropLog2
  , memLog2 := some r.memLog2
  , details :=
      s!"macaulay_uncond: ≈2^{Interval.formatRat r.macaulayRopLog2.mid 1} (sd≤{r.sdMacaulay}), mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, k_guess: {r.kGuess}, d_reg: {r.dreg}, D_E: {r.errorDegD}, D_S: {r.secretDegD}, field_eq_gain: -{Interval.formatRat r.fieldEqGainBits 1}b [Steiner24 2402.07852]" }

/-- Estimate primal uSVP with a selectable BKZ basis-profile simulator (`GSA`, `CN11`, `ZGSA`).
For `GSA`, delegates to the exact certified global solver `PrimalUSVP.estimate`. For `CN11`
and `ZGSA`, evaluates the exact Kannan uSVP condition `√((β - 1) σ_e² + τ²) ≤ ‖b_{d - β}*‖`
directly on the simulated profile `Simulator.simulateProfile`. -/
def estimateUSVPWithSimulator (rawParams : LWEParams) (sim : SimulatorKind := .gsa)
    (model : RedCostModel := .MATZOV) (maxBetaOpt : Option Nat := none)
    (prec : Nat := defaultPrec) : PrimalUSVP.USVPResult :=
  match sim with
  | .gsa => PrimalUSVP.estimate rawParams model maxBetaOpt prec
  | _ =>
    let gsaRes := PrimalUSVP.estimate rawParams model maxBetaOpt prec
    let pre := PrimalUSVP.precompute rawParams prec
    let p := pre.params
    let xi := p.xiInterval prec
    let tau := p.xe.stddevInterval (p.m.getD p.n) prec
    let maxBeta := maxBetaOpt.getD maxBetaGlobal
    let dMaxLim : Nat := match pre.mEmb with
      | some mLim => mLim + 1
      | none => max (if gsaRes.found then gsaRes.d + 256 else 4 * p.n) (p.n + 64)
    let sigmaESqF := ratToFloat pre.sigmaESq.mid
    let tauSqF := ratToFloat pre.tauSq.mid
    let logQF := natLogFloat p.q
    let logXiF := Float.log (ratToFloat xi.mid)
    let logTauF := Float.log (ratToFloat tau.mid)
    let loB : Nat := if gsaRes.found && gsaRes.beta > 60 then gsaRes.beta - 20 else 40
    let hiB : Nat := if sim == .liNguyen then maxBeta else min maxBeta (if gsaRes.found then gsaRes.beta + 40 else maxBeta)
    let usesBlockTable := match sim with | .cn11 | .pnjBkz _ => true | _ => false
    let jumpEff : Nat := match sim with | .pnjBkz j => (if j == 0 then 4 else j) | _ => 1
    let simPrec := min prec 16
    let blocksF := if usesBlockTable then (Simulator.cn11BlockOffsetsTable hiB simPrec).map fun x => ratToFloat x.mid else #[]
    let tailsF := if usesBlockTable then (Simulator.cn11TailOffsets (min 45 hiB) simPrec).map fun x => ratToFloat x.mid else #[]
    -- Search-Then-Certify: fast `Float` outer search over `(beta, d)` (~100× faster for CN11/PnJBKZ!)
    let findDForBetaFloat (beta : Nat) : Option Nat :=
      let dLo := max (p.n + 2) beta
      let dHi := max dLo dMaxLim
      let stepM1 : Nat := (dHi - dLo) / 32
      let step : Nat := stepM1 + 1
      let lhsF := 0.5 * Float.log (Float.ofNat (beta - 1) * sigmaESqF + tauSqF)
      let evalAtDFloat (d : Nat) : Bool :=
        match sim with
        | .cn11 | .pnjBkz _ =>
          let numQ := d - p.n - 1
          let initF := Array.ofFn (n := d) fun i =>
            if i.val < numQ then logQF else if i.val < numQ + p.n then logXiF else logTauF
          let pf := runPnjToursFloat blocksF tailsF beta jumpEff initF 8
          let idx := d - beta
          idx < pf.size && lhsF ≤ pf[idx]!
        | .lgsa =>
          let prof := Simulator.lgsaProfile d p.n p.q beta xi (some tau) simPrec
          (Simulator.usvpCheckOnProfile prof beta pre.sigmaESq pre.tauSq simPrec).1
        | .cn11Nq =>
          let prof := Simulator.cn11NqProfile d p.n p.q beta xi (some tau) simPrec 8 false
          (Simulator.usvpCheckOnProfile prof beta pre.sigmaESq pre.tauSq simPrec).1
        | _ =>
          let prof := Simulator.simulateProfile sim d p.n p.q beta xi (some tau) simPrec
          (Simulator.usvpCheckOnProfile prof beta pre.sigmaESq pre.tauSq simPrec).1
      let rec scanCoarse (d : Nat) : Option Nat :=
        if d > dHi then none
        else if evalAtDFloat d then some d else scanCoarse (d + stepM1 + 1)
      termination_by dHi + 1 - d
      match scanCoarse dLo with
      | none => none
      | some dHit =>
        let rLo := if dHit > dLo + step then dHit - step else dLo
        let rec refine (d : Nat) : Option Nat :=
          if d > dHit then none
          else if evalAtDFloat d then some d else refine (d + 1)
        termination_by dHit + 1 - d
        refine rLo
    -- Binary search for minimal `beta ∈ [loB, hiB]` where `findDForBetaFloat beta` succeeds.
    let rec bsearch (lo hi : Nat) (best : Option (Nat × Nat)) : Option (Nat × Nat) :=
      if lo > hi then best
      else
        let mid := (lo + hi) / 2
        match findDForBetaFloat mid with
        | some d =>
          if mid ≤ lo then some (mid, d)
          else bsearch lo (mid - 1) (some (mid, d))
        | none => bsearch (mid + 1) hi best
    termination_by hi + 1 - lo
    match bsearch loB hiB none with
    | none => gsaRes
    | some (beta, d) =>
      -- Certify the winning `(beta, d)` profile in exact certified `Rat` `Interval` arithmetic!
      let profCert := Simulator.simulateProfile sim d p.n p.q beta xi (some tau) prec
      let (_, strict) := Simulator.usvpCheckOnProfile profCert beta pre.sigmaESq pre.tauSq prec
      let ropLog2 := model.log2CostWithJump beta d jumpEff prec
      { found := true
      , lowerBoundLog2 := ropLog2.lo
      , beta
      , d
      , ropLog2
      , delta := deltaInterval beta prec
      , witnessStrict := strict
      , maxBeta }

/-- Estimate Primal BDD with a selectable BKZ basis-profile simulator (`GSA`, `CN11`, `ZGSA`).
For `GSA`, delegates to `PrimalHybrid.estimateBDD`. For `CN11` and `ZGSA`, evaluates the
exact Kannan SVP dimension `PrimalHybrid.svpDimension` directly on the simulated profile
`Simulator.simulateProfile` (capturing `q`-ary head and identity tail plateaus). -/
def estimateBDDWithSimulator (rawParams : LWEParams) (sim : SimulatorKind := .gsa)
    (model : RedCostModel := .MATZOV) (prec : Nat := defaultPrec) : PrimalHybrid.HybridResult :=
  match sim with
  | .gsa => PrimalHybrid.estimateBDD rawParams model prec
  | _ =>
    let gsaRes := PrimalHybrid.estimateBDD rawParams model prec
    let p := rawParams.normalize prec
    let fastPrec := min prec 14
    let xi := p.xiInterval prec
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    let mLim := p.primalMaxDim prec
    let evalBeta (beta : Nat) (ep : Nat) : Option PrimalHybrid.HybridResult :=
      let dMin := max (p.n + 1) beta
      let dGsa : Nat :=
        let logD := logDeltaInterval beta ep
        let logQOverXi := Interval.sub (Interval.logRat (p.q : Rat) ep) (Interval.log xi ep)
        let num := Interval.scaleNonneg (p.n : Rat) logQOverXi
        let est := (Interval.ratCeil (Interval.sqrt (Interval.divPos num logD ep) ep).mid).toNat
        match mLim with
        | none => max dMin est
        | some dMax => max dMin (min est dMax)
      let okD := match mLim with
        | none => dGsa ≥ dMin
        | some dMax => dGsa ≥ dMin && dGsa ≤ dMax
      if !okD then none
      else
        let prof := Simulator.simulateProfile sim dGsa p.n p.q beta xi none ep
        let svpDim := PrimalHybrid.svpDimension prof beta sigmaE ep
        let etaVal := svpDim - 1
        if etaVal > dGsa || svpDim > maxBetaGlobal then none
        else
          let jumpEff : Nat := match sim with | .pnjBkz j => (if j == 0 then 4 else j) | _ => 1
          let bkzLog2 := model.log2CostWithJump beta dGsa jumpEff ep
          let cSvp := match sim with
            | .pnjBkz _ => model.log2SingleProgSieve svpDim ep
            | _ => model.log2Cost svpDim svpDim ep
          let cLift := PrimalHybrid.babaiLog2Cost (dGsa - etaVal) ep
          let svpLog2 := RedCostModel.log2Add cSvp cLift ep
          let ropLog2 := RedCostModel.log2Add bkzLog2 svpLog2 ep
          let memLog2 := Interval.point ((2075 / 10000 : Rat) * ((max beta etaVal : Nat) : Rat))
          some
            { found := true
            , ropLog2
            , redLog2 := bkzLog2
            , svpLog2
            , memLog2
            , beta
            , eta := etaVal
            , zeta := 0
            , d := dGsa
            , searchSpaceLog2 := Interval.point 0
            , probLog2 := Interval.point 0
            , repLog2 := Interval.point 0
            , tag := "bdd" }
    let loB := if gsaRes.found && gsaRes.beta > 60 then gsaRes.beta - 20 else 40
    let hiB := min maxBetaGlobal (if gsaRes.found then gsaRes.beta + 20 else 600)
    let rec scan (b : Nat) (best : PrimalHybrid.HybridResult) : PrimalHybrid.HybridResult :=
      if b > hiB then best
      else
        let nextBest := match evalBeta b fastPrec with
          | some r => if !best.found || r.ropLog2.mid < best.ropLog2.mid then r else best
          | none => best
        scan (b + 4) nextBest
    termination_by hiB + 1 - b
    let cBest := scan loB (PrimalHybrid.emptyResult "bdd")
    if !cBest.found then gsaRes
    else
      let rLo := max 40 (cBest.beta - 4)
      let rHi := min hiB (cBest.beta + 4)
      let rec fine (b : Nat) (best : PrimalHybrid.HybridResult) : PrimalHybrid.HybridResult :=
        if b > rHi then best
        else
          let nextBest := match evalBeta b fastPrec with
            | some r => if !best.found || r.ropLog2.mid < best.ropLog2.mid then r else best
            | none => best
          fine (b + 1) nextBest
      termination_by rHi + 1 - b
      let w := fine rLo cBest
      match evalBeta w.beta prec with
      | some r => r
      | none => w

/-- Estimate Classic Dual attack with a selectable BKZ basis-profile simulator (`GSA`, `CN11`, `ZGSA`).
For `GSA`, delegates to `Dual.estimateDual`. For `CN11` and `ZGSA`, evaluates the exact
dual shortest vector length `log ‖b_0*‖_dual = -(prof_primal[d - 1])` on the simulated dual
profile (`cn11Profile ... dual=true` or `zgsaProfile`), giving `log(σ_dual) = log(ρ) + log(σ_e) + log ‖b_0*‖_dual`! -/
def estimateDualWithSimulator (rawParams : LWEParams) (sim : SimulatorKind := .gsa)
    (model : RedCostModel := .MATZOV) (prec : Nat := defaultPrec) : Dual.DualResult :=
  match sim with
  | .gsa => Dual.estimateDual rawParams model prec
  | _ =>
    let gsaRes := Dual.estimateDual rawParams model prec
    let p := rawParams.normalize prec
    let fastPrec := prec
    let xi := p.xiInterval prec
    let sigmaS := p.xs.stddevInterval p.n prec
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    let evalBeta (beta : Nat) (ep : Nat) : Option Dual.DualResult :=
      if sigmaE.lo ≤ 0 || sigmaS.lo ≤ 0 then none
      else
        let sv0 := model.shortVectors beta (2 * beta) none ep
        let rho := sv0.rho
        let c := Interval.divPos (Interval.mulRound sigmaS (Interval.ofNat p.q) ep) sigmaE ep
        let logC := Interval.log c ep
        let logD := logDeltaInterval beta ep
        if logC.lo ≤ 0 || logD.lo ≤ 0 then none
        else
          let rootI := Interval.sqrt (Interval.divPos (Interval.scaleNonneg (p.n : Rat) logC) logD ep) ep
          let rootCeil : Nat := (Interval.ratCeil rootI.mid).toNat
          let mOpt0 : Nat := if rootCeil > p.n then rootCeil - p.n else 1
          let mUsed : Nat := match p.m with
            | none => mOpt0
            | some mLim => min mLim mOpt0
          let d := mUsed + p.n
          -- Dual shortest vector log-norm: `-(prof[d - 1])` where `prof` is primal-ordered dual simulation.
          let prof := match sim with
            | .cn11 => Simulator.cn11Profile d p.n p.q beta xi none 8 true ep
            | .cn11Nq => Simulator.cn11NqProfile d p.n p.q beta xi none ep 8 true
            | .pnjBkz j => Simulator.pnjBkzProfile d p.n p.q beta (if j == 0 then 4 else j) xi none 8 true ep
            | .lgsa => Simulator.lgsaProfile d p.n p.q beta xi none ep
            | .liNguyen => Simulator.liNguyenProfile d p.n p.q beta xi none ep
            | .sdbkz => Simulator.sdbkzProfile d p.n p.q beta xi none ep
            | .bsw18 => Simulator.bsw18Profile d p.n p.q beta xi none 16 8 true ep
            | _ => Simulator.zgsaProfile d p.n p.q beta xi none ep
          if prof.size == 0 then none
          else
            let logDualB0 := Interval.neg prof[prof.size - 1]!
            let logSigmaDual := Interval.add (Interval.add (Interval.log rho ep) (Interval.log sigmaE ep)) logDualB0
            let logSigmaWidth := Interval.add (Interval.log Interval.sqrtTwoPi ep) logSigmaDual
            if logSigmaWidth.lo > 10 then none
            else
              let sigmaWidth := Interval.exp logSigmaWidth ep
              match amplifySigmaLog2 (99 / 100) sigmaWidth 1 ep with
              | none => none
              | some log2MReq =>
                let sv := model.shortVectors beta d (some log2MReq) ep
                match sv.log2Cost with
                | none => none
                | some log2RedCost =>
                  let ropLog2 := RedCostModel.log2Add log2MReq log2RedCost ep
                  let memSample := Interval.add (Interval.log2 (Interval.ofNat (max sv.sieveDim 1)) ep) sv.log2N
                  let memLog2 := RedCostModel.log2Add log2MReq memSample ep
                  some { found := true, ropLog2, memLog2, beta, d, m := mUsed, repLog2 := Interval.point 0 }
    let loB := if gsaRes.found && gsaRes.beta > 60 then gsaRes.beta - 20 else 40
    let hiB := min maxBetaGlobal (if gsaRes.found then gsaRes.beta + 20 else 600)
    let empty : Dual.DualResult :=
      { found := false, ropLog2 := Interval.point 0, memLog2 := Interval.point 0,
        beta := 0, d := 0, m := 0, repLog2 := Interval.point 0 }
    let rec scan (b : Nat) (best : Dual.DualResult) : Dual.DualResult :=
      if b > hiB then best
      else
        let nextBest := match evalBeta b fastPrec with
          | some r => if !best.found || r.ropLog2.mid < best.ropLog2.mid then r else best
          | none => best
        scan (b + 4) nextBest
    termination_by hiB + 1 - b
    let cBest := scan loB empty
    if !cBest.found then gsaRes
    else
      let rLo := max 40 (cBest.beta - 4)
      let rHi := min hiB (cBest.beta + 4)
      let rec fine (b : Nat) (best : Dual.DualResult) : Dual.DualResult :=
        if b > rHi then best
        else
          let nextBest := match evalBeta b fastPrec with
            | some r => if !best.found || r.ropLog2.mid < best.ropLog2.mid then r else best
            | none => best
          fine (b + 1) nextBest
      termination_by rHi + 1 - b
      let w := fine rLo cBest
      match evalBeta w.beta prec with
      | some r => r
      | none => w

/-- `LWE.estimate.rough`: GSA + Core-SVP (`ADPS16`), matching `estimator/lwe.py: Estimate.rough`. -/
def estimateRough (rawParams : LWEParams) (prec : Nat := defaultPrec) : EstimateReport :=
  let p := rawParams.normalize prec
  let model := RedCostModel.ADPS16 .classical
  let usvp := summarizeUSVP (PrimalUSVP.estimate p model none prec)
  let dh := summarizeMatzov (Dual.estimateMatzov p model prec)
  let gbList :=
    let enoughM := match p.m with
      | none => true
      | some m => m > p.n * p.n
    if enoughM && p.xe.isBounded then
      let r := AroraGB.costBounded p 2 prec
      if r.found then [summarizeGB r] else []
    else []
  { params := p, mode := "rough", costModel := model, attacks := [usvp, dh] ++ gbList }

/-- Filter an `AttackSummary` list against an optional memory ceiling `maxMemLog2` (bits). -/
def filterByMaxMem (attacks : List AttackSummary) (maxMemLog2 : Option Rat) : List AttackSummary :=
  match maxMemLog2 with
  | none => attacks
  | some mLim =>
    attacks.map fun a =>
      match a.memLog2 with
      | some mem =>
        if a.found && mem.lo > mLim then
          { a with found := false, details := s!"[exceeded --max-mem 2^{Interval.formatRat mLim 1} (mem≈2^{Interval.formatRat mem.mid 1})]" }
        else a
      | none => a

/-- `LWE.estimate`: full attack suite with configurable `RedCostModel` (default `MATZOV`),
optional `includeSlow` hybrid attacks, and optional `--max-mem` ceiling (`bits`). -/
def estimateFull (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (includeSlow : Bool := true) (prec : Nat := defaultPrec)
    (maxMemLog2 : Option Rat := none) : EstimateReport :=
  let p := rawParams.normalize prec
  let usvp := summarizeUSVP (PrimalUSVP.estimate p model none prec)
  let bddRes := PrimalHybrid.estimateBDD p model prec
  let bdd := summarizeHybrid bddRes
  let dualRes := summarizeDual (Dual.estimateDual p model prec)
  let matzovRaw := Dual.estimateMatzov p model prec .gsa false maxMemLog2
  let matzovDiag := if matzovRaw.found then some (DualProvable.checkDualSieveRegime p matzovRaw prec) else none
  let dhRes := summarizeMatzov matzovRaw matzovDiag
  let bkwRes := summarizeBKW (CodedBKW.estimate p prec)
  let gbRes := summarizeGB (AroraGB.estimate p (99 / 100) 2 prec)
  let hybridList :=
    if !includeSlow then []
    else if p.isRingStructured then
      let egv := PrimalHybrid.estimateEnhancedHybrid p false false true false model prec maxMemLog2
      let ehg := PrimalHybrid.estimateEnhancedHybrid p true true true false model prec maxMemLog2
      let eds := PrimalHybrid.estimateDropAndSolve p false true false model prec maxMemLog2
      let l1 := if egv.found then [summarizeHybrid egv] else []
      let l2 := if ehg.found then [summarizeHybrid ehg] else []
      let l3 := if eds.found && (!egv.found || eds.ropLog2.mid < egv.ropLog2.mid)
                then [summarizeHybrid eds] else []
      l1 ++ l2 ++ l3
    else
      let h1 := PrimalHybrid.estimateHybrid p false false model prec
      let h2 := PrimalHybrid.estimateHybrid p true true model prec
      let ds := PrimalHybrid.estimateDropAndSolve p false false false model prec maxMemLog2
      let l1 := if h1.found && (!bddRes.found || h1.ropLog2.mid < bddRes.ropLog2.mid)
                then [summarizeHybrid h1] else []
      let l2 := if h2.found && (!h1.found || h2.ropLog2.mid < h1.ropLog2.mid)
                then [summarizeHybrid h2] else []
      let l3 := if ds.found && (!h1.found || ds.ropLog2.mid < h1.ropLog2.mid)
                then [summarizeHybrid ds] else []
      l1 ++ l2 ++ l3
  let all := [bkwRes, usvp, bdd] ++ hybridList ++ [dualRes, dhRes] ++
    (if gbRes.found then [gbRes] else [])
  { params := p, mode := "full", costModel := model, attacks := filterByMaxMem all maxMemLog2 }

/-- **Tightest Unified Estimation Mode (`lwe-estimate tight`)**:
Runs the full attack suite PLUS all tighter state-of-the-art attacks automatically
applicable to the instance:
- `two_step_bdd` (`ePrint 2024/067`, configurable `--simulator gsa|cn11|zgsa`)
- `dual_ms_lsc` (`ePrint 2026/1400` / `CRYPTO 2025` MS-LSC dual)
- For ring-structured RLWE/MLWE: `egv`, `ehg_unbal` (`2026/366` + `2026/279`), `rot_dual_hybrid` (`2026/279`)
- For sparse bounded secrets (`h < n / 2`): `primal_meet_lwe` (`2022/1473`), `dual_mitm_fhe` (`2026/1060`), `may21_rep1` (`2021/216`). -/
def estimateTight (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (sim : SimulatorKind := .gsa) (prec : Nat := defaultPrec)
    (maxMemLog2 : Option Rat := none) (memCostExp : Rat := 0) : EstimateReport :=
  let p := rawParams.normalize prec
  -- Apply unconditional `k` free block-sum perfect hints (`LMSS23` + `2026/2848`) for `blockBinary`
  -- on all lattice attacks (`uSVP`, `BDD`, `TwoStep`, `Dual`, `MATZOV`, `MS-LSC`, `Restricted-SVP`),
  -- while keeping `p` intact for block-structured MITM (`block_mitm`, `block_meet_lwe`).
  let pLat := p.applyBlockBinaryFreeHints false
  let attachSieveMem (a : AttackSummary) (betaUsed : Nat) : AttackSummary :=
    if !a.found || model.memExponent ≤ 0 then a
    else
      let mSieve := Interval.point (model.memExponent * (betaUsed : Rat))
      let mEff := match a.memLog2 with
        | none => mSieve
        | some prev => ⟨max prev.lo mSieve.lo, max prev.hi mSieve.hi⟩
      { a with memLog2 := some mEff }
  let usvpRaw := estimateUSVPWithSimulator pLat sim model none prec
  let usvp := applyMemAccessPenalty model usvpRaw.beta memCostExp (attachSieveMem (summarizeUSVP usvpRaw) usvpRaw.beta)
  let streamList :=
    if memCostExp > 0 && !model.isStreamed && !model.isQuantum then
      let uSt := PrimalUSVP.estimate pLat .BGJ15_Stream none prec
      if uSt.found then
        [applyMemAccessPenalty .BGJ15_Stream uSt.beta memCostExp
          (attachSieveMem { summarizeUSVP uSt with name := "usvp_bgj15_stream" } uSt.beta)]
      else []
    else []
  let probUsvpList :=
    let pr := PrimalUSVP.estimateProbUSVP pLat model none prec
    if pr.found && pr.gainBits > 0 then [attachSieveMem (summarizeProbUSVP pr) pr.beta] else []
  let bddRaw := estimateBDDWithSimulator pLat sim model prec
  let bdd := attachSieveMem (summarizeHybrid bddRaw) (max bddRaw.beta bddRaw.eta)
  let twoStep := summarizeTwoStep (TwoStep.estimateTwoStep pLat model sim prec)
  let rsvpList :=
    if pLat.xs.isBounded then
      let rsvpRaw := PrimalHybrid.estimateRestrictedSVP pLat model prec maxMemLog2
      if rsvpRaw.found then [summarizeRestrictedSVP rsvpRaw] else []
    else []
  let slicerRaw :=
    if pLat.xs.isBounded then PrimalHybrid.estimateSlicerHybrid pLat model prec maxMemLog2
    else
      { found := false, ropLog2 := Interval.point 0, bkzLog2 := Interval.point 0,
        slicerLog2 := Interval.point 0, memLog2 := Interval.point 0, beta := 0,
        sieveDim := 0, zeta := 0, d := 0, shannonH := Interval.point 0,
        asymptoticK := Interval.point 0 }
  let slicerList := if slicerRaw.found then [summarizeSlicerHybrid slicerRaw] else []
  let spectralList :=
    if p.matrixSparsity.isSome then
      let sp := DualProvable.estimateSpectralSparseLWE p prec
      if sp.found then [summarizeSpectralSparse sp] else []
    else []
  let dualRaw := estimateDualWithSimulator pLat sim model prec
  let dualRes := attachSieveMem (summarizeDual dualRaw) dualRaw.beta
  let matzovRaw := Dual.estimateMatzov pLat model prec sim false maxMemLog2
  let matzovDiag := if matzovRaw.found then some (DualProvable.checkDualSieveRegime pLat matzovRaw prec) else none
  let dhRes := summarizeMatzov matzovRaw matzovDiag
  let msLscRaw := Dual.estimateDualMSLSC pLat none model prec sim false false maxMemLog2
  let msLscList := if msLscRaw.found then [summarizeDualMSLSC msLscRaw] else []
  let rotList :=
    if p.isRingStructured then
      let rd := Dual.estimateRotDualHybrid pLat model prec
      let rotMsRaw := Dual.estimateDualMSLSC pLat none model prec sim false true maxMemLog2
      let egv := PrimalHybrid.estimateEnhancedHybrid pLat false false true false model prec maxMemLog2
      let ehgU := PrimalHybrid.estimateEnhancedHybrid pLat true true true false model prec maxMemLog2 true
      let tsEgvList :=
        if pLat.xs.isBounded && pLat.xs.hammingWeight pLat.n ≥ 2 && 2 * pLat.xs.hammingWeight pLat.n < pLat.n then
          let tse := TwoStep.estimateTwoStepEnhancedHybrid pLat model prec false
          if tse.found then [attachSieveMem (summarizeTwoStepEnhancedHybrid tse) (max tse.betaStop tse.dSvp)] else []
        else []
      let mbkzList := match p.conductor with
        | none => []
        | some c =>
          let isPow2 := (Simulator.distinctPrimeFactors c).all (· == 2)
          if isPow2 then []
          else
            let mb := summarizeModuleBKZ pLat c model prec
            if mb.found then [mb] else []
      let galList :=
        if p.galoisOrder > 1 && p.ringDegree % p.galoisOrder == 0 then
          let gm := summarizeGaloisModule pLat p.galoisOrder model prec
          if gm.found then [gm] else []
        else []
      (if egv.found then [summarizeHybrid egv] else []) ++
      tsEgvList ++
      (if ehgU.found then [summarizeHybrid ehgU] else []) ++
      (if rd.found && rd.gainBits.mid > 0 then [summarizeRotDual rd] else []) ++
      (if rotMsRaw.found then [summarizeDualMSLSC rotMsRaw "rot_dual_ms_lsc"] else []) ++
      mbkzList ++ galList
    else []
  let h := pLat.xs.hammingWeight pLat.n
  let blockList :=
    match p.xs.blockSparseParams with
    | none => []
    | some _ =>
      let bm := PrimalHybrid.estimateBlockHybrid p true false model prec maxMemLog2
      let bh := PrimalHybrid.estimateBlockHybrid p false false model prec maxMemLog2
      let bml := PrimalHybrid.estimateBlockMeetLWE p true false model prec maxMemLog2
      (if bm.found then [summarizeHybrid bm] else []) ++
      (if bh.found && (!bm.found || bh.ropLog2.mid < bm.ropLog2.mid) then [summarizeHybrid bh] else []) ++
      (if bml.found && (!bm.found || bml.ropLog2.mid < bm.ropLog2.mid) then [summarizeHybrid bml] else [])
  let sparseList :=
    if pLat.xs.isBounded && h ≥ 4 && 2 * h < pLat.n then
      let pml := PrimalHybrid.estimatePrimalMeetLWE pLat model prec maxMemLog2 false false true
      let rotPmlList :=
        if p.isRingStructured then
          let rp := PrimalHybrid.estimatePrimalMeetLWE pLat model prec maxMemLog2 true false true
          if rp.found then [summarizePrimalMeetLWE rp "rot_primal_meet_lwe"] else []
        else []
      let fheD := Dual.estimateFHEHybridDual pLat model prec maxMemLog2 false
      let rotFheDList :=
        if p.isRingStructured then
          let rf := Dual.estimateFHEHybridDual pLat model prec maxMemLog2 true
          if rf.found then [summarizeFHEHybridDual rf "rot_dual_mitm_fhe"] else []
        else []
      let cc := Dual.estimateCoolCruelDual pLat model prec maxMemLog2
      let gvB := PrimalHybrid.estimateBatchedGV pLat model prec maxMemLog2
      let dml := Dual.estimateDualMeetLWE pLat model prec maxMemLog2
      let rep1 := Guess.estimateMay21Rep1 pLat prec maxMemLog2
      let kmLsh := Guess.estimateKM21LSH pLat prec maxMemLog2 false
      (if pml.found then [summarizePrimalMeetLWE pml] else []) ++
      rotPmlList ++
      (if gvB.found then [summarizeBatchedGV gvB] else []) ++
      (if fheD.found then [summarizeFHEHybridDual fheD] else []) ++
      rotFheDList ++
      (if dml.found then [summarizeDualMeetLWE dml] else []) ++
      (if cc.found then [summarizeCoolCruel cc] else []) ++
      (if rep1.found then [summarizeMay21Rep1 rep1] else []) ++
      (if kmLsh.found && (!rep1.found || kmLsh.ropLog2.mid < rep1.ropLog2.mid) then [summarizeKM21LSH kmLsh] else [])
    else []
  -- Automatic RAM-bounded low-memory BKZ fallbacks (`CL23-C3` at `0.1887 β` / `CL23-C4` at `0.1800 β`
  -- per `2023/200` Table 3, `HK4Sieve` at `0.1724 β` classical RAM; `Q3Sieve` at `0.1887 β`,
  -- `CL23-Q4-opt` at `0.1813 β`, `CL23-Q4` at `0.1724 β` quantum RAM; and `ABLR21`/`QEnum` at `poly` RAM):
  let lowMemList := match maxMemLog2 with
    | none => []
    | some mLim =>
      let tryModel (mUse : RedCostModel) (tag : String) : List AttackSummary :=
        let u := PrimalUSVP.estimate pLat mUse none prec
        if !u.found then []
        else
          let memI := Interval.point (mUse.memExponent * (u.beta : Rat))
          if memI.lo ≤ mLim then
            [{ summarizeUSVP u with name := tag, memLog2 := some memI }]
          else []
      let tupleList :=
        if model.isQuantum then
          let q3 := tryModel .Q3Sieve "usvp_q3sieve"
          let q4o := if q3.isEmpty then tryModel .CL23_Q4_opt "usvp_cl23_q4_opt" else []
          let q4 := if q3.isEmpty && q4o.isEmpty then tryModel .CL23_Q4 "usvp_cl23_q4" else []
          q3 ++ q4o ++ q4
        else
          let c3 := tryModel .CL23_C3 "usvp_cl23_c3"
          let c4 := if c3.isEmpty then tryModel .CL23_C4 "usvp_cl23_c4" else []
          let hk4 := if c3.isEmpty && c4.isEmpty then tryModel .HK4Sieve "usvp_hk4" else []
          c3 ++ c4 ++ hk4
      let en :=
        if tupleList.isEmpty || (usvpRaw.found && model.memExponent * (usvpRaw.beta : Rat) > mLim) then
          let uEn := PrimalUSVP.estimate pLat .ABLR21 none prec
          if !uEn.found then []
          else [{ summarizeUSVP uEn with name := "usvp_enum", memLog2 := some (Interval.point 0) }]
        else []
      tupleList ++ en
  let bkwSieveList :=
    if pLat.q ≤ 65536 && pLat.n ≤ 1024 then
      let bs := CodedBKW.estimateWithSieving pLat prec maxMemLog2
      if bs.found && (!usvpRaw.found || bs.ropLog2.mid < usvpRaw.ropLog2.mid + 20) then
        [summarizeBKWSieve bs]
      else []
    else []
  let kf15List :=
    if pLat.n ≤ 1024 && pLat.xs.isBounded then
      let kf := CodedBKW.estimateKF15 pLat prec maxMemLog2
      if kf.found && (!usvpRaw.found || kf.ropLog2.mid < usvpRaw.ropLog2.mid + 20) then
        [summarizeKF15BKW kf]
      else []
    else []
  let dualEnumList :=
    if pLat.xs.isBounded && pLat.n ≤ 2048 then
      let de := Dual.estimateDualEnum pLat model prec maxMemLog2
      if de.found && (maxMemLog2.isSome || !dhRes.found || de.ropLog2.mid < dhRes.ropLog2.mid + 6) then
        [summarizeDualEnum de]
      else []
    else []
  let dualArbList :=
    if !pLat.xs.isBounded && pLat.n ≤ 2048 then
      let da := Dual.estimateDualHybridArb pLat model prec maxMemLog2
      if da.found && (!dhRes.found || da.ropLog2.mid < dhRes.ropLog2.mid + 4) then
        [summarizeDualHybridArb da]
      else []
    else []
  let dualCodingList :=
    if pLat.n ≤ 2048 then
      let dc := Dual.estimateDualCoding pLat model prec maxMemLog2
      if dc.found && (!dhRes.found || dc.ropLog2.mid < dhRes.ropLog2.mid + 4) then
        [summarizeDualCoding dc]
      else []
    else []
  let multiTargetList :=
    match summarizeMultiTargetAmortized p.numTargets matzovRaw msLscRaw slicerRaw prec with
    | some mt => [mt]
    | none => []
  let gvvwList :=
    let sigE := pLat.xe.stddevInterval (pLat.m.getD pLat.n) prec
    if pLat.n ≤ 1024 && sigE.hi ≤ 1 then
      let g := PrimalHybrid.estimateGvVW17 pLat model model.isQuantum (!model.isQuantum) prec maxMemLog2
      if g.found && (!usvpRaw.found || g.ropLog2.mid < usvpRaw.ropLog2.mid + 4) then
        [summarizeGvVW17 g "gvvw17"]
      else []
    else []
  let lpnCrossList :=
    match summarizeLPNCross rawParams model.isQuantum prec with
    | some lc => [lc]
    | none => []
  let all := [usvp] ++ streamList ++ probUsvpList ++ [bdd, twoStep] ++ rsvpList ++ slicerList ++ spectralList ++ lowMemList ++ blockList ++ rotList ++ sparseList ++ gvvwList ++ [dualRes, dhRes] ++ dualEnumList ++ dualArbList ++ dualCodingList ++ msLscList ++ bkwSieveList ++ kf15List ++ multiTargetList ++ lpnCrossList
  { params := p, mode := s!"tight ({sim.name})", costModel := model, attacks := filterByMaxMem all maxMemLog2 }

/-- Quantum security estimation mode (`ChaLoy21` quantum sieving + Grover-accelerated
`qegv`/`qehg` per `ePrint 2026/366` Appendix F Table F.1 + Grover-accelerated `qdual_hybrid`
and `qdual_ms_lsc` per `ePrint 2026/1400`).
When `tight = true`, also runs `qtwo_step_bdd` (`ChaLoy21` + `PnJBKZ`/selected `sim`),
`usvp_qd4f` (concrete progressive `ChaLoy21-d4f`), `qrot_dual_ms_lsc`, `qtwo_step_egv`,
`qblock_hybrid`/`qblock_meet_lwe`, QRAM/non-QRAM `qrot_primal_meet_lwe`, `usvp_q3sieve`
(`arXiv:2510.08473`) & `usvp_qenum` (`2018/546` + CRYPTO 2024 `2023/1423` with optional
`--max-depth`), and `smooth_qrlwe` (`ePrint 2026/3208`)! -/
def estimateQuantum (rawParams : LWEParams) (includeSlow : Bool := true)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none)
    (tight : Bool := false) (sim : SimulatorKind := .gsa) (qram : Bool := true)
    (maxDepthLog2 : Option Nat := none) : EstimateReport :=
  let p := rawParams.normalize prec
  let pLat := p.applyBlockBinaryFreeHints false
  let model := RedCostModel.ChaLoy21
  let attachQSieveMem (a : AttackSummary) (mUse : RedCostModel) (betaUsed : Nat) : AttackSummary :=
    if !a.found || mUse.memExponent ≤ 0 then a
    else
      let mSieve := Interval.point (mUse.memExponent * (betaUsed : Rat))
      let mEff := match a.memLog2 with
        | none => mSieve
        | some prev => ⟨max prev.lo mSieve.lo, max prev.hi mSieve.hi⟩
      { a with memLog2 := some mEff }
  let usvpRaw := PrimalUSVP.estimate pLat model none prec
  let usvp := attachQSieveMem (summarizeUSVP usvpRaw) model usvpRaw.beta
  let bddRaw := PrimalHybrid.estimateBDD pLat model prec
  let bdd := attachQSieveMem (summarizeHybrid bddRaw) model (max bddRaw.beta bddRaw.eta)
  let dualRaw := Dual.estimateDual pLat model prec
  let dualRes := attachQSieveMem (summarizeDual dualRaw) model dualRaw.beta
  let qdhRaw := Dual.estimateMatzov pLat model prec sim true maxMemLog2
  let qdhRes := { summarizeMatzov qdhRaw with name := "qdual_hybrid" }
  let qmsRaw := Dual.estimateDualMSLSC pLat none model prec sim true false maxMemLog2
  let qmsList := if qmsRaw.found then [summarizeDualMSLSC qmsRaw "qdual_ms_lsc"] else []
  let hybridList :=
    if !includeSlow then []
    else
      let qegv := PrimalHybrid.estimateEnhancedHybrid pLat false false p.isRingStructured true model prec maxMemLog2
      let qehg := PrimalHybrid.estimateEnhancedHybrid pLat true false p.isRingStructured true model prec maxMemLog2
      let l1 := if qegv.found then [summarizeHybrid qegv] else []
      let l2 := if qehg.found then [summarizeHybrid qehg] else []
      l1 ++ l2
  let qLowMemList := match maxMemLog2 with
    | none => []
    | some mLim =>
      let tryQ (mUse : RedCostModel) (tag : String) : List AttackSummary :=
        let u := PrimalUSVP.estimate pLat mUse none prec
        if !u.found then []
        else
          let memI := Interval.point (mUse.memExponent * (u.beta : Rat))
          if memI.lo ≤ mLim then
            [{ summarizeUSVP u with name := tag, memLog2 := some memI }]
          else []
      let q3 := tryQ .Q3Sieve "usvp_q3sieve"
      let q4o := if q3.isEmpty then tryQ .CL23_Q4_opt "usvp_cl23_q4_opt" else []
      let q4 := if q3.isEmpty && q4o.isEmpty then tryQ .CL23_Q4 "usvp_cl23_q4" else []
      let qTuple := q3 ++ q4o ++ q4
      let qEn :=
        if qTuple.isEmpty || (usvpRaw.found && model.memExponent * (usvpRaw.beta : Rat) > mLim) then
          let uQe := PrimalUSVP.estimate pLat (.QEnum maxDepthLog2) none prec
          let uEn := PrimalUSVP.estimate pLat .ABLR21 none prec
          (if uQe.found then [{ summarizeUSVP uQe with name := "usvp_qenum", memLog2 := some (Interval.point 0) }] else []) ++
          (if uEn.found then [{ summarizeUSVP uEn with name := "usvp_enum", memLog2 := some (Interval.point 0) }] else [])
        else []
      qTuple ++ qEn
  let qDepthList := match maxDepthLog2, maxMemLog2 with
    | some dLim, none =>
      let uQe := PrimalUSVP.estimate pLat (.QEnum (some dLim)) none prec
      if uQe.found then [{ summarizeUSVP uQe with name := "usvp_qenum", memLog2 := some (Interval.point 0) }] else []
    | _, _ => []
  let tightQList :=
    if !tight then []
    else
      let bcssRaw := PrimalUSVP.estimate pLat .BCSS23 none prec
      let bcssList := if bcssRaw.found then [attachQSieveMem { summarizeUSVP bcssRaw with name := "usvp_bcss23" } .BCSS23 bcssRaw.beta] else []
      let bcssD4fRaw := PrimalUSVP.estimate pLat .BCSS23_d4f none prec
      let bcssD4fList := if bcssD4fRaw.found then [attachQSieveMem { summarizeUSVP bcssD4fRaw with name := "usvp_bcss23_d4f" } .BCSS23_d4f bcssD4fRaw.beta] else []
      let qd4fRaw := PrimalUSVP.estimate pLat .ChaLoy21_d4f none prec
      let qd4fList := if qd4fRaw.found then [attachQSieveMem { summarizeUSVP qd4fRaw with name := "usvp_qd4f" } .ChaLoy21_d4f qd4fRaw.beta] else []
      let qts := TwoStep.estimateTwoStep pLat model sim prec
      let qtsList := if qts.found then [attachQSieveMem { summarizeTwoStep qts with name := "qtwo_step_bdd" } model (max qts.betaStop qts.dSvpExp)] else []
      let qrotMsList :=
        if p.isRingStructured then
          let r := Dual.estimateDualMSLSC pLat none model prec sim true true maxMemLog2
          if r.found then [summarizeDualMSLSC r "qrot_dual_ms_lsc"] else []
        else []
      let qBlockList :=
        match p.xs.blockSparseParams with
        | none => []
        | some _ =>
          let qb := PrimalHybrid.estimateBlockHybrid p false true model prec maxMemLog2
          let qbml := PrimalHybrid.estimateBlockMeetLWE p true true model prec maxMemLog2
          (if qb.found then [summarizeHybrid qb] else []) ++
          (if qbml.found && (!qb.found || qbml.ropLog2.mid < qb.ropLog2.mid) then [summarizeHybrid qbml] else [])
      let h := pLat.xs.hammingWeight pLat.n
      let qSparseList :=
        if pLat.xs.isBounded && h ≥ 4 && 2 * h < pLat.n then
          let qtsEgv :=
            if p.isRingStructured then
              let t := TwoStep.estimateTwoStepEnhancedHybrid pLat model prec true
              if t.found then [{ summarizeTwoStepEnhancedHybrid t with name := "qtwo_step_egv" }] else []
            else []
          let qTag := if qram then "qrot_primal_meet_lwe" else "qrot_primal_meet_lwe_noqram"
          let qPml := PrimalHybrid.estimatePrimalMeetLWE pLat model prec maxMemLog2 p.isRingStructured true qram
          let qPmlList := if qPml.found then [summarizePrimalMeetLWE qPml qTag] else []
          qtsEgv ++ qPmlList
        else []
      let smoothList :=
        if p.isRingStructured then
          let sm := Simulator.estimateSmoothQRLWE p prec
          if sm.found then [summarizeSmoothQRLWE sm] else []
        else []
      let qbkwList :=
        if pLat.q ≤ 65536 && pLat.n ≤ 1024 then
          let qb := CodedBKW.estimateQuantum pLat qram (99 / 100) prec
          if qb.found && (!usvpRaw.found || qb.ropLog2.mid < usvpRaw.ropLog2.mid + 20) then
            [summarizeQuantumBKW qb]
          else []
        else []
      let qaugModel := if model == .ChaLoy21 then RedCostModel.BCSS23 else model
      let qaugRaw := Dual.estimateQAugDual pLat qaugModel qram prec maxMemLog2
      let qaugList := if qaugRaw.found then [summarizeQAugDual qaugRaw] else []
      let qGvvwList :=
        let sigE := pLat.xe.stddevInterval (pLat.m.getD pLat.n) prec
        if pLat.n ≤ 1024 && sigE.hi ≤ 1 then
          let g := PrimalHybrid.estimateGvVW17 pLat model true false prec maxMemLog2
          if g.found && (!usvpRaw.found || g.ropLog2.mid < usvpRaw.ropLog2.mid + 4) then
            [summarizeGvVW17 g "qgvvw17"]
          else []
        else []
      let qLpnCrossList :=
        match summarizeLPNCross rawParams true prec with
        | some lc => [lc]
        | none => []
      bcssList ++ bcssD4fList ++ qd4fList ++ qtsList ++ qaugList ++ qGvvwList ++ qBlockList ++ qrotMsList ++ qSparseList ++ smoothList ++ qbkwList ++ qLpnCrossList
  let modeStr := if tight then s!"quantum-tight ({sim.name}, qram={qram})" else "quantum"
  let all := [usvp, bdd] ++ qLowMemList ++ qDepthList ++ tightQList ++ hybridList ++ [dualRes, qdhRes] ++ qmsList
  { params := p, mode := modeStr, costModel := model, attacks := filterByMaxMem all maxMemLog2 }

/-- Combined multi-attack certified global lower-bound checker (`decide +kernel`-compatible)
verifying uSVP, Classic Dual (over ALL `m ≥ 1`), and Unbounded BKW (over ALL `b ≥ 2, t ≥ 1`)
simultaneously against `targetBits`. -/
def certifyCoreLowerBound (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (maxBeta : Nat := maxBetaGlobal)
    (perCoordGuessBits : Rat := 1) (targetProb : Rat := 99 / 100)
    (prec : Nat := defaultPrec) : Bool :=
  PrimalUSVP.certifyLowerBound rawParams model targetBits maxBeta prec &&
  Dual.certifyDualLowerBound rawParams model targetBits maxBeta targetProb prec &&
  CodedBKW.certifyLowerBound rawParams targetBits perCoordGuessBits targetProb prec

/-- Full multi-attack certified global lower-bound checker (`decide +kernel`-compatible)
covering uSVP, Primal BDD, Classic Dual, Dual Hybrid, Unbounded BKW, and (when applicable)
bounded Arora-GB and secret-support exhaustive search.
Defaults to the subset-sound per-coordinate joint min-entropy `p.xs.jointMinEntropyBits p.n prec`
(never overestimating sparse secrets with `H_∞ < 1` or block-correlated secrets); if an explicit
`some h` is supplied, it caps at `min h (p.xs.jointMinEntropyBits p.n prec)`. -/
def certifyAllLowerBound (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (maxBeta : Nat := maxBetaGlobal) (maxSvp : Nat := 120)
    (perCoordSplitBits : Option Rat := none) (targetProb : Rat := 99 / 100)
    (prec : Nat := defaultPrec) : Bool :=
  let p := rawParams.normalize prec
  let jMin : Rat := p.xs.jointMinEntropyBits p.n prec
  let splitBits : Rat :=
    match perCoordSplitBits with
    | none => jMin
    | some h => min h jMin
  let gbOk := match AroraGB.boundedEquations p prec with
    | none => true
    | some _ => AroraGB.certifyBoundedLowerBound rawParams targetBits 2 none prec
  let guessOk := match Guess.exactSupportLog2 p.xs p.n prec with
    | none => true
    | some _ => Guess.certifySupportLowerBound rawParams targetBits false prec
  certifyCoreLowerBound rawParams model targetBits maxBeta splitBits targetProb prec &&
  PrimalHybrid.certifyBDDLowerBound rawParams model targetBits maxBeta maxSvp prec &&
  Dual.certifyDualHybridLowerBound rawParams model targetBits maxBeta splitBits targetProb prec &&
  gbOk && guessOk

/-- Combined report from estimating an LWR instance via an LWR-to-LWE reduction
(`crypto-notes/000062-lwr-from-lwe`) and running the verified LWE estimator on the
reduced source LWE instance. -/
structure LWREstimateReport where
  reduction : LWR.LWRReduction
  sourceReport : Option EstimateReport
  lweMinBits : Option Interval
  lwrSecurityBits : Option Interval
  deriving Repr

/-- Estimate LWR security in `rough` mode (GSA + `ADPS16`) via `LWR.reduceLWR` + `estimateRough`. -/
def estimateLWRRough (lwr : LWR.LWRParams) (mode : LWR.ReductionMode := .oneUnknown)
    (prec : Nat := defaultPrec) : LWREstimateReport :=
  let red := LWR.reduceLWR lwr mode prec
  if !red.valid then
    { reduction := red, sourceReport := none, lweMinBits := none, lwrSecurityBits := none }
  else
    let rep := estimateRough red.sourceLWE prec
    let lweMin := rep.minRopLog2
    let lwrSec := lweMin.map (LWR.translateSecurityBits red)
    { reduction := red, sourceReport := some rep, lweMinBits := lweMin, lwrSecurityBits := lwrSec }

/-- Estimate LWR security in `full` mode (`MATZOV` or custom `RedCostModel`) via
`LWR.reduceLWR` + `estimateFull`. -/
def estimateLWRFull (lwr : LWR.LWRParams) (mode : LWR.ReductionMode := .oneUnknown)
    (model : RedCostModel := .MATZOV) (includeSlow : Bool := false)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none) : LWREstimateReport :=
  let red := LWR.reduceLWR lwr mode prec
  if !red.valid then
    { reduction := red, sourceReport := none, lweMinBits := none, lwrSecurityBits := none }
  else
    let rep := estimateFull red.sourceLWE model includeSlow prec maxMemLog2
    let lweMin := rep.minRopLog2
    let lwrSec := lweMin.map (LWR.translateSecurityBits red)
    { reduction := red, sourceReport := some rep, lweMinBits := lweMin, lwrSecurityBits := lwrSec }

/-- Estimate LWR / MLWR security in **`tight`** mode (`PnJBKZ` / `two_step_bdd` / `dual_ms_lsc` /
`rot_dual_ms_lsc` / sparse & block-sparse attacks) via `LWR.reduceLWR` + `estimateTight`. -/
def estimateLWRTight (lwr : LWR.LWRParams) (mode : LWR.ReductionMode := .oneUnknown)
    (model : RedCostModel := .MATZOV) (sim : SimulatorKind := .gsa)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none) : LWREstimateReport :=
  let red := LWR.reduceLWR lwr mode prec
  if !red.valid then
    { reduction := red, sourceReport := none, lweMinBits := none, lwrSecurityBits := none }
  else
    let rep0 := estimateTight red.sourceLWE model sim prec maxMemLog2
    let rep :=
      match mode with
      | .heuristicDirect =>
        let ds := LWR.estimateLWRDualSinc lwr model prec
        if ds.found then { rep0 with attacks := rep0.attacks ++ [summarizeLWRDualSinc ds] } else rep0
      | _ => rep0
    let lweMin := rep.minRopLog2
    let lwrSec := lweMin.map (LWR.translateSecurityBits red)
    { reduction := red, sourceReport := some rep, lweMinBits := lweMin, lwrSecurityBits := lwrSec }

/-! ### Wave 13 Summarizers (`EM23`, `Dissection-BKW`, `GeomHints`, `Twisted-PHS`, `MW18/MSW24`) -/

def summarizeEM23 (r : Guess.EM23Result) : AttackSummary :=
  if !r.found then { name := "em23_mitm", found := false, ropLog2 := Interval.point 0, details := "" }
  else
    { name := "em23_mitm"
    , found := true
    , ropLog2 := r.ropLog2
    , details := s!"mem: ≈2^{Interval.formatRat r.memLog2.mid 1}, poly: ≈2^{Interval.formatRat r.polyMemRopLog2.mid 1}, " ++
        s!"vV: ≈2^{Interval.formatRat r.vvPolyRopLog2.mid 1} (-{Interval.formatRat r.gainVsVVBits.mid 1}b), " ++
        s!"Rep: ≈2^{Interval.formatRat r.repPolyRopLog2.mid 1} (-{Interval.formatRat r.gainVsRepBits.mid 1}b), " ++
        s!"c={Interval.formatRat r.exponentC.mid 4}, regime={r.regime} [EM23 2023/243]" }

def summarizeDissectionBKW (r : CodedBKW.DissectionBKWResult) : AttackSummary :=
  let nm := if r.quantum then "qdissection_bkw" else "dissection_bkw"
  if !r.found then { name := nm, found := false, ropLog2 := Interval.point 0, details := "" }
  else
    { name := nm
    , found := true
    , ropLog2 := r.ropLog2
    , details := s!"mem: ≈2^{Interval.formatRat r.memLog2.mid 1} (classic: 2^{Interval.formatRat r.classicMemLog2.mid 1}, saved={Interval.formatRat r.memSavedBits.mid 1}b), " ++
        s!"c={r.cSum}, a={r.stepsA}, b={r.blockB}, α={Interval.formatRat r.tailorAlpha.mid 2}, {r.regime} [EHKMS18 2018/569]" }

def summarizeGeomHints (r : PrimalUSVP.GeomHintsResult) : AttackSummary :=
  if !r.found then { name := "geom_hints", found := false, ropLog2 := Interval.point 0, details := "" }
  else
    let fusStr := if r.fusionActive then s!", fusion={Interval.formatRat r.fusionVolRatio.mid 3}" else ""
    let stuckStr := if r.ljStuck then ", LJ=STUCK(α≤-1/r)" else ""
    { name := "geom_hints"
    , found := true
    , ropLog2 := r.ropLog2
    , details := s!"β={r.beta} (base={r.baseBeta}, ddgr={r.ddgrBeta}), d={r.dEff}, " ++
        s!"loss=-{Interval.formatRat r.gainVsBaseBits.mid 1}b (vs_ddgr=-{Interval.formatRat r.gainVsDDGRBits.mid 1}b), " ++
        s!"LJ_det={Interval.formatRat r.ljVolRatio.mid 4}{fusStr}{stuckStr} [DGHK23 2022/1345 + CJC25]" }

def summarizeTwistedPHS (r : Simulator.TwistedPHSResult) : AttackSummary :=
  let nm := if r.quantum then "qtwisted_phs" else "twisted_phs"
  if !r.applicable then
    { name := nm
    , found := false
    , ropLog2 := Interval.point 0
    , details := s!"cond={r.conductor}, N={r.ringDegree}, rank={r.moduleRank}, {r.status} [BR20 2020/1081 + BLNR22 2021/1384]" }
  else
    { name := nm
    , found := true
    , ropLog2 := r.ropLog2
    , details := s!"precomp: ≈2^{Interval.formatRat r.precompLog2.mid 1}, ω*={Interval.formatRat r.omegaOpt.mid 2}, " ++
        s!"log2_γ_poly={Interval.formatRat r.log2GammaPolyQuery.mid 1}, log2_γ_tgt={Interval.formatRat r.log2GammaTarget.mid 1}, " ++
        s!"q_cross≈2^{Interval.formatRat r.crossoverLog2Q.mid 1}, {r.status} [BR20 2020/1081 + BLNR22 2021/1384]" }

def summarizeMWDual (r : Dual.MWDualResult) : AttackSummary :=
  if !r.found then { name := "mw_dual", found := false, ropLog2 := Interval.point 0, details := "" }
  else
    { name := "mw_dual"
    , found := true
    , ropLog2 := r.ropLog2
    , details := s!"trad_99: ≈2^{Interval.formatRat r.tradDualLog2.mid 1} (Δ=-{Interval.formatRat r.gainVsTradBits.mid 1}b), " ++
        s!"s_LC={Interval.formatRat r.leCamStatBits.mid 1}b, s_H={Interval.formatRat r.hellingerStatBits.mid 1}b, " ++
        s!"τ*={Interval.formatRat r.optThresholdTau.mid 3}, α*={Interval.formatRat r.optAlpha.mid 3}, β={r.beta}, d={r.d} [MW18 2018/077 + MSW24 2024/1506]" }

/-! ### Wave 14 Summarizers (`MAXDEPTH` Quantum Sieving & Profile-Aware `GNR10` Extreme Pruning) -/

def summarizeMaxDepthQuantumSieve (r : MaxDepthSieveResult) : AttackSummary :=
  if !r.found then { name := "qmaxdepth_sieve", found := false, ropLog2 := Interval.point 0, details := "" }
  else
    { name := "qmaxdepth_sieve"
    , found := true
    , ropLog2 := r.ropLog2
    , details := s!"sieve(D={r.maxDepthLog2}): ≈2^{Interval.formatRat r.sieveMaxDepthLog2.mid 1} " ++
        s!"(unlim: 2^{Interval.formatRat r.sieveUnlimitedLog2.mid 1}, pen=+{Interval.formatRat r.depthPenaltyBits.mid 1}b), " ++
        s!"DW: ≈2^{Interval.formatRat r.dwCostLog2.mid 1}, nv_sieve: ≈2^{Interval.formatRat r.nvSieveGDepthLog2.mid 1}, " ++
        s!"qenum: ≈2^{Interval.formatRat r.qenumMaxDepthLog2.mid 1}, β={r.beta}, winner={r.winner} [AGPS20 2019/1161 + Kim24 2024/712]" }

def summarizeGNREnum (r : Simulator.GNREnumResult) : AttackSummary :=
  if !r.found then { name := "gnr_enum", found := false, ropLog2 := Interval.point 0, details := "" }
  else
    { name := "gnr_enum"
    , found := true
    , ropLog2 := r.ropLog2
    , details := s!"unpruned: ≈2^{Interval.formatRat r.unprunedLog2.mid 1} (-{Interval.formatRat r.pruningGainBits.mid 1}b), " ++
        s!"ablr21: ≈2^{Interval.formatRat r.ablr21Log2.mid 1}, log2_p={Interval.formatRat r.log2ProbOpt.mid 1}, " ++
        s!"a*={Interval.formatRat r.shapeExpOpt.mid 2}, β={r.beta}, d={r.d}, sim={r.simName} [GNR10 + CN11 2011/570]" }

/-! ### Wave 15: Weak Poly-LWE Analyzer & MLWE Rank-vs-Degree (`k` vs `d`) Concrete Security Trade-Off
    (`CIV16 2016/239` + `Peikert 2016/351` + `AD17 2017/612` + `LPSW19 2019/876` + `BJRW20 2020/1020`) -/

def summarizeWeakPolyLWE (r : Simulator.PolyLWEWeakResult) : AttackSummary :=
  let polyStr :=
    if r.polyConstB ≥ 0 then s!"x^{r.ringDegree}+{r.polyConstB}"
    else s!"x^{r.ringDegree}{r.polyConstB}"
  if !r.vulnerable then
    { name := "poly_lwe_weak"
    , found := false
    , ropLog2 := Interval.point 0
    , details := s!"f(x)={polyStr}, ρ={Interval.formatRat r.rootRadiusRho.mid 4}, " ++
        s!"skew=2^{Interval.formatRat r.log2Skewness.mid 1}, {r.status} [CIV16 2016/239 + Peikert16 2016/351]" }
  else
    { name := "poly_lwe_weak"
    , found := true
    , ropLog2 := r.ropLog2
    , details := s!"f(x)={polyStr}, ρ={Interval.formatRat r.rootRadiusRho.mid 4}, " ++
        s!"skew=2^{Interval.formatRat r.log2Skewness.mid 1}, zero_coords={r.zeroErrorCoords}, " ++
        s!"samples={r.civ16SamplesNeeded}, {r.status} [CIV16 2016/239 + Peikert16 2016/351]" }

/-- One `(moduleRank k, ringDegree d)` row in the **MLWE Rank-vs-Degree Trade-Off Analyzer**
(`AD17 2017/612` + `LPSW19 2019/876` + `BJRW20 2020/1020` + `Ogilvie 2026/279` + `dPT25 2025/2195`). -/
structure MLWERankEntry where
  moduleRank : Nat
  ringDegree : Nat
  usvpLog2 : Interval
  refinedPrimalLog2 : Interval
  rotDualLog2 : Interval
  rotHybridLog2 : Interval
  bestAttackLog2 : Interval
  bestAttackName : String
  classicalReduction : Bool
  idealSvpImmune : Bool
  ad17EqLog2Q : Interval
  ad17NoiseLossBits : Interval
  deriving Repr

/-- Full output of **MLWE Rank-vs-Degree (`k` vs `d`) Concrete Security & Reduction-Tightness Analyzer**
(`mlwe_rank_tradeoff`) sweeping all factorizations `n = k · d` from RLWE (`k = 1`) through MLWE
(`k = 2, 4, …`) to plain LWE (`k = n`)! -/
structure MLWERankTradeoffResult where
  found : Bool
  totalDim : Nat
  entries : List MLWERankEntry
  /-- Tightest concrete attack cost at RLWE (`k = 1, d = n`). -/
  rlweBestLog2 : Interval
  /-- Tightest concrete attack cost at unstructured LWE (`k = n, d = 1`). -/
  lweBestLog2 : Interval
  /-- Concrete structural hardness gap `lweBestLog2 - rlweBestLog2` (bits lost by ring structure). -/
  ringGapBits : Interval
  /-- Minimum module rank `k_cl = ⌈√n⌉` achieving `BJRW20` (`2020/1020`) classical worst-case hardness. -/
  classicalMinRank : Nat
  deriving Repr

/-- **MLWE Rank-vs-Degree (`k` vs `d`) Concrete Security & AD17 Reduction-Tightness Analyzer**:
Sweeps power-of-two factorizations `(k, d)` of `n = k · d` (plus the scheme's native `(k, d)`),
evaluating uSVP, `dPT25` multi-vector `ℓ`-embedding primal (`refined_usvp`), `2026/1400`+`2022/1661`
rotational MS-LSC dual (`rot_dual_ms_lsc`), `2026/366` rotational hybrid (`egv`), `Twisted-PHS`
immunity (`k ≥ 2`), `BJRW20` classical worst-case reduction threshold (`k ≥ d`), and `AD17`
(`2017/612` Cor. 1) MLWE-to-large-modulus-RLWE equivalent modulus `Q_eq = q^k` and error-rate loss! -/
def estimateMLWERankTradeoff (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) : MLWERankTradeoffResult :=
  let p := rawParams.normalize prec
  let empty : MLWERankTradeoffResult :=
    { found := false, totalDim := p.n, entries := [], rlweBestLog2 := Interval.point 0,
      lweBestLog2 := Interval.point 0, ringGapBits := Interval.point 0, classicalMinRank := 1 }
  if p.n < 16 || p.q < 4 then empty
  else
    let uBase := PrimalUSVP.estimate p model none prec
    let usvpI := if uBase.found then uBase.ropLog2 else Interval.point 0
    let log2Q := ratToFloat (Interval.log2 (Interval.ofNat p.q) prec).mid
    -- Collect clean divisors `k | n` from `k = 1` (RLWE) up to `k = n` (unstructured LWE)
    let ks : List Nat := Id.run do
      let mut acc : List Nat := []
      let mut k := 1
      while k ≤ p.n do
        if p.n % k == 0 then
          let d := p.n / k
          -- Keep power-of-two degrees or small ranks / endpoints so sweep stays fast (< 200ms)
          if k == 1 || k == p.n || k == p.moduleRank || (d ≥ 16 && (d &&& (d - 1)) == 0) ||
             (k ≥ 2 && k ≤ 8) then
            acc := acc ++ [k]
        k := if k < 8 then k + 1 else k * 2
      if !acc.contains p.n then acc := acc ++ [p.n]
      return acc.eraseDups
    let toI (v : Float) : Interval :=
      let qv : Rat := (Int.ofNat ((max 0.0 v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
      ⟨qv, qv + 1 / 128⟩
    let evalRank (k : Nat) : MLWERankEntry :=
      let d := p.n / k
      let pK : LWEParams := { p with ringDegree := d, moduleRank := k }
      let refRes := PrimalUSVP.estimateRefinedUSVP pK model defaultPrec
      let refI := if refRes.found then refRes.ropLog2 else usvpI
      let rDualRes :=
        if d > 1 then Dual.estimateDualMSLSC pK none model prec .gsa false true none
        else Dual.estimateDualMSLSC pK none model prec .gsa false false none
      let rDualI := if rDualRes.found then rDualRes.ropLog2 else usvpI
      -- Evaluate `egv` (with ring rotations for `d > 1`, or plain `enhanced_hybrid` for `d = 1`) on sparse secrets
      let rHybI :=
        if p.xs.isSparse p.n then
          let h := PrimalHybrid.estimateEnhancedHybrid pK false false (d > 1) false model prec none
          if h.found then h.ropLog2 else usvpI
        else usvpI
      let (bestI, bestNm) :=
        let c1 := (usvpI, "usvp")
        let c2 := if refI.mid < c1.1.mid then (refI, "refined_usvp") else c1
        let c3 := if rDualI.mid < c2.1.mid then (rDualI, if d > 1 then "rot_dual_ms_lsc" else "dual_ms_lsc") else c2
        if rHybI.mid < c3.1.mid then (rHybI, if d > 1 then "egv" else "enhanced_hybrid") else c3
      -- `AD17` (`2017/612` Cor. 1): MLWE`(k, d, q, α)` → RLWE`(1, d, q^k, α · d^{1/2} · √k)`
      let ad17Log2Q := Float.ofNat k * log2Q
      let ad17Loss := if k == 1 then 0.0 else 0.5 * flLog2 (Float.ofNat (max 1 d)) + 0.5 * flLog2 (Float.ofNat k)
      { moduleRank := k
      , ringDegree := d
      , usvpLog2 := usvpI
      , refinedPrimalLog2 := refI
      , rotDualLog2 := rDualI
      , rotHybridLog2 := rHybI
      , bestAttackLog2 := bestI
      , bestAttackName := bestNm
      , classicalReduction := k ≥ d
      , idealSvpImmune := k ≥ 2
      , ad17EqLog2Q := toI ad17Log2Q
      , ad17NoiseLossBits := toI ad17Loss }
    let entries := ks.map evalRank
    let rlweI := match entries.head? with | some e => e.bestAttackLog2 | none => usvpI
    let lweI := match entries.getLast? with | some e => e.bestAttackLog2 | none => usvpI
    let gapF := max 0.0 (ratToFloat lweI.mid - ratToFloat rlweI.mid)
    let clMinK : Nat := (Float.sqrt (Float.ofNat p.n)).ceil.toUInt64.toNat
    { found := true
    , totalDim := p.n
    , entries
    , rlweBestLog2 := rlweI
    , lweBestLog2 := lweI
    , ringGapBits := toI gapF
    , classicalMinRank := max 1 clMinK }

def summarizeMLWERankTradeoff (r : MLWERankTradeoffResult) : AttackSummary :=
  if !r.found then { name := "mlwe_rank_tradeoff", found := false, ropLog2 := Interval.point 0, details := "" }
  else
    let rowStrs := r.entries.map fun e =>
      let clTag := if e.classicalReduction then "CL" else "Q"
      s!"k={e.moduleRank}×d={e.ringDegree}:2^{Interval.formatRat e.bestAttackLog2.mid 1}({e.bestAttackName},{clTag})"
    { name := "mlwe_rank_tradeoff"
    , found := true
    , ropLog2 := r.rlweBestLog2
    , details := s!"RLWE(k=1): 2^{Interval.formatRat r.rlweBestLog2.mid 1} vs LWE(k={r.totalDim}): 2^{Interval.formatRat r.lweBestLog2.mid 1} " ++
        s!"(ring_gap=-{Interval.formatRat r.ringGapBits.mid 1}b, BJRW20_k_cl≥{r.classicalMinRank}), " ++
        s!"[{String.intercalate "; " rowStrs}] [AD17 2017/612 + LPSW19 2019/876 + BJRW20 2020/1020]" }

/-! ### Wave 16: General-Dual-Lattice Provable FFT (`2026/2186`), Rényi-Divergence Reduction
    Tightener (`BLRSSS15 2015/483` + `Prest 2017/480` + `MTMH19 2019/050`), &
    Ideal Class Group RLWE Analyzer (`Knospe 2026/3149` + `CDPR16 2015/313`) -/

def summarizeProvableDualGenFFT (r : DualProvable.ProvableDualGenFFTResult) : AttackSummary :=
  if !r.found then { name := "dual_provable_gen_fft", found := false, ropLog2 := Interval.point 0, details := "" }
  else
    { name := "dual_provable_gen_fft"
    , found := true
    , ropLog2 := r.ropLog2
    , details := s!"bkz: ≈2^{Interval.formatRat r.bkzLog2.mid 1}, samp: ≈2^{Interval.formatRat r.sampleLog2.mid 1} " ++
        s!"(N: 2^{Interval.formatRat r.log2N.mid 1}, mcmc: 2^{Interval.formatRat r.mcmcLog2.mid 1}), " ++
        s!"fft+enum: ≈2^{Interval.formatRat r.fftGuessLog2.mid 1}, m={r.m}, (n0,n1,n2)=({r.n0},{r.n1},{r.n2}), " ++
        s!"γ={r.gamma}, β={r.beta}, c={Interval.formatRat r.cSep.mid 1}, s={Interval.formatRat r.sParam.mid 4} [LWW26 2026/2186]" }

def summarizeClassGroupRLWE (r : Simulator.ClassGroupRLWEResult) : AttackSummary :=
  if !r.applicable then
    { name := "class_group_rlwe"
    , found := false
    , ropLog2 := Interval.point 0
    , details := s!"m={r.conductor}, φ(m)={r.ringDegree}, rank={r.moduleRank}, h+={r.hPlusEstimate}, " ++
        s!"log2_h-={Interval.formatRat r.log2HMinus.mid 1}, {r.status} [Knospe26 2026/3149 + CDPR16 2015/313]" }
  else
    { name := "class_group_rlwe"
    , found := true
    , ropLog2 := r.ropLog2
    , details := s!"m={r.conductor}, φ(m)={r.ringDegree}, g={r.distinctPrimesG}, sinnott_b={r.sinnottExponentB}, " ++
        s!"h+={r.hPlusEstimate}, log2_h-={Interval.formatRat r.log2HMinus.mid 1}, " ++
        s!"log2_γ_CDPR={Interval.formatRat r.log2CDPRGamma.mid 1} (tgt_gap={Interval.formatRat r.log2TargetGap.mid 1}b), " ++
        s!"{r.status} [Knospe26 2026/3149 + CDPR16 2015/313]" }

/-- Output of the **Rényi-Divergence Concrete Reduction & Noise-Replacement Tightener**
(`BLRSSS15 2015/483` + `Prest 2017/480` + `MTMH19 2019/050`):
Compares order-`a` Rényi divergence against Statistical Distance (TV) for both:
1. Replacing an ideal discrete Gaussian `D_{ℤ,σ}` by the scheme's actual noise `χ_e` (e.g., CBD),
2. Floating-point / relative-error sampler precision `δ = 2^{-b}` across `q_s = 2^{log2Queries}` queries! -/
structure RenyiTightenResult where
  found : Bool
  baseSecurityBits : Interval
  renyiEffSecurityBits : Interval
  sdEffSecurityBits : Interval
  renyiGainOverSDBits : Interval
  optOrderA : Interval
  log2RenyiPerSample : Interval
  sdPerSample : Interval
  precBits : Nat
  log2Queries : Interval
  minPrecRenyiBits : Nat
  minPrecSDBits : Nat
  precSavingsBits : Nat
  precRenyiLossBits : Interval
  deriving Repr

/-- Compute the **Rényi-Divergence Concrete Reduction & Noise-Replacement Tightener**
(`BLRSSS15` ASIACRYPT '15 `2015/483`, `Prest` `2017/480` Lemmas 2–4 & §3.3 Eq. 4, `MTMH19` `2019/050`). -/
def estimateRenyiTightening (rawParams : LWEParams) (precBitsOpt : Option Nat := none)
    (log2Queries : Rat := 64) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) : RenyiTightenResult :=
  let p := rawParams.normalize prec
  let uBase := PrimalUSVP.estimate p model none prec
  let baseBitsF : Float := if uBase.found then ratToFloat uBase.ropLog2.mid else 128.0
  let qLog2F : Float := max 1.0 (ratToFloat log2Queries)
  let precB : Nat := precBitsOpt.getD 53
  -- Part A: Exact 1D discrete Rényi divergence `R_a(χ_e ‖ D_{ℤ,σ})` vs Statistical Distance `SD`
  let (_, margP) := DualProvable.secretMarginalFloat p.xe p.n
  let sigE := max 0.25 (ratToFloat (p.xe.stddevInterval (p.m.getD p.n) prec).mid)
  let twoSig2 := 2.0 * sigE * sigE
  let tailB : Int := Int.ofNat (max 12 ((6.0 * sigE).ceil.toUInt64.toNat))
  let zGauss : Float := Id.run do
    let mut z := 0.0
    let mut v : Int := -tailB
    while v ≤ tailB do
      let vf := Float.ofInt v
      z := z + Float.exp (-(vf * vf) / twoSig2)
      v := v + 1
    return max 1e-30 z
  let gaussProb (v : Int) : Float :=
    let vf := Float.ofInt v
    Float.exp (-(vf * vf) / twoSig2) / zGauss
  let (_sd1D, massPOnQ) : (Float × Float) := Id.run do
    let mut diffSum := 0.0
    let mut qCovered := 0.0
    for (v, pr) in margP do
      let qv := gaussProb v
      diffSum := diffSum + (pr - qv).abs
      qCovered := qCovered + qv
    -- Add missing tail mass of `Q` outside `Supp(P)`
    let missingQ := max 0.0 (1.0 - qCovered)
    return (0.5 * (diffSum + missingQ), 1.0 - missingQ)
  let _ := massPOnQ
  -- Optimize Rényi order `a ∈ (1, ∞)` over exact rational orders, then certify the winning order
  -- and SD/Prest bounds using genuine outward-rounded `Rat` `Interval` enclosures!
  let nSampNat : Nat := p.m.getD p.n
  let nSampF := Float.ofNat nSampNat
  let aCands : List (Rat × Float) :=
    [ (5 / 4, 1.25), (3 / 2, 1.5), (2, 2.0), (3, 3.0), (4, 4.0), (6, 6.0), (8, 8.0)
    , (12, 12.0), (16, 16.0), (24, 24.0), (32, 32.0), (64, 64.0), (128, 128.0), (256, 256.0) ]
  let (_bestRenyiLam, bestARat, _bestLog2Ra) : (Float × Rat × Float) := Id.run do
    let mut bestL := 0.0
    let mut bARat : Rat := 2
    let mut bR := 0.0
    for (aRat, aF) in aCands do
      let sumPow := Id.run do
        let mut s := 0.0
        for (v, pr) in margP do
          if pr > 1e-18 then
            let qv := max 1e-30 (gaussProb v)
            s := s + pr * Float.pow (pr / qv) (aF - 1.0)
        return max 1.0 s
      let log2Ra := flLog2 sumPow / (aF - 1.0)
      let lamEff := max 0.0 (((aF - 1.0) / aF) * baseBitsF - nSampF * log2Ra)
      if lamEff > bestL then
        bestL := lamEff
        bARat := aRat
        bR := log2Ra
    return (bestL, bARat, bR)
  -- Certified outward-rounded `Interval` re-evaluation at `bestARat`!
  let baseI : Interval := if uBase.found then uBase.ropLog2 else Interval.point 128
  let qLog2Rat : Rat := max 1 log2Queries
  let qLog2I : Interval := Interval.point qLog2Rat
  let varEI := p.xe.varianceInterval nSampNat prec
  let twoVarEI : Interval :=
    let raw := Interval.scaleNonneg 2 varEI
    ⟨max (1 / 8) raw.lo, max (1 / 8) raw.hi⟩
  let gaussWeightI (v : Int) : Interval :=
    let v2 := Interval.ofNat (v.natAbs * v.natAbs)
    Interval.exp (Interval.neg (Interval.divPos v2 twoVarEI prec)) prec
  let zGaussI : Interval := Id.run do
    let mut z := Interval.point 0
    let mut v : Int := -tailB
    while v ≤ tailB do
      z := (Interval.add z (gaussWeightI v)).roundOut prec
      v := v + 1
    return ⟨max (1 / (2 ^ 80 : Rat)) z.lo, max (1 / (2 ^ 80 : Rat)) z.hi⟩
  let gaussProbI (v : Int) : Interval :=
    let raw := Interval.divPos (gaussWeightI v) zGaussI prec
    ⟨max (1 / (2 ^ 80 : Rat)) raw.lo, max (1 / (2 ^ 80 : Rat)) raw.hi⟩
  -- Exact rational PMF for standard bounded distributions, falling back to certified rationalized marginal
  let exactMargI : Array (Int × Interval) :=
    match p.xe with
    | .centeredBinomial η =>
      let den : Rat := ((4 ^ η : Nat) : Rat)
      Array.ofFn fun (i : Fin (2 * η + 1)) =>
        let v : Int := (i.val : Int) - (η : Int)
        let pr : Rat := ((choose (2 * η) i.val : Nat) : Rat) / den
        (v, Interval.point pr)
    | .uniform a b =>
      if b < a then #[(0, Interval.point 1)]
      else
        let sz := (b - a + 1).toNat
        let pr : Rat := 1 / (max 1 sz : Rat)
        Array.ofFn fun (i : Fin sz) => (a + (i.val : Int), Interval.point pr)
    | .tUniform b =>
      let lim : Nat := 2 ^ b
      let sz : Nat := 2 * lim + 1
      let pIn : Rat := 1 / ((2 ^ (b + 1) : Nat) : Rat)
      let pEnd : Rat := 1 / ((2 ^ (b + 2) : Nat) : Rat)
      Array.ofFn fun (i : Fin sz) =>
        let v : Int := (i.val : Int) - (lim : Int)
        let pr := if i.val == 0 || i.val == 2 * lim then pEnd else pIn
        (v, Interval.point pr)
    | _ =>
      margP.map fun (v, prF) =>
        let qv : Rat := (Int.ofNat ((max 0.0 prF * 1048576.0).floor.toUInt64.toNat) : Rat) / 1048576
        (v, ⟨qv, qv + 1 / 524288⟩)
  let expA1 : Interval := Interval.point (bestARat - 1)
  let (sumPowI, diffSumI, qCovI) : (Interval × Interval × Interval) := Id.run do
    let mut sPow := Interval.point 0
    let mut dSum := Interval.point 0
    let mut qCov := Interval.point 0
    for (v, pI) in exactMargI do
      let qI := gaussProbI v
      qCov := (Interval.add qCov qI).roundOut prec
      let diff := Interval.sub pI qI
      let absDiff : Interval :=
        if diff.lo ≥ 0 then diff
        else if diff.hi ≤ 0 then Interval.neg diff
        else ⟨0, max (-diff.lo) diff.hi⟩
      dSum := (Interval.add dSum absDiff).roundOut prec
      if pI.hi > 0 then
        let pPos : Interval := ⟨max (1 / (2 ^ 80 : Rat)) pI.lo, max (1 / (2 ^ 80 : Rat)) pI.hi⟩
        let ratio := Interval.divPos pPos qI prec
        let powTerm := Interval.rpow ratio expA1 prec
        sPow := (Interval.add sPow (Interval.mulRound pI powTerm prec)).roundOut prec
    return (⟨max 1 sPow.lo, max 1 sPow.hi⟩, dSum, qCov)
  let missingQI : Interval := ⟨max 0 (1 - qCovI.hi), max 0 (1 - qCovI.lo)⟩
  let sd1DI : Interval := Interval.scaleNonneg (1 / 2) (Interval.add diffSumI missingQI)
  let log2RaI : Interval := Interval.scaleNonneg (1 / (bestARat - 1)) (Interval.log2 sumPowI prec)
  let renyiRaw := Interval.sub
    (Interval.scaleNonneg ((bestARat - 1) / bestARat) baseI)
    (Interval.scaleNonneg (nSampNat : Rat) log2RaI)
  let renyiEffI : Interval := ⟨max 0 renyiRaw.lo, max 0 renyiRaw.hi⟩
  let sdTotRaw := Interval.scaleNonneg (nSampNat : Rat) sd1DI
  let sdTotI : Interval := ⟨min 1 (max 0 sdTotRaw.lo), min 1 (max 0 sdTotRaw.hi)⟩
  let sdEffI : Interval :=
    if sdTotI.hi ≤ 0 then baseI
    else
      let sdPos : Interval := ⟨max (1 / (2 ^ 80 : Rat)) sdTotI.lo, max (1 / (2 ^ 80 : Rat)) sdTotI.hi⟩
      let log2Sd := Interval.log2 sdPos prec
      let totalAdv := RedCostModel.log2Add (Interval.neg baseI) log2Sd prec
      let eff := Interval.neg totalAdv
      ⟨max 0 eff.lo, max 0 eff.hi⟩
  let gainRaw := Interval.sub renyiEffI sdEffI
  let gainI : Interval := ⟨max 0 gainRaw.lo, max 0 gainRaw.hi⟩
  -- Part B: Prest (`2017/480`) Lemma 3 & §3.3 Eq. (4) relative-error precision bound
  let minPrecRenyi : Nat := ((qLog2F + flLog2 (max 2.0 (4.0 * baseBitsF))) / 2.0).ceil.toUInt64.toNat
  let minPrecSD : Nat := (baseBitsF + qLog2F).ceil.toUInt64.toNat
  let precSave : Nat := if minPrecSD > minPrecRenyi then minPrecSD - minPrecRenyi else 0
  let baseClamped : Interval := ⟨max 1 baseI.lo, max 1 baseI.hi⟩
  let log2CompI := Interval.sub (Interval.add qLog2I (Interval.log2 baseClamped prec))
    (Interval.ofNat (2 * precB))
  let compLossI : Interval :=
    if log2CompI.hi < -30 then ⟨0, 1 / (2 ^ 29 : Rat)⟩
    else if log2CompI.lo > 30 then baseI
    else Interval.divPos (Interval.pow2 log2CompI prec) Interval.ln2 prec
  let precLossRaw := Interval.add (Interval.point (1 / 2)) compLossI
  let precLossI : Interval := ⟨min baseI.lo precLossRaw.lo, min baseI.hi precLossRaw.hi⟩
  { found := true
  , baseSecurityBits := baseI
  , renyiEffSecurityBits := renyiEffI
  , sdEffSecurityBits := sdEffI
  , renyiGainOverSDBits := gainI
  , optOrderA := Interval.point bestARat
  , log2RenyiPerSample := log2RaI
  , sdPerSample := sd1DI
  , precBits := precB
  , log2Queries := qLog2I
  , minPrecRenyiBits := minPrecRenyi
  , minPrecSDBits := minPrecSD
  , precSavingsBits := precSave
  , precRenyiLossBits := precLossI }

def summarizeRenyiTightening (r : RenyiTightenResult) : AttackSummary :=
  if !r.found then { name := "renyi_loss", found := false, ropLog2 := Interval.point 0, details := "" }
  else
    { name := "renyi_loss"
    , found := true
    , ropLog2 := r.renyiEffSecurityBits
    , details := s!"base=2^{Interval.formatRat r.baseSecurityBits.mid 1}, " ++
        s!"renyi_eff=2^{Interval.formatRat r.renyiEffSecurityBits.mid 1} (vs_SD=2^{Interval.formatRat r.sdEffSecurityBits.mid 1}, " ++
        s!"gain=+{Interval.formatRat r.renyiGainOverSDBits.mid 1}b, a*={Interval.formatRat r.optOrderA.mid 1}, " ++
        s!"log2_Ra={Interval.formatRat r.log2RenyiPerSample.mid 4}, sd1={Interval.formatRat r.sdPerSample.mid 4}), " ++
        s!"Prest_prec(Q=2^{Interval.formatRat r.log2Queries.mid 0}): {r.minPrecRenyiBits}b vs SD {r.minPrecSDBits}b " ++
        s!"(saves {r.precSavingsBits}b, loss@{r.precBits}b={Interval.formatRat r.precRenyiLossBits.mid 2}b) " ++
        s!"[BLRSSS15 2015/483 + Prest17 2017/480 + MTMH19 2019/050]" }

end FormalProof4FHE.LWE.Estimator
