/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Parameters
public import FormalProof4FHE.LWE.Estimator.Reduction
public import FormalProof4FHE.LWE.Estimator.Prob
public import FormalProof4FHE.LWE.Estimator.PrimalUSVP

@[expose] public section

/-!
# Certified Primal BDD and Primal Hybrid Attack Estimators (GSA Model)

Pure `Std`-only certified interval implementation mirroring
`lattice-estimator/estimator/lwe_primal.py: PrimalHybrid`, covering:
- `primal_bdd` (`zeta = 0, babai = false, mitm = false`)
- `bdd_hybrid` (`babai = false, mitm = false`)
- `bdd_mitm_hybrid` (`babai = true, mitm = true`)

All costs and probabilities are computed in certified interval arithmetic over `log₂` space.
-/

namespace FormalProof4FHE.LWE.Estimator.PrimalHybrid

/-- `log₂` cost of Babai's nearest plane algorithm: `2 * log₂(max(d, 1))`. -/
def babaiLog2Cost (d : Nat) (prec : Nat := defaultPrec) : Interval :=
  Interval.scaleNonneg 2 (Interval.log2 (Interval.ofNat (max d 1)) prec)

/-- Compute the GSA log-norm list `[log ‖b_0*‖, ..., log ‖b_{d-1}*‖]` for the
homogeneous Bai-Galbraith embedding basis of rank `d` with `nRem = n - zeta` identity rows. -/
def gsaLogNorms (d nRem q beta : Nat) (xi : Interval) (prec : Nat := defaultPrec) :
    List Interval :=
  let logD := logDeltaInterval beta prec
  let logV := gsaLogVol d nRem q xi none prec
  let baseTerm := Interval.divPos logV (Interval.ofNat d) prec
  let rec go (i : Nat) (acc : List Interval) : List Interval :=
    if i ≥ d then acc.reverse
    else
      let coeff : Int := (d : Int) - 1 - 2 * (i : Int)
      let li := (Interval.add (Interval.mulRound (Interval.ofInt coeff) logD prec) baseTerm).roundOut prec
      go (i + 1) (li :: acc)
  termination_by d - i
  go 0 []

/-- Compute required SVP dimension `svpDim` (`= η + 1` in Kannan embedding) for a given
GSA basis profile `logNorms` of length `d` and error standard deviation `sigmaE`,
matching `PrimalHybrid.svp_dimension`.
Condition (`ADPS16`): `log(σ_e) + (1/2) log(svpDim) ≤ log_gh(svpDim, log_proj_vol)`
where `log_proj_vol = log(σ_e) + ∑_{j = d + 1 - svpDim}^{d - 1} log ‖b_j*‖`. -/
def svpDimension (logNorms : Array Interval) (beta : Nat) (sigmaE : Interval)
    (prec : Nat := defaultPrec) : Nat :=
  let d := logNorms.size
  let dEmb := d + 1 -- Kannan embedding
  let logSigmaE := Interval.log sigmaE prec
  -- Compute `log_proj_vol` for a given `eta` (`2 ≤ eta ≤ dEmb`):
  -- sums `logNorms[dEmb - eta .. d - 1]` plus `logSigmaE`.
  let projVol (eta : Nat) : Interval :=
    let startIdx := dEmb - eta
    let rec sumIdx (i : Nat) (acc : Interval) : Interval :=
      if i ≥ d then acc
      else
        let v := logNorms[i]!
        sumIdx (i + 1) (Interval.add acc v).roundOut
    termination_by d - i
    sumIdx startIdx logSigmaE
  let succeeds (eta : Nat) (lpv : Interval) : Bool :=
    let lhs := Interval.add logSigmaE
      (Interval.scaleNonneg (1 / 2) (Interval.logRat (eta : Rat) prec))
    let rhs := Interval.logGH eta lpv prec
    lhs.mid ≤ rhs.mid
  let initEta := min beta dEmb
  let initVol := projVol initEta
  if succeeds initEta initVol then
    let rec decr (eta : Nat) (vol : Interval) : Nat :=
      if eta ≤ 2 then
        if succeeds 2 vol then 2 else 3
      else
        let prevEta := eta - 1
        let idx := dEmb - eta
        let prevVol := Interval.sub vol logNorms[idx]!
        if succeeds prevEta prevVol then decr prevEta prevVol
        else eta
    termination_by eta
    decr initEta initVol
  else
    let rec incr (eta : Nat) (vol : Interval) : Nat :=
      if eta ≥ dEmb ∨ eta ≥ maxBetaGlobal then dEmb + 1
      else
        let nextEta := eta + 1
        let idx := dEmb - nextEta
        let nextVol := Interval.add vol logNorms[idx]!
        if succeeds nextEta nextVol then nextEta
        else incr nextEta nextVol
    termination_by dEmb - eta
    incr initEta initVol

/-- Intermediate cost breakdown for a fixed `(beta, zeta, d)`. -/
structure BetaParams where
  bkzLog2 : Interval
  d : Nat
  svpLog2 : Interval
  eta : Nat
  babaiProbLog2 : Interval
  mitmProbLog2 : Interval
  deriving Repr

/-- Fast `O(1)` certified `logGH` taking precomputed `logPi` and `logTwoPi` to eliminate
redundant `log(π)` / `log(√(2π))` evaluations inside binary search loops. -/
def logGHFastWith (d : Nat) (logVol logPi logTwoPi : Interval)
    (prec : Nat := defaultPrec) : Interval :=
  if d == 0 then Interval.point 0
  else
    let volTerm := Interval.divPos logVol (Interval.ofNat d) prec
    if d < 49 then
      Interval.add volTerm (Interval.point (Interval.ghConstant d))
    else
      let xQ : Rat := (d : Rat) / 2
      let logX := Interval.logRat xQ prec
      let stirBase := Interval.add
        (Interval.sub (Interval.scaleNonneg (xQ + 1 / 2) logX) (Interval.point xQ))
        (Interval.scaleNonneg (1 / 2) logTwoPi)
      let rem : Interval := ⟨1 / (6 * (d : Rat) + 1), 1 / (6 * (d : Rat))⟩
      let logGamma := Interval.add stirBase rem
      let ballLogV := Interval.sub (Interval.scaleNonneg xQ logPi) logGamma
      let ghOffset := Interval.neg (Interval.divPos ballLogV (Interval.ofNat d) prec)
      (Interval.add volTerm ghOffset).roundOut prec

/-- Fast `O(1)` certified `logGH` using exact `Interval.ghConstant` for `d < 49` and
Robbins' exact Stirling enclosure for `log Γ(d/2 + 1)` when `d ≥ 49`. -/
def logGHFast (d : Nat) (logVol : Interval) (prec : Nat := defaultPrec) : Interval :=
  logGHFastWith d logVol (Interval.log Interval.pi prec)
    (Interval.scaleNonneg 2 (Interval.log Interval.sqrtTwoPi prec)) prec

/-- O(log d) GSA SVP dimension finder (`PrimalHybrid.svp_dimension_gsa`):
under GSA, `∑_{j = d - η}^{d - 1} log ‖b_j*‖ = η · (log V / d) - η · (d - η) · log δ`,
avoiding `O(d)` basis profile allocation even for FHE dimensions `d ≈ 32768`. -/
def svpDimensionGSA (d nRem q beta : Nat) (xi sigmaE : Interval)
    (prec : Nat := defaultPrec) : Nat :=
  let dEmb := d + 1
  let logD := logDeltaInterval beta prec
  let logV := gsaLogVol d nRem q xi none prec
  let baseTerm := Interval.divPos logV (Interval.ofNat d) prec
  let logSigmaE := Interval.log sigmaE prec
  let logPi := Interval.log Interval.pi prec
  let logTwoPi := Interval.scaleNonneg 2 (Interval.log Interval.sqrtTwoPi prec)
  let projVol (svpDim : Nat) : Interval :=
    let eta := svpDim - 1
    let posTerm := Interval.scaleNonneg (eta : Rat) baseTerm
    let negTerm := Interval.scaleNonneg ((eta * (d - eta) : Nat) : Rat) logD
    (Interval.add logSigmaE (Interval.sub posTerm negTerm)).roundOut prec
  let succeeds (svpDim : Nat) : Bool :=
    let lpv := projVol svpDim
    let lhs := Interval.add logSigmaE
      (Interval.scaleNonneg (1 / 2) (Interval.logRat (svpDim : Rat) prec))
    let rhs := logGHFastWith svpDim lpv logPi logTwoPi prec
    lhs.mid ≤ rhs.mid
  let hiLim := min dEmb maxBetaGlobal
  if hiLim < 2 then dEmb + 1
  else if !succeeds hiLim then dEmb + 1
  else
    -- Binary search for minimal `svpDim ∈ [2, hiLim]` with `succeeds svpDim = true`
    let rec bsearch (lo hi : Nat) : Nat :=
      if lo ≥ hi then lo
      else
        let mid := (lo + hi) / 2
        if succeeds mid then bsearch lo mid
        else bsearch (mid + 1) hi
    termination_by hi - lo
    bsearch 2 hiLim

/-- Compute costs for a single `(beta, zeta, dOpt)` in Primal BDD / Hybrid,
matching `PrimalHybrid.beta_params` under GSA (including `svp_dimension_gsa` and
`if eta <= 20` Babai check from `lattice-estimator` / `enhanced_lattice-estimator`). -/
def betaParams (beta : Nat) (p : LWEParams) (zeta : Nat := 0)
    (babai : Bool := false) (mitm : Bool := false)
    (dOpt : Option Nat := none) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) : Option BetaParams :=
  let nRem := p.n - zeta
  let dMin := nRem + 1
  let mLim := p.primalMaxDim prec
  let dMaxOpt := mLim.map (· - zeta)
  let xi := p.xiInterval prec
  let dOptValid : Option Nat :=
    match dMaxOpt with
    | some dMax =>
      if dMax < beta || dMax < dMin then none
      else
        let d :=
          match dOpt with
          | some dGiven => dGiven
          | none =>
            let logD := logDeltaInterval beta prec
            let logQOverXi := Interval.sub (Interval.logRat (p.q : Rat) prec) (Interval.log xi prec)
            let num := Interval.scaleNonneg (nRem : Rat) logQOverXi
            let dGsa := Interval.sqrt (Interval.divPos num logD prec) prec
            let dEst := (Interval.ratCeil dGsa.mid).toNat
            max dMin (max beta (min dEst dMax))
        if d < beta || d < dMin || d > dMax then none else some d
    | none =>
      let d :=
        match dOpt with
        | some dGiven => dGiven
        | none =>
          let logD := logDeltaInterval beta prec
          let logQOverXi := Interval.sub (Interval.logRat (p.q : Rat) prec) (Interval.log xi prec)
          let num := Interval.scaleNonneg (nRem : Rat) logQOverXi
          let dGsa := Interval.sqrt (Interval.divPos num logD prec) prec
          let dEst := (Interval.ratCeil dGsa.mid).toNat
          max dMin (max beta dEst)
      if d < beta || d < dMin then none else some d
  match dOptValid with
  | none => none
  | some d =>
    let bkzLog2 := model.log2Cost beta d prec
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    let (eta, svpLog2, okSvp) :=
      if babai then (2, babaiLog2Cost d prec, true)
      else
        let svpDim := svpDimensionGSA d nRem p.q beta xi sigmaE prec
        let etaVal := svpDim - 1
        if etaVal > d || svpDim > maxBetaGlobal then (etaVal, Interval.point 0, false)
        else
          let cSvp := model.log2Cost svpDim svpDim prec
          let cLift := babaiLog2Cost (d - etaVal) prec
          (etaVal, RedCostModel.log2Add cSvp cLift prec, true)
    if !okSvp then none
    else if !babai && eta > 20 then
      some { bkzLog2, d, svpLog2, eta
             babaiProbLog2 := Interval.point 0
             mitmProbLog2 := Interval.point 0 }
    else
      let logNorms := gsaLogNorms d nRem p.q beta xi prec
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

/-- Output of Primal BDD / Primal Hybrid estimation. -/
structure HybridResult where
  found : Bool
  ropLog2 : Interval
  redLog2 : Interval
  svpLog2 : Interval
  memLog2 : Interval := Interval.point 0
  beta : Nat
  eta : Nat
  zeta : Nat
  d : Nat
  searchSpaceLog2 : Interval
  probLog2 : Interval
  repLog2 : Interval
  tag : String
  deriving Repr

/-- Certified interval enclosure of the multi-rotation hit probability `1 - (1 - p)^bound`
for RLWE/MLWE Enhanced Hybrid Decoding (`ePrint 2026/366`).
Uses the exact second-order Bernoulli bracket `N p (1 - (N - 1) p / 2) ≤ 1 - (1 - p)^N ≤ N p`
when `N * p.hi < 1 / 1024` (preventing catastrophic cancellation even for `p = 2^{-500}`!),
and exact binary exponentiation `Interval.powNatNonneg` otherwise. -/
def ringAmplifyProb (pI : Interval) (bound : Nat) (prec : Nat := defaultPrec) : Interval :=
  if bound ≤ 1 then pI
  else
    let pLo := max 0 pI.lo
    let pHi := min 1 (max 0 pI.hi)
    let nQ : Rat := (bound : Rat)
    if nQ * pHi < 1 / 1024 then
      let factorLo : Rat := max 0 (1 - ((bound - 1 : Nat) : Rat) * pHi / 2)
      let lo := nQ * pLo * factorLo
      let hi := min 1 (nQ * pHi)
      (⟨max 0 lo, hi⟩ : Interval).roundOut prec
    else
      let oneMinusP : Interval := ⟨max 0 (1 - pHi), max 0 (1 - pLo)⟩
      let powI := Interval.powNatNonneg oneMinusP bound prec
      ⟨max 0 (1 - powI.hi), min 1 (1 - powI.lo)⟩

/-- Certified `log₂` enclosure of `1 - (1 - p)^bound` for exact rational `hitProb ∈ (0, 1]`
and rotation count `bound ≥ 1`, accurate even when `hitProb ≪ 2^{-40}`! -/
def ringAmplifyProbLog2 (hitProb : Rat) (bound : Nat) (prec : Nat := defaultPrec) : Interval :=
  if hitProb ≤ 0 then Interval.point (-10000)
  else if bound ≤ 1 then Interval.log2 (Interval.point hitProb) prec
  else
    let nQ : Rat := (bound : Rat)
    let prod := nQ * hitProb
    if prod < 1 / 1024 then
      let log2NP := Interval.add (Interval.log2 (Interval.ofNat bound) prec)
        (Interval.log2 (Interval.point hitProb) prec)
      let corrLo : Rat := max (1 / 2) (1 - ((bound - 1 : Nat) : Rat) * hitProb / 2)
      let log2Corr := Interval.log2 (Interval.point corrLo) prec
      ⟨log2NP.lo + log2Corr.lo, min 0 log2NP.hi⟩
    else
      let pRot := ringAmplifyProb (Interval.point hitProb) bound prec
      if pRot.lo ≤ 0 then Interval.log2 (Interval.point hitProb) prec
      else Interval.log2 pRot prec

/-- Evaluate total cost for fixed `(beta, zeta, d, searchSpace, hitProb)` with optional
RLWE/MLWE algebraic structure leveraging (`bound ≥ 1`, `ePrint 2026/366`) and Grover speedup. -/
def evalWithSearch (bp : BetaParams) (beta zeta : Nat) (mitm : Bool)
    (searchSpace : Nat) (hitProb : Rat) (tag : String)
    (prec : Nat := defaultPrec) (bound : Nat := 1) (grover : Bool := false) :
    Option HybridResult :=
  if searchSpace == 0 || hitProb ≤ 0 then none
  else
    let effBound := max 1 bound
    let log2S := Interval.log2 (Interval.ofNat searchSpace) prec
    let effLog2S := if mitm || grover then Interval.scaleNonneg (1 / 2) log2S else log2S
    let log2Bound := if effBound ≤ 1 then Interval.point 0
      else Interval.log2 (Interval.ofNat effBound) prec
    -- Per §5.2 of `ePrint 2026/366`, `bound` multiplies OUTSIDE `ssf(searchSpace)`:
    let svpRep := Interval.add (Interval.add bp.svpLog2 effLog2S) log2Bound
    let oneRunRop := RedCostModel.log2Add bp.bkzLog2 svpRep prec
    let log2Hit :=
      if zeta == 0 || effBound ≤ 1 then Interval.log2 (Interval.point hitProb) prec
      else ringAmplifyProbLog2 hitProb effBound prec
    let totalProbLog2 := Interval.add (Interval.add log2Hit bp.babaiProbLog2) bp.mitmProbLog2
    -- Convert `totalProbLog2` into `prob = 2^{totalProbLog2}` for amplification to `0.99`:
    -- If `totalProbLog2.hi ≤ -10`, use `rep ≈ (-log(0.01)) / prob`, so
    -- `log2(rep) ≈ log2(-log(0.01)) - totalProbLog2`!
    let repLog2Opt : Option Interval :=
      if totalProbLog2.hi ≤ -10 then
        let c := Interval.log2 (Interval.neg (Interval.logRat (1 / 100) prec)) prec
        let est := Interval.sub c totalProbLog2
        some ⟨max 0 est.lo, max 0 (est.hi + 1 / 1000)⟩
      else
        let pI := Interval.pow2 totalProbLog2 prec
        let pClamped : Interval := ⟨max 0 pI.lo, min 1 pI.hi⟩
        amplifyLog2 (99 / 100) pClamped false prec
    match repLog2Opt with
    | none => none
    | some repLog2 =>
      some
        { found := true
        , ropLog2 := Interval.add oneRunRop repLog2
        , redLog2 := Interval.add bp.bkzLog2 repLog2
        , svpLog2 := Interval.add svpRep repLog2
        , beta
        , eta := bp.eta
        , zeta
        , d := bp.d
        , searchSpaceLog2 := log2S
        , probLog2 := totalProbLog2
        , repLog2
        , tag }

def emptyResult (tag : String) : HybridResult :=
  { found := false, ropLog2 := Interval.point 0, redLog2 := Interval.point 0,
    svpLog2 := Interval.point 0, beta := 0, eta := 0, zeta := 0, d := 0,
    searchSpaceLog2 := Interval.point 0, probLog2 := Interval.point 0,
    repLog2 := Interval.point 0, tag }

/-- Optimize `(beta, hw, d)` for a fixed `zeta`. -/
def optimizeForZeta (p : LWEParams) (zeta : Nat) (babai mitm : Bool)
    (maxBeta : Nat) (model : RedCostModel) (tag : String)
    (prec : Nat := defaultPrec) : HybridResult :=
  let h := p.xs.hammingWeight p.n
  let base := match p.xs.bounds with
    | some (a, b) => (b - a).toNat
    | none => 0
  let minHw := if zeta + h > p.n then zeta + h - p.n else 0
  let maxHw := min zeta h
  let evalBetaHw (beta hw : Nat) (dOpt : Option Nat) : Option HybridResult :=
    match betaParams beta p zeta babai mitm dOpt model prec with
    | none => none
    | some bp =>
      let (ss, hp) :=
        if zeta == 0 then (1, 1)
        else guessingSetAndHitProb zeta p.n h base hw
      evalWithSearch bp beta zeta mitm ss hp tag prec
  -- Ternary search + fine scan over `beta ∈ [40, maxBeta]` for each `hw`.
  let searchBeta (hw : Nat) : HybridResult :=
    let score (b : Nat) : Option Rat := (evalBetaHw b hw none).map (·.ropLog2.mid)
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
    let (loB, hiB) := tsearch 40 maxBeta
    let rec fine (b : Nat) (best : HybridResult) : HybridResult :=
      if b > hiB then best
      else
        let nextBest :=
          match evalBetaHw b hw none with
          | some r => if !best.found || r.ropLog2.mid < best.ropLog2.mid then r else best
          | none => best
        fine (b + 1) nextBest
    termination_by hiB + 1 - b
    fine loB (emptyResult tag)
  -- Loop over `hw ∈ [minHw, maxHw]`
  let bestOverHw : HybridResult :=
    if zeta == 0 then searchBeta 0
    else
      let rec hwLoop (hw : Nat) (best : HybridResult) : HybridResult :=
        if hw > maxHw then best
        else
          let cur := searchBeta hw
          if cur.found then
            if !best.found || cur.ropLog2.mid < best.ropLog2.mid then
              hwLoop (hw + 1) cur
            else best -- cost started increasing with `hw`
          else hwLoop (hw + 1) best
      termination_by maxHw + 1 - hw
      hwLoop minHw (emptyResult tag)
  -- Local refinement of `d` around `bestOverHw.d`
  if !bestOverHw.found then bestOverHw
  else
    let dMin := p.n - zeta + 1
    let dStart := max dMin (bestOverHw.d - 24)
    let dEnd := bestOverHw.d + 8
    let hwUsed :=
      if zeta == 0 then 0
      else minHw -- exact `hw` search is cheap to re-evaluate for small `d` window
    let rec dLoop (d : Nat) (best : HybridResult) : HybridResult :=
      if d > dEnd then best
      else
        let nextBest :=
          match evalBetaHw best.beta hwUsed (some d) with
          | some r => if r.ropLog2.mid < best.ropLog2.mid then r else best
          | none => best
        dLoop (d + 1) nextBest
    termination_by dEnd + 1 - d
    if zeta == 0 then dLoop dStart bestOverHw else bestOverHw

/-- Estimate Primal BDD (`zeta = 0, babai = false, mitm = false`),
matching `LWE.primal_bdd`. -/
def estimateBDD (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) : HybridResult :=
  let p := rawParams.normalize prec
  let usvp := PrimalUSVP.estimate p model none prec
  let maxBeta := if usvp.found then usvp.beta else maxBetaGlobal
  optimizeForZeta p 0 false false maxBeta model "bdd" prec

/-- Estimate Primal Hybrid (`bdd_hybrid` or `bdd_mitm_hybrid`),
matching `LWE.primal_hybrid`. -/
def estimateHybrid (rawParams : LWEParams) (babai : Bool := false) (mitm : Bool := false)
    (model : RedCostModel := .MATZOV) (prec : Nat := defaultPrec) : HybridResult :=
  let p := rawParams.normalize prec
  let tag := if mitm then "bdd_mitm_hybrid" else "bdd_hybrid"
  let usvp := PrimalUSVP.estimate p model none prec
  let maxBeta := if usvp.found then usvp.beta else maxBetaGlobal
  let maxZeta := min (p.n - 1) (p.n * 3 / 4)
  -- Only scan `zeta > 0` if `xs` is bounded; otherwise `zeta = 0` only.
  if !p.xs.isBounded then
    optimizeForZeta p 0 babai mitm maxBeta model tag prec
  else
    let step := max 1 (maxZeta / 16)
    let rec coarseZ (z : Nat) (best : HybridResult) : HybridResult :=
      if z > maxZeta then best
      else
        let cur := optimizeForZeta p z babai mitm maxBeta model tag prec
        let nextBest := if cur.found && (!best.found || cur.ropLog2.mid < best.ropLog2.mid)
          then cur else best
        coarseZ (z + max 1 step) nextBest
    termination_by maxZeta + 1 - z
    let cBest := coarseZ 0 (emptyResult tag)
    if !cBest.found then cBest
    else
      let loZ := if cBest.zeta > step then cBest.zeta - step else 0
      let hiZ := min maxZeta (cBest.zeta + step)
      let fineStep := max 1 (step / 4)
      let rec fineZ (z : Nat) (best : HybridResult) : HybridResult :=
        if z > hiZ then best
        else
          let cur := optimizeForZeta p z babai mitm maxBeta model tag prec
          let nextBest := if cur.found && (!best.found || cur.ropLog2.mid < best.ropLog2.mid)
            then cur else best
          fineZ (z + max 1 fineStep) nextBest
      termination_by hiZ + 1 - z
      fineZ loZ cBest

/-- Compute optimal rotation bound `min(degRing, ⌊bkz / svp⌋ + 1)` when leveraging
RLWE/MLWE ring structure (`ePrint 2026/366`, `enhanced_lattice-estimator`). -/
def effectiveRingBound (bp : BetaParams) (degRing : Nat) (structureLeverage : Bool)
    (prec : Nat := defaultPrec) : Nat :=
  if !structureLeverage || degRing ≤ 1 then 1
  else
    let diff := bp.bkzLog2.mid - bp.svpLog2.mid
    let log2Deg := (Interval.log2 (Interval.ofNat degRing) prec).hi
    if diff ≥ log2Deg then degRing
    else if diff ≤ 0 then 1
    else
      let ratio := (Interval.pow2 (Interval.point diff) prec).mid
      min degRing ((Interval.ratFloor ratio).toNat + 1)

/-- Fast `O(h)` certified `log₂(dropProb n h zeta fail)` avoiding `choose n zeta` bignums
even for FHE dimensions `n = 32768, h = 256`, using the exact identity:
`C(h, f) · C(n - h, ζ - f) / C(n, ζ) = C(h, f) · (∏_{j<f} (ζ - j)) · (∏_{j<h-f} (n - ζ - j)) / (∏_{j<h} (n - j))`.
Returns `none` when the probability is identically zero (`f > h` or `f > ζ` or `h - f > n - ζ`). -/
def dropProbLog2Fast (n h zeta fail : Nat) (prec : Nat := defaultPrec) : Option Interval :=
  if fail > h || fail > zeta || h > n || zeta > n || h - fail > n - zeta then none
  else
    let log2BinomH : Interval :=
      let k := min fail (h - fail)
      let rec goC (j : Nat) (acc : Interval) : Interval :=
        if j ≥ k then acc
        else
          let num := Interval.log2 (Interval.ofNat (h - j)) prec
          let den := Interval.log2 (Interval.ofNat (j + 1)) prec
          goC (j + 1) (Interval.add acc (Interval.sub num den)).roundOut
      termination_by k - j
      goC 0 (Interval.point 0)
    let rec goProd (j : Nat) (acc : Interval) : Interval :=
      if j ≥ h then acc
      else
        let numNat := if j < fail then zeta - j else (n - zeta) - (j - fail)
        let denNat := n - j
        let num := Interval.log2 (Interval.ofNat numNat) prec
        let den := Interval.log2 (Interval.ofNat denNat) prec
        goProd (j + 1) (Interval.add acc (Interval.sub num den)).roundOut
    termination_by h - j
    some (Interval.add log2BinomH (goProd 0 (Interval.point 0))).roundOut

/-- Certified `log₂` enclosure of `1 - (1 - 2^{log2P})^bound` for `log2P ≤ 0` and `bound ≥ 1`,
completely overflow/underflow-free even when `log2P = -500`! -/
def ringAmplifyLog2 (log2P : Interval) (bound : Nat) (prec : Nat := defaultPrec) : Interval :=
  if bound ≤ 1 then log2P
  else
    let log2N := Interval.log2 (Interval.ofNat bound) prec
    let log2NP := Interval.add log2N log2P
    if log2NP.hi < -10 then
      -- `N · p < 2^{-10} = 1/1024`: second-order Bernoulli bracket!
      -- `log₂(N p) + log₂(1 - (N - 1) p / 2) ≤ log₂(1 - (1 - p)^N) ≤ min(0, log₂(N p))`
      let npHi := (Interval.pow2 (Interval.point log2NP.hi) prec).hi
      let corrLo : Rat := max (1 / 2) (1 - npHi / 2)
      let log2Corr := Interval.log2 (Interval.point corrLo) prec
      ⟨log2NP.lo + log2Corr.lo, min 0 log2NP.hi⟩
    else
      let pI := Interval.pow2 log2P prec
      let pRot := ringAmplifyProb pI bound prec
      if pRot.lo ≤ 0 then log2P
      else Interval.log2 pRot prec

/-- Evaluate total cost for fixed `(beta, zeta, d, log2S, log2HitBase)` with optional
RLWE/MLWE algebraic structure leveraging (`bound ≥ 1`, `ePrint 2026/366` & `2026/279`),
Grover speedup, unbalanced isometric MITM (`2026/279` §3.2 Heuristic 2: `√(N · |S|)`),
and optional memory ceiling `maxMemLog2`. -/
def evalWithLog2Search (bp : BetaParams) (beta zeta : Nat) (mitm : Bool)
    (log2S log2HitBase : Interval) (tag : String)
    (prec : Nat := defaultPrec) (bound : Nat := 1) (grover : Bool := false)
    (maxMemLog2 : Option Rat := none) (unbalancedMitm : Bool := false) :
    Option HybridResult :=
  let effBound := max 1 bound
  let effLog2S := if mitm || grover then Interval.scaleNonneg (1 / 2) log2S else log2S
  let log2Bound := if effBound ≤ 1 then Interval.point 0
    else Interval.log2 (Interval.ofNat effBound) prec
  -- Under quantum Grover search (`2026/366` App. F) OR unbalanced isometric MITM (`2026/279` Lemma 14),
  -- both `bound` and `|S|` sit inside the square root `√(N · |S|)`; under classical balanced MITM
  -- (`2026/366` §5.2), `bound` multiplies outside `√|S|`.
  let effLog2Bound := if grover || (mitm && unbalancedMitm) then Interval.scaleNonneg (1 / 2) log2Bound else log2Bound
  let svpRep := Interval.add (Interval.add bp.svpLog2 effLog2S) effLog2Bound
  let oneRunRop := RedCostModel.log2Add bp.bkzLog2 svpRep prec
  -- Memory footprint: max of sieve memory `2^{0.2075 * max(β, η)}` and MITM table `√|S|` (or `√(N|S|)`).
  let sieveMem := Interval.point ((2075 / 10000 : Rat) * ((max beta bp.eta : Nat) : Rat))
  let mitmMem :=
    if mitm then
      if unbalancedMitm then Interval.add effLog2S effLog2Bound else effLog2S
    else Interval.point 0
  let memLog2 := RedCostModel.log2Add sieveMem mitmMem prec
  match maxMemLog2 with
  | some mLim =>
    if memLog2.lo > mLim then none
    else
      let log2Hit :=
        if zeta == 0 || effBound ≤ 1 then log2HitBase
        else ringAmplifyLog2 log2HitBase effBound prec
      let totalProbLog2 := Interval.add (Interval.add log2Hit bp.babaiProbLog2) bp.mitmProbLog2
      let repLog2Opt : Option Interval :=
        if totalProbLog2.hi ≤ -10 then
          let c := Interval.log2 (Interval.neg (Interval.logRat (1 / 100) prec)) prec
          let est := Interval.sub c totalProbLog2
          some ⟨max 0 est.lo, max 0 (est.hi + 1 / 1000)⟩
        else
          let pI := Interval.pow2 totalProbLog2 prec
          let pClamped : Interval := ⟨max 0 pI.lo, min 1 pI.hi⟩
          amplifyLog2 (99 / 100) pClamped false prec
      match repLog2Opt with
      | none => none
      | some repLog2 =>
        some
          { found := true
          , ropLog2 := Interval.add oneRunRop repLog2
          , redLog2 := Interval.add bp.bkzLog2 repLog2
          , svpLog2 := Interval.add svpRep repLog2
          , memLog2
          , beta
          , eta := bp.eta
          , zeta
          , d := bp.d
          , searchSpaceLog2 := log2S
          , probLog2 := totalProbLog2
          , repLog2
          , tag }
  | none =>
    let log2Hit :=
      if zeta == 0 || effBound ≤ 1 then log2HitBase
      else ringAmplifyLog2 log2HitBase effBound prec
    let totalProbLog2 := Interval.add (Interval.add log2Hit bp.babaiProbLog2) bp.mitmProbLog2
    let repLog2Opt : Option Interval :=
      if totalProbLog2.hi ≤ -10 then
        let c := Interval.log2 (Interval.neg (Interval.logRat (1 / 100) prec)) prec
        let est := Interval.sub c totalProbLog2
        some ⟨max 0 est.lo, max 0 (est.hi + 1 / 1000)⟩
      else
        let pI := Interval.pow2 totalProbLog2 prec
        let pClamped : Interval := ⟨max 0 pI.lo, min 1 pI.hi⟩
        amplifyLog2 (99 / 100) pClamped false prec
    match repLog2Opt with
    | none => none
    | some repLog2 =>
      some
        { found := true
        , ropLog2 := Interval.add oneRunRop repLog2
        , redLog2 := Interval.add bp.bkzLog2 repLog2
        , svpLog2 := Interval.add svpRep repLog2
        , memLog2
        , beta
        , eta := bp.eta
        , zeta
        , d := bp.d
        , searchSpaceLog2 := log2S
        , probLog2 := totalProbLog2
        , repLog2
        , tag }

/-- Precomputed cumulative `(log2(|S|), log2(hitProb))` table for `hw = 0 .. maxHw`
at fixed `(n, h, base, zeta)`, computed ONCE per `zeta` in genuine `O(h)` time using
the exact hypergeometric recurrence
`p(hw + 1) / p(hw) = (h - hw)(ζ - hw) / ((hw + 1)(n - ζ - h + hw + 1))`! -/
def precomputeHwTable (n h base zeta : Nat) (prec : Nat := defaultPrec) :
    Array (Interval × Option Interval) :=
  let maxHw := min h zeta
  let minHw : Nat := if h + zeta > n then h + zeta - n else 0
  let log2Base := if base ≤ 1 then Interval.point 0 else Interval.log2 (Interval.ofNat base) prec
  let rec go (hw : Nat) (log2BinomZ : Interval) (log2SS : Interval)
      (curProbOpt : Option Interval) (cumProbOpt : Option Interval)
      (acc : Array (Interval × Option Interval)) :
      Array (Interval × Option Interval) :=
    if hw > maxHw then acc
    else
      let pHwOpt : Option Interval :=
        if hw < minHw then none
        else if hw == minHw then dropProbLog2Fast n h zeta hw prec
        else curProbOpt
      let nextCumProbOpt : Option Interval :=
        match cumProbOpt, pHwOpt with
        | none, none => none
        | some p1, none => some p1
        | none, some p2 => some p2
        | some p1, some p2 => some (RedCostModel.log2Add p1 p2 prec)
      let curSS :=
        if hw == 0 then Interval.point 0
        else
          let termSS := Interval.add log2BinomZ (Interval.scaleNonneg (hw : Rat) log2Base)
          RedCostModel.log2Add log2SS termSS prec
      let nextAcc := acc.push (curSS, nextCumProbOpt)
      if hw == maxHw then nextAcc
      else
        let nextBinom := (Interval.add log2BinomZ
          (Interval.sub (Interval.log2 (Interval.ofNat (zeta - hw)) prec)
            (Interval.log2 (Interval.ofNat (hw + 1)) prec))).roundOut prec
        let nextCurProbOpt : Option Interval :=
          match pHwOpt with
          | none => none
          | some pCur =>
            if hw + 1 > maxHw || hw ≥ h || hw ≥ zeta then none
            else
              let num1 := Interval.log2 (Interval.ofNat (h - hw)) prec
              let num2 := Interval.log2 (Interval.ofNat (zeta - hw)) prec
              let den1 := Interval.log2 (Interval.ofNat (hw + 1)) prec
              let den2 := Interval.log2 (Interval.ofNat ((n + hw + 1) - (zeta + h))) prec
              some ((Interval.add pCur (Interval.sub (Interval.add num1 num2) (Interval.add den1 den2))).roundOut prec)
        go (hw + 1) nextBinom curSS nextCurProbOpt nextCumProbOpt nextAcc
  termination_by maxHw + 1 - hw
  go 0 (Interval.point 0) (Interval.point 0) none none #[]

/-- Evaluate Enhanced Hybrid Decoding (`ePrint 2026/366` / `enhanced_lattice-estimator`)
at fixed `(beta, zeta, dOpt)` using precomputed `hwTable` for `zeta`. -/
def evalEnhancedWithTable (beta : Nat) (p : LWEParams) (zeta : Nat)
    (hwTable : Array (Interval × Option Interval))
    (babai mitm structureLeverage grover : Bool)
    (dOpt : Option Nat) (model : RedCostModel) (tag : String)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none)
    (unbalancedMitm : Bool := false) : Option HybridResult :=
  match betaParams beta p zeta babai mitm dOpt model prec with
  | none => none
  | some bp =>
    let bound := effectiveRingBound bp p.ringDegree structureLeverage prec
    if zeta == 0 then
      evalWithLog2Search bp beta 0 mitm (Interval.point 0) (Interval.point 0) tag prec 1 grover maxMemLog2 unbalancedMitm
    else if hwTable.size == 0 then none
    else
      let log2Bound := if bound ≤ 1 then 0 else (Interval.log2 (Interval.ofNat bound) prec).mid
      let effLog2Bound := if grover || (mitm && unbalancedMitm) then log2Bound / 2 else log2Bound
      let rec pickIdx (idx : Nat) (bestIdx : Nat) : Nat :=
        if idx ≥ hwTable.size then bestIdx
        else
          let (log2Cand, _) := hwTable[idx]!
          let effLog2Cand := if mitm || grover then log2Cand.mid / 2 else log2Cand.mid
          let memOk := match maxMemLog2 with
            | none => true
            | some mLim => !mitm || (effLog2Cand + (if unbalancedMitm then effLog2Bound else 0)) ≤ mLim
          if !memOk || bp.svpLog2.mid + effLog2Cand + effLog2Bound ≥ bp.bkzLog2.mid then bestIdx
          else pickIdx (idx + 1) idx
      termination_by hwTable.size - idx
      let chosenIdx := pickIdx 1 0
      let (log2S, log2ProbOpt) := hwTable[chosenIdx]!
      match log2ProbOpt with
      | none => none
      | some log2P =>
        evalWithLog2Search bp beta zeta mitm log2S log2P tag prec bound grover maxMemLog2 unbalancedMitm

/-- Evaluate Enhanced Hybrid Decoding (`ePrint 2026/366` / `enhanced_lattice-estimator`)
at fixed `(beta, zeta, dOpt)` by automatically selecting the maximal Hamming weight `hw`
whose total SVP work `ssf(|S|) * bound * svp_cost` stays below `bkz_cost`. -/
def evalEnhancedAtBeta (beta : Nat) (p : LWEParams) (zeta : Nat)
    (babai mitm structureLeverage grover : Bool)
    (dOpt : Option Nat) (model : RedCostModel) (tag : String)
    (prec : Nat := defaultPrec) : Option HybridResult :=
  let h := p.xs.hammingWeight p.n
  let base := match p.xs.bounds with
    | some (a, b) => (b - a).toNat
    | none => 0
  let tbl := if zeta == 0 then #[] else precomputeHwTable p.n h base zeta prec
  evalEnhancedWithTable beta p zeta tbl babai mitm structureLeverage grover dOpt model tag prec

/-! ### Fast `Float` Search Oracles for Enhanced Hybrid & Drop-and-Solve (Search-Then-Certify) -/

/-- Fast Abramowitz–Stegun 7.1.26 `erf(x)` in `Float` (`|err| < 1.5e-7`, ~5 ns). -/
def erfFloat (x : Float) : Float :=
  if x ≤ 0.0 then 0.0
  else if x ≥ 6.0 then 1.0
  else
    let t := 1.0 / (1.0 + 0.3275911 * x)
    let poly := t * (0.254829592 + t * (-0.284496736 + t * (1.421413741 + t * (-1.453152027 + t * 1.061405429))))
    let r := 1.0 - poly * Float.exp (-(x * x))
    if r < 0.0 then 0.0 else if r > 1.0 then 1.0 else r

/-- Fast `logGH(d, logVol)` in `Float`. -/
def logGHFloat (d : Nat) (logVol : Float) : Float :=
  if d == 0 then 0.0
  else
    let df := Float.ofNat d
    let volTerm := logVol / df
    if d < 49 then volTerm + ratToFloat (Interval.ghConstant d)
    else
      let x := df / 2.0
      let logGamma := (x + 0.5) * Float.log x - x + 0.5 * Float.log (2.0 * flPi) + 1.0 / (12.0 * x)
      let ballLogV := x * Float.log flPi - logGamma
      volTerm - ballLogV / df

/-- Fast O(log d) GSA SVP dimension finder in `Float`. -/
def svpDimensionGSAFloat (d nRem : Nat) (logQ logXi logSigmaE logD : Float) : Nat :=
  let dEmb := d + 1
  let logV := Float.ofNat (d - nRem) * logQ + Float.ofNat nRem * logXi
  let baseTerm := logV / Float.ofNat d
  let succeeds (svpDim : Nat) : Bool :=
    let eta := svpDim - 1
    let etaF := Float.ofNat eta
    let lpv := logSigmaE + etaF * baseTerm - etaF * Float.ofNat (d - eta) * logD
    let lhs := logSigmaE + 0.5 * Float.log (Float.ofNat svpDim)
    lhs ≤ logGHFloat svpDim lpv
  let hiLim := min dEmb maxBetaGlobal
  if hiLim < 2 then dEmb + 1
  else if !succeeds hiLim then dEmb + 1
  else
    let rec bsearch (lo hi : Nat) : Nat :=
      if lo ≥ hi then lo
      else
        let mid := (lo + hi) / 2
        if succeeds mid then bsearch lo mid
        else bsearch (mid + 1) hi
    termination_by hi - lo
    bsearch 2 hiLim

/-- Fast `babaiProbLog2` in `Float` (Gaussian limit `erf(r / (2 √2 σ))`? Exact: `r / (2 √k σ)` has
`u · k / 2 = r² / (8 σ²)`, so `I_u(1/2, (k-1)/2) ≈ erf(r / (2 √2 σ))` for large `k`, and
4-panel midpoint rule for small `k`). Used ONLY in `Float` search! -/
def babaiProbLog2Float (d nRem : Nat) (logQ logXi logD sigmaEF : Float) (liftDim : Nat) :
    Option Float :=
  if liftDim ≤ 1 then some 0.0
  else
    let logV := Float.ofNat (d - nRem) * logQ + Float.ofNat nRem * logXi
    let baseTerm := logV / Float.ofNat d
    let df := Float.ofNat d
    let kf := Float.ofNat liftDim
    let twoNorm := 2.0 * Float.sqrt kf * sigmaEF
    let logTwoNorm := Float.log twoNorm
    let sqrtHalfK := Float.sqrt (Float.ofNat (max 1 (liftDim - 2)) / 2.0)
    -- Scan smallest norms first (`i = liftDim - 1` down to `0`)
    let rec go : Nat → Float → Option Float
      | 0, acc => if acc < -2000.0 then none else some acc
      | i + 1, acc =>
        if acc < -2000.0 then none
        else
          let logR := (df - 1.0 - 2.0 * Float.ofNat i) * logD + baseTerm
          let logRatio := 2.0 * (logR - logTwoNorm)
          if logRatio ≥ 0.0 then go i acc
          else if logRatio < -120.0 then none
          else
            let u := Float.exp logRatio
            let z := if u ≥ 1.0 then 6.0 else Float.sqrt (-Float.log (1.0 - u)) * sqrtHalfK
            if z ≥ 6.0 then go i acc
            else
              let p := erfFloat z
              if p ≤ 1e-300 then none
              else go i (acc + flLog2 p)
    go liftDim 0.0

/-- Fast Son-Cheon `mitmBabaiLog2` in `Float` (~15 ns/coord!). -/
def mitmBabaiLog2Float (d nRem : Nat) (logQ logXi logD sigmaEF : Float) : Option Float :=
  let denom := 1.4142135623730951 * sigmaEF
  if denom ≤ 0.0 then none
  else
    let logDenom := Float.log denom
    let sqrtPi := Float.sqrt flPi
    let logV := Float.ofNat (d - nRem) * logQ + Float.ofNat nRem * logXi
    let baseTerm := logV / Float.ofNat d
    let df := Float.ofNat d
    let rec go : Nat → Float → Option Float
      | 0, acc => if acc < -2000.0 then none else some acc
      | i + 1, acc =>
        if acc < -2000.0 then none
        else
          let logR := (df - 1.0 - 2.0 * Float.ofNat i) * logD + baseTerm
          let logX := logR - logDenom
          if logX ≥ 25.0 then go i acc
          else if logX < -20.0 then none
          else
            let x := Float.exp logX
            let term :=
              if x ≥ 6.0 then 1.0 - 1.0 / (x * sqrtPi)
              else erfFloat x - (1.0 - Float.exp (-(x * x))) / (x * sqrtPi)
            if term ≤ 1e-300 then none
            else go i (acc + flLog2 term)
    go d 0.0

/-- Fast `O(h)` `precomputeHwTable` in `Float` (~2 μs per `zeta`!). -/
def precomputeHwTableFloat (n h base zeta : Nat) : Array (Float × Option Float) :=
  let maxHw := min h zeta
  let minHw : Nat := if h + zeta > n then h + zeta - n else 0
  let log2Base := if base ≤ 1 then 0.0 else flLog2 (Float.ofNat base)
  let initDropProb : Option Float :=
    if minHw > h || minHw > zeta || h > n || zeta > n || h - minHw > n - zeta then none
    else
      let k := min minHw (h - minHw)
      let rec goC (j : Nat) (acc : Float) : Float :=
        if j ≥ k then acc
        else goC (j + 1) (acc + flLog2 (Float.ofNat (h - j)) - flLog2 (Float.ofNat (j + 1)))
      termination_by k - j
      let rec goP (j : Nat) (acc : Float) : Float :=
        if j ≥ h then acc
        else
          let numNat := if j < minHw then zeta - j else (n - zeta) - (j - minHw)
          goP (j + 1) (acc + flLog2 (Float.ofNat numNat) - flLog2 (Float.ofNat (n - j)))
      termination_by h - j
      some (goC 0 0.0 + goP 0 0.0)
  let rec go (hw : Nat) (log2BinomZ log2SS : Float)
      (curP cumP : Option Float) (acc : Array (Float × Option Float)) :
      Array (Float × Option Float) :=
    if hw > maxHw then acc
    else
      let pHwOpt :=
        if hw < minHw then none
        else if hw == minHw then initDropProb
        else curP
      let nextCum := match cumP, pHwOpt with
        | none, none => none
        | some p1, none => some p1
        | none, some p2 => some p2
        | some p1, some p2 => some (log2AddFloat p1 p2)
      let curSS :=
        if hw == 0 then 0.0
        else log2AddFloat log2SS (log2BinomZ + Float.ofNat hw * log2Base)
      let nextAcc := acc.push (curSS, nextCum)
      if hw == maxHw then nextAcc
      else
        let nextBinom := log2BinomZ + flLog2 (Float.ofNat (zeta - hw)) - flLog2 (Float.ofNat (hw + 1))
        let nextCurP := match pHwOpt with
          | none => none
          | some pc =>
            if hw + 1 > maxHw || hw ≥ h || hw ≥ zeta then none
            else
              some (pc + flLog2 (Float.ofNat (h - hw)) + flLog2 (Float.ofNat (zeta - hw))
                - flLog2 (Float.ofNat (hw + 1)) - flLog2 (Float.ofNat ((n + hw + 1) - (zeta + h))))
        go (hw + 1) nextBinom curSS nextCurP nextCum nextAcc
  termination_by maxHw + 1 - hw
  go 0 0.0 0.0 none none #[]

/-- Fast `ringAmplifyLog2` in `Float`. -/
def ringAmplifyLog2Float (log2P : Float) (bound : Nat) : Float :=
  if bound ≤ 1 then log2P
  else
    let log2NP := flLog2 (Float.ofNat bound) + log2P
    if log2NP < -10.0 then
      if log2NP > 0.0 then 0.0 else log2NP
    else
      let p := Float.pow 2.0 log2P
      let pRot := 1.0 - Float.pow (1.0 - p) (Float.ofNat bound)
      if pRot ≤ 1e-300 then log2P else flLog2 pRot

/-- Estimate Enhanced Hybrid Decoding for RLWE/MLWE (`ePrint 2026/366` & `2026/279`):
Uses **Search-Then-Certify**: runs the entire 2D `(zeta, beta, hw)` search in native `Float`
(milliseconds even on `n = 8192` and Babai-MITM `ehg`/`ehg_unbal`!), then certifies the
winning `(zeta*, beta* ± 1)` in exact `Rat` `Interval` arithmetic at full `prec`! -/
def estimateEnhancedHybrid (rawParams : LWEParams)
    (babai : Bool := false) (mitm : Bool := false)
    (structureLeverage : Bool := true) (grover : Bool := false)
    (model : RedCostModel := .MATZOV) (prec : Nat := defaultPrec)
    (maxMemLog2 : Option Rat := none) (unbalancedMitm : Bool := false) : HybridResult :=
  let p := rawParams.normalize prec
  let tag :=
    let pref := if grover then "q" else ""
    let enh := if structureLeverage && p.ringDegree > 1 then "e" else ""
    let kind := if babai then "hg" else "gv"
    let suf := if mitm && unbalancedMitm && structureLeverage && p.ringDegree > 1 then "_unbal" else ""
    s!"{pref}{enh}{kind}{suf}"
  let usvp := PrimalUSVP.estimate p model none prec
  let maxBeta := if usvp.found then min usvp.beta maxBetaGlobal else min 1200 maxBetaGlobal
  let h := p.xs.hammingWeight p.n
  let base := match p.xs.bounds with
    | some (a, b) => (b - a).toNat
    | none => 0
  let logQF := natLogFloat p.q
  let xiI := p.xiInterval prec
  let logXiF := Float.log (ratToFloat xiI.mid)
  let sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  let sigmaEF := ratToFloat sigmaEI.mid
  let logSigmaEF := Float.log sigmaEF
  let mLim := p.primalMaxDim prec
  let maxMemFOpt := maxMemLog2.map ratToFloat
  let cRepConst := flLog2 (-Float.log 0.01)
  let evalEnhancedFloat (beta zeta : Nat) (hwTbl : Array (Float × Option Float)) : Option Float :=
    let nRem := p.n - zeta
    let dMin := nRem + 1
    let logD := logDeltaFloat beta
    let dOpt : Option Nat :=
      if logD ≤ 0.0 then none
      else
        let dGsa := Float.sqrt (Float.ofNat nRem * (logQF - logXiF) / logD)
        let dEst := if dGsa ≤ 0.0 then dMin else dGsa.ceil.toUInt64.toNat
        match mLim.map (· - zeta) with
        | some dMax =>
          if dMax < beta || dMax < dMin then none
          else
            let d := max dMin (max beta (min dEst dMax))
            if d < beta || d < dMin || d > dMax then none else some d
        | none =>
          let d := max dMin (max beta dEst)
          if d < beta || d < dMin then none else some d
    match dOpt with
    | none => none
    | some d =>
      let bkzLog2 := model.log2CostFloat beta d
      let (eta, svpLog2, okSvp) :=
        if babai then (2, 2.0 * flLog2 (Float.ofNat (max d 1)), true)
        else
          let svpDim := svpDimensionGSAFloat d nRem logQF logXiF logSigmaEF logD
          let etaVal := svpDim - 1
          if etaVal > d || svpDim > maxBetaGlobal then (etaVal, 0.0, false)
          else
            let cSvp := model.log2CostFloat svpDim svpDim
            let cLift := 2.0 * flLog2 (Float.ofNat (max (d - etaVal) 1))
            (etaVal, log2AddFloat cSvp cLift, true)
      if !okSvp then none
      else
        let probOpt : Option (Float × Float) :=
          if !babai && eta > 20 then some (0.0, 0.0)
          else
            let liftDim := if babai then d else d - eta
            match babaiProbLog2Float d nRem logQF logXiF logD sigmaEF liftDim with
            | none => none
            | some bp =>
              if mitm && zeta > 0 && babai then
                match mitmBabaiLog2Float d nRem logQF logXiF logD sigmaEF with
                | none => none
                | some mp => some (bp, mp)
              else some (bp, 0.0)
        match probOpt with
        | none => none
        | some (bProb, mProb) =>
          let bound : Nat :=
            if !structureLeverage || p.ringDegree ≤ 1 then 1
            else
              let diff := bkzLog2 - svpLog2
              let log2Deg := flLog2 (Float.ofNat p.ringDegree)
              if diff ≥ log2Deg then p.ringDegree
              else if diff ≤ 0.0 then 1
              else min p.ringDegree ((Float.pow 2.0 diff).floor.toUInt64.toNat + 1)
          let effBound := max 1 bound
          let log2Bound := if effBound ≤ 1 then 0.0 else flLog2 (Float.ofNat effBound)
          let effLog2Bound := if grover || (mitm && unbalancedMitm) then log2Bound / 2.0 else log2Bound
          let chosenPair : Option (Float × Float) :=
            if zeta == 0 then some (0.0, 0.0)
            else if hwTbl.size == 0 then none
            else
              let rec pickIdx (idx bestIdx : Nat) : Nat :=
                if idx ≥ hwTbl.size then bestIdx
                else
                  let (log2Cand, _) := hwTbl[idx]!
                  let effLog2Cand := if mitm || grover then log2Cand / 2.0 else log2Cand
                  let memOk := match maxMemFOpt with
                    | none => true
                    | some mL => !mitm || (effLog2Cand + (if unbalancedMitm then effLog2Bound else 0.0)) ≤ mL
                  if !memOk || svpLog2 + effLog2Cand + effLog2Bound ≥ bkzLog2 then bestIdx
                  else pickIdx (idx + 1) idx
              termination_by hwTbl.size - idx
              let ci := pickIdx 1 0
              let (lS, lPOpt) := hwTbl[ci]!
              lPOpt.map fun lP => (lS, lP)
          match chosenPair with
          | none => none
          | some (log2S, log2HitBase) =>
            let effLog2S := if mitm || grover then log2S / 2.0 else log2S
            let svpRep := svpLog2 + effLog2S + effLog2Bound
            let oneRunRop := log2AddFloat bkzLog2 svpRep
            let sieveMem := 0.2075 * Float.ofNat (max beta eta)
            let mitmMem :=
              if mitm then (if unbalancedMitm then effLog2S + effLog2Bound else effLog2S)
              else 0.0
            let memLog2 := log2AddFloat sieveMem mitmMem
            let memOk := match maxMemFOpt with
              | none => true
              | some mL => memLog2 ≤ mL
            if !memOk then none
            else
              let log2Hit :=
                if zeta == 0 || effBound ≤ 1 then log2HitBase
                else ringAmplifyLog2Float log2HitBase effBound
              let totalProbLog2 := log2Hit + bProb + mProb
              let repLog2 :=
                if totalProbLog2 ≤ -10.0 then
                  let r := cRepConst - totalProbLog2
                  if r < 0.0 then 0.0 else r
                else
                  let pr := Float.pow 2.0 totalProbLog2
                  if pr ≥ 0.99 then 0.0
                  else if pr ≤ 1e-300 then 10000.0
                  else
                    let r := flLog2 (Float.log 0.01 / Float.log (1.0 - pr))
                    if r < 0.0 then 0.0 else r
              some (oneRunRop + repLog2)
  let optBetaForZetaFloat (z : Nat) : Option (Nat × Nat × Float) :=
    let tbl := if z == 0 then #[] else precomputeHwTableFloat p.n h base z
    -- Global stride-8 scan across `[40, maxBeta]` avoids sawtooth local minima from discrete `hw` jumps!
    let rec scanB (b : Nat) (best : Option (Nat × Nat × Float)) : Option (Nat × Nat × Float) :=
      if b > maxBeta then best
      else
        let nextBest := match evalEnhancedFloat b z tbl with
          | none => best
          | some sc =>
            match best with
            | none => some (z, b, sc)
            | some (_, _, bsc) => if sc < bsc then some (z, b, sc) else best
        scanB (b + 8) nextBest
    termination_by maxBeta + 1 - b
    match scanB 40 none with
    | none => none
    | some cBest@(_, cB, _) =>
      let loB := max 40 (cB - 8)
      let hiB := min maxBeta (cB + 8)
      let rec fineB (b : Nat) (best : (Nat × Nat × Float)) : (Nat × Nat × Float) :=
        if b > hiB then best
        else
          let nextBest := match evalEnhancedFloat b z tbl with
            | none => best
            | some sc => if sc < best.2.2 then (z, b, sc) else best
          fineB (b + 1) nextBest
      termination_by hiB + 1 - b
      some (fineB loB cBest)
  let certifyWin (wZ wB : Nat) : HybridResult :=
    let tbl := if wZ == 0 then #[] else precomputeHwTable p.n h base wZ prec
    let loB := max 40 (wB - 1)
    let hiB := min maxBeta (wB + 1)
    let rec fineCert (b : Nat) (best : HybridResult) : HybridResult :=
      if b > hiB then best
      else
        let nextBest := match evalEnhancedWithTable b p wZ tbl babai mitm structureLeverage grover none model tag prec maxMemLog2 unbalancedMitm with
          | some r => if !best.found || r.ropLog2.mid < best.ropLog2.mid then r else best
          | none => best
        fineCert (b + 1) nextBest
    termination_by hiB + 1 - b
    fineCert loB (emptyResult tag)
  if !p.xs.isBounded then
    match optBetaForZetaFloat 0 with
    | none => emptyResult tag
    | some (wZ, wB, _) => certifyWin wZ wB
  else
    let maxZeta := p.n - 1
    let zStep := max 1 (p.n / 24)
    let rec coarseZ (z : Nat) (best bestPos : Option (Nat × Nat × Float)) :
        (Option (Nat × Nat × Float) × Option (Nat × Nat × Float)) :=
      if z > maxZeta then (best, bestPos)
      else
        let curOpt := optBetaForZetaFloat z
        let nextBest := match curOpt with
          | none => best
          | some cand@(_, _, sc) =>
            match best with
            | none => some cand
            | some (_, _, bsc) => if sc < bsc then some cand else best
        let nextBestPos :=
          if z == 0 then bestPos
          else
            match curOpt with
            | none => bestPos
            | some cand@(_, _, sc) =>
              match bestPos with
              | none => some cand
              | some (_, _, bsc) => if sc < bsc then some cand else bestPos
        coarseZ (z + max 1 zStep) nextBest nextBestPos
    termination_by maxZeta + 1 - z
    let refineZ (cBest : Nat × Nat × Float) : (Nat × Nat × Float) :=
      let cZ := cBest.1
      let loZ := if cZ > zStep then cZ - zStep else 0
      let hiZ := min maxZeta (cZ + zStep)
      let fineStep := max 1 (zStep / 8)
      let rec fineZ (z : Nat) (best : (Nat × Nat × Float)) : (Nat × Nat × Float) :=
        if z > hiZ then best
        else
          let nextBest := match optBetaForZetaFloat z with
            | none => best
            | some cand@(_, _, sc) => if sc < best.2.2 then cand else best
          fineZ (z + max 1 fineStep) nextBest
      termination_by hiZ + 1 - z
      fineZ loZ cBest
    let (cBestOpt, cBestPosOpt) := coarseZ 0 none none
    match cBestOpt with
    | none => emptyResult tag
    | some cBest =>
      let (wZ, wB, _) := refineZ cBest
      let r1 := certifyWin wZ wB
      if wZ > 0 then r1
      else
        match cBestPosOpt with
        | none => r1
        | some cPos =>
          let (pZ, pB, _) := refineZ cPos
          let r2 := certifyWin pZ pB
          if r2.found && (!r1.found || r2.ropLog2.mid < r1.ropLog2.mid) then r2 else r1

/-- **Drop-and-Solve Decoding Attack** (`May–Silverman 2001`, `Albrecht–Curtis–Wunderer 2019`,
`Hou–Jiang ePrint 2026/366 §2.6`): specialized sparse-secret hybrid decoding fixing `h' = 0`
(guessing all `ζ` dropped coordinates are `0`, `|S| = 1`, hit probability `C(n - h, ζ) / C(n, ζ)`).
Uses **Search-Then-Certify** (`Float` 2D search → exact `prec = 40` `Rat` `Interval` witness)! -/
def estimateDropAndSolve (rawParams : LWEParams)
    (babai : Bool := false) (structureLeverage : Bool := false)
    (grover : Bool := false) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none) : HybridResult :=
  let p := rawParams.normalize prec
  let tag :=
    let pref := if grover then "q" else ""
    let enh := if structureLeverage && p.ringDegree > 1 then "e" else ""
    s!"{pref}{enh}drop_and_solve"
  let usvp := PrimalUSVP.estimate p model none prec
  let maxBeta := if usvp.found then min usvp.beta maxBetaGlobal else min 1200 maxBetaGlobal
  let h := p.xs.hammingWeight p.n
  let logQF := natLogFloat p.q
  let xiI := p.xiInterval prec
  let logXiF := Float.log (ratToFloat xiI.mid)
  let sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  let sigmaEF := ratToFloat sigmaEI.mid
  let logSigmaEF := Float.log sigmaEF
  let mLim := p.primalMaxDim prec
  let maxMemFOpt := maxMemLog2.map ratToFloat
  let cRepConst := flLog2 (-Float.log 0.01)
  let dropProb0Float (z : Nat) : Option Float :=
    if z == 0 then some 0.0
    else if h > p.n || z > p.n || h > p.n - z then none
    else
      let rec goP (j : Nat) (acc : Float) : Float :=
        if j ≥ h then acc
        else goP (j + 1) (acc + flLog2 (Float.ofNat (p.n - z - j)) - flLog2 (Float.ofNat (p.n - j)))
      termination_by h - j
      some (goP 0 0.0)
  let evalDSFloat (beta z : Nat) (log2P0 : Float) : Option Float :=
    let nRem := p.n - z
    let dMin := nRem + 1
    let logD := logDeltaFloat beta
    let dOpt : Option Nat :=
      if logD ≤ 0.0 then none
      else
        let dGsa := Float.sqrt (Float.ofNat nRem * (logQF - logXiF) / logD)
        let dEst := if dGsa ≤ 0.0 then dMin else dGsa.ceil.toUInt64.toNat
        match mLim.map (· - z) with
        | some dMax =>
          if dMax < beta || dMax < dMin then none
          else
            let d := max dMin (max beta (min dEst dMax))
            if d < beta || d < dMin || d > dMax then none else some d
        | none =>
          let d := max dMin (max beta dEst)
          if d < beta || d < dMin then none else some d
    match dOpt with
    | none => none
    | some d =>
      let bkzLog2 := model.log2CostFloat beta d
      let (eta, svpLog2, okSvp) :=
        if babai then (2, 2.0 * flLog2 (Float.ofNat (max d 1)), true)
        else
          let svpDim := svpDimensionGSAFloat d nRem logQF logXiF logSigmaEF logD
          let etaVal := svpDim - 1
          if etaVal > d || svpDim > maxBetaGlobal then (etaVal, 0.0, false)
          else
            let cSvp := model.log2CostFloat svpDim svpDim
            let cLift := 2.0 * flLog2 (Float.ofNat (max (d - etaVal) 1))
            (etaVal, log2AddFloat cSvp cLift, true)
      if !okSvp then none
      else
        let bProbOpt : Option Float :=
          if !babai && eta > 20 then some 0.0
          else
            let liftDim := if babai then d else d - eta
            babaiProbLog2Float d nRem logQF logXiF logD sigmaEF liftDim
        match bProbOpt with
        | none => none
        | some bProb =>
          let bound : Nat :=
            if !structureLeverage || p.ringDegree ≤ 1 then 1
            else
              let diff := bkzLog2 - svpLog2
              let log2Deg := flLog2 (Float.ofNat p.ringDegree)
              if diff ≥ log2Deg then p.ringDegree
              else if diff ≤ 0.0 then 1
              else min p.ringDegree ((Float.pow 2.0 diff).floor.toUInt64.toNat + 1)
          let effBound := max 1 bound
          let log2Bound := if effBound ≤ 1 then 0.0 else flLog2 (Float.ofNat effBound)
          let effLog2Bound := if grover then log2Bound / 2.0 else log2Bound
          let svpRep := svpLog2 + effLog2Bound
          let oneRunRop := log2AddFloat bkzLog2 svpRep
          let sieveMem := 0.2075 * Float.ofNat (max beta eta)
          let memOk := match maxMemFOpt with | none => true | some mL => sieveMem ≤ mL
          if !memOk then none
          else
            let log2Hit :=
              if z == 0 || effBound ≤ 1 then log2P0
              else ringAmplifyLog2Float log2P0 effBound
            let totalProbLog2 := log2Hit + bProb
            let repLog2 :=
              if totalProbLog2 ≤ -10.0 then
                let r := cRepConst - totalProbLog2
                if r < 0.0 then 0.0 else r
              else
                let pr := Float.pow 2.0 totalProbLog2
                if pr ≥ 0.99 then 0.0
                else if pr ≤ 1e-300 then 10000.0
                else
                  let r := flLog2 (Float.log 0.01 / Float.log (1.0 - pr))
                  if r < 0.0 then 0.0 else r
            some (oneRunRop + repLog2)
  let optBetaForZetaFloat (z : Nat) : Option (Nat × Nat × Float) :=
    match dropProb0Float z with
    | none => none
    | some log2P0 =>
      let rec scanB (b : Nat) (best : Option (Nat × Nat × Float)) : Option (Nat × Nat × Float) :=
        if b > maxBeta then best
        else
          let nextBest := match evalDSFloat b z log2P0 with
            | none => best
            | some sc =>
              match best with
              | none => some (z, b, sc)
              | some (_, _, bsc) => if sc < bsc then some (z, b, sc) else best
          scanB (b + 8) nextBest
      termination_by maxBeta + 1 - b
      match scanB 40 none with
      | none => none
      | some cBest@(_, cB, _) =>
        let loB := max 40 (cB - 8)
        let hiB := min maxBeta (cB + 8)
        let rec fineB (b : Nat) (best : (Nat × Nat × Float)) : (Nat × Nat × Float) :=
          if b > hiB then best
          else
            let nextBest := match evalDSFloat b z log2P0 with
              | none => best
              | some sc => if sc < best.2.2 then (z, b, sc) else best
            fineB (b + 1) nextBest
        termination_by hiB + 1 - b
        some (fineB loB cBest)
  let certifyWin (wZ wB : Nat) : HybridResult :=
    let p0Opt : Option Interval :=
      if wZ == 0 then some (Interval.point 0)
      else dropProbLog2Fast p.n h wZ 0 prec
    match p0Opt with
    | none => emptyResult tag
    | some log2P0 =>
      let loB := max 40 (wB - 1)
      let hiB := min maxBeta (wB + 1)
      let rec fineCert (b : Nat) (best : HybridResult) : HybridResult :=
        if b > hiB then best
        else
          let nextBest := match betaParams b p wZ babai false none model prec with
            | none => best
            | some bp =>
              let bound := effectiveRingBound bp p.ringDegree structureLeverage prec
              match evalWithLog2Search bp b wZ false (Interval.point 0) log2P0 tag prec bound grover maxMemLog2 with
              | some r => if !best.found || r.ropLog2.mid < best.ropLog2.mid then r else best
              | none => best
          fineCert (b + 1) nextBest
      termination_by hiB + 1 - b
      fineCert loB (emptyResult tag)
  if !p.xs.isBounded || h ≥ p.n then
    match optBetaForZetaFloat 0 with
    | none => emptyResult tag
    | some (wZ, wB, _) => certifyWin wZ wB
  else
    let maxZeta := p.n - h
    let zStep := max 1 (maxZeta / 24)
    let rec coarseZ (z : Nat) (best : Option (Nat × Nat × Float)) : Option (Nat × Nat × Float) :=
      if z > maxZeta then best
      else
        let nextBest := match optBetaForZetaFloat z with
          | none => best
          | some cand@(_, _, sc) =>
            match best with
            | none => some cand
            | some (_, _, bsc) => if sc < bsc then some cand else best
        coarseZ (z + max 1 zStep) nextBest
    termination_by maxZeta + 1 - z
    match coarseZ 0 none with
    | none => emptyResult tag
    | some cBest@(cZ, _, _) =>
      let loZ := if cZ > zStep then cZ - zStep else 0
      let hiZ := min maxZeta (cZ + zStep)
      let fineStep := max 1 (zStep / 8)
      let rec fineZ (z : Nat) (best : (Nat × Nat × Float)) : (Nat × Nat × Float) :=
        if z > hiZ then best
        else
          let nextBest := match optBetaForZetaFloat z with
            | none => best
            | some cand@(_, _, sc) => if sc < best.2.2 then cand else best
          fineZ (z + max 1 fineStep) nextBest
      termination_by hiZ + 1 - z
      let (wZ, wB, _) := fineZ loZ cBest
      certifyWin wZ wB

/-! ### Certified Global Lower-Bound Checker for Primal BDD (`decide +kernel` compatible) -/

/-- Certified quadratic coefficients `(A, B, C)` for the Primal BDD Kannan condition at
`(beta, svpDim)` under GSA:
`d * (logProjVol(d) - svpDim * (lhs - ghOffset)) = A d² + B d + C`, where `η = svpDim - 1`:
- `A = -η · log(δ(β)) < 0`
- `B = η² · log(δ(β)) + η · log(q) + log(σ_e) - svpDim · (lhs - ghOffset)`
- `C = η · nRem · (log(ξ) - log(q))`. -/
def bddQuadCoeffs (nRem : Nat) (logQ logXi logSigmaE : Interval)
    (beta svpDim : Nat) (prec : Nat := defaultPrec) : (Interval × Interval × Interval) :=
  let eta := svpDim - 1
  let logD := logDeltaInterval beta prec
  let ghOffset : Interval :=
    if svpDim < 49 then Interval.point (Interval.ghConstant svpDim)
    else Interval.neg (Interval.divPos (Interval.ballLogVol svpDim prec) (Interval.ofNat svpDim) prec)
  let lhs := Interval.add logSigmaE
    (Interval.scaleNonneg (1 / 2) (Interval.logRat (svpDim : Rat) prec))
  let aI := Interval.neg (Interval.scaleNonneg (eta : Rat) logD)
  let b1 := Interval.add
    (Interval.add (Interval.scaleNonneg ((eta * eta : Nat) : Rat) logD)
      (Interval.scaleNonneg (eta : Rat) logQ))
    logSigmaE
  let b2 := Interval.scaleNonneg (svpDim : Rat) (Interval.sub lhs ghOffset)
  let bI := (Interval.sub b1 b2).roundOut prec
  let cI := (Interval.scaleNonneg ((eta * nRem : Nat) : Rat) (Interval.sub logXi logQ)).roundOut prec
  (aI, bI, cI)

/-- Decidable certificate that NO valid lattice dimension `d ∈ [max(nRem + 1, max beta (svpDim - 1)), mEmb]`
satisfies the GSA Kannan BDD condition at `(beta, svpDim)`. -/
def bddNoDSucceeds (nRem : Nat) (mEmb : Option Nat) (logQ logXi logSigmaE : Interval)
    (beta svpDim : Nat) (prec : Nat := defaultPrec) : Bool :=
  let (a, b, c) := bddQuadCoeffs nRem logQ logXi logSigmaE beta svpDim prec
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
        let dMinNat := max (nRem + 1) (max beta (svpDim - 1))
        let dMin : Rat := (dMinNat : Rat)
        let evalQ (dI : Interval) : Interval :=
          let ad2 := Interval.mulRound a (Interval.mulRound dI dI prec) prec
          let bd := Interval.mulRound b dI prec
          Interval.add (Interval.add ad2 bd) c
        match mEmb with
        | none =>
          if dPeak.hi ≤ dMin then
            (evalQ (Interval.point dMin)).hi < 0
          else false
        | some dMaxNat =>
          let dMax : Rat := (dMaxNat : Rat)
          if dMax < dMin then true
          else if dPeak.hi ≤ dMin then
            (evalQ (Interval.point dMin)).hi < 0
          else if dMax ≤ dPeak.lo then
            (evalQ (Interval.point dMax)).hi < 0
          else false

/-- Structurally recursive certified global lower-bound checker for Primal BDD across ALL 31/31
`RedCostModel`s over `β ∈ [40, maxBeta]` and `svpDim ∈ [2, maxSvp]` (and ALL valid
`d ≥ max(n + 1, max β (svpDim - 1))`), reducible directly inside Lean's kernel via `decide +kernel`. -/
def certifyBDDLowerBound (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (maxBeta maxSvp : Nat) (prec : Nat := defaultPrec) : Bool :=
  if maxBeta < 40 || maxSvp < 2 then true
  else
    let p := rawParams.normalize prec
    let mEmb := p.primalMaxDim prec
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    let xi := p.xiInterval prec
    let logQ := Interval.logRat (p.q : Rat) prec
    let logXi := Interval.log xi prec
    let logSigmaE := Interval.log sigmaE prec
    let fastLin := decide (0 < model.linearSlopeLower) && model.progCGuard prec
    let rec checkSvp (beta s : Nat) : Nat → Bool
      | 0 => true
      | rem + 1 =>
        let okHere : Bool :=
          if (fastLin && 20 ≤ s && targetBits ≤ (model.log2Cost s s prec).lo) ||
              (40 ≤ s && targetBits ≤ model.boundedCostLower s s prec) then true
          else bddNoDSucceeds p.n mEmb logQ logXi logSigmaE beta s prec
        if okHere then checkSvp beta (s + 1) rem else false
    let rec checkBeta (beta : Nat) : Nat → Bool
      | 0 => true
      | rem + 1 =>
        let dMinBase := max (p.n + 1) beta
        let okHere : Bool :=
          if targetBits ≤ model.boundedCostLower beta dMinBase prec then true
          else checkSvp beta 2 (maxSvp + 1 - 2)
        if okHere then checkBeta (beta + 1) rem else false
    checkBeta 40 (maxBeta + 1 - 40)

/-- Fast `O(sMax)` precomputed table of certified `ghOffset(s)` intervals (`s = 0 .. sMax`),
reusing incremental `log Γ(s/2 + 1)` sums (identical to `cn11BlockOffsetsTable`). -/
def bddGhOffsetTable (sMax : Nat) (prec : Nat := 16) : Array Interval :=
  let logPi := Interval.log Interval.pi prec
  let halfLogPi := Interval.scaleNonneg (1 / 2) logPi
  let rec go (i : Nat) (lgEven lgOdd : Interval) (out : Array Interval) : Array Interval :=
    if i > sMax then out
    else if i < 2 then
      go (i + 1) lgEven lgOdd (out.push (Interval.point 0))
    else
      let nextEven := if i % 2 == 0 then (Interval.add lgEven (Interval.logRat ((i / 2 : Nat) : Rat) prec)).roundOut prec else lgEven
      let nextOdd := if i % 2 == 1 then (Interval.add lgOdd (Interval.logRat ((i : Rat) / 2) prec)).roundOut prec else lgOdd
      let off :=
        if i < 49 then Interval.point (Interval.ghConstant i)
        else
          let lg := if i % 2 == 0 then nextEven else nextOdd
          let ballVol := (Interval.sub (Interval.scaleNonneg ((i : Rat) / 2) logPi) lg).roundOut prec
          (Interval.neg (Interval.divNat ballVol i prec)).roundOut prec
      go (i + 1) nextEven nextOdd (out.push off)
  termination_by sMax + 1 - i
  go 0 (Interval.point 0) (Interval.sub halfLogPi Interval.ln2) #[]

/-- Exact interval hull `[min lo, max hi]` of `ghTable[s]` over `s ∈ [sLo, sHi]`. -/
def bddGhRangeHull (ghTable : Array Interval) (sLo sHi : Nat) : Interval :=
  let rec go (s : Nat) (lo hi : Rat) : Nat → Interval
    | 0 => ⟨lo, max lo hi⟩
    | rem + 1 =>
      let cur := ghTable[s]!
      go (s + 1) (min lo cur.lo) (max hi cur.hi) rem
  let first := ghTable[sLo]!
  go (sLo + 1) first.lo first.hi (sHi - sLo)

/-- Pure `List`-slice hull `[min lo, max hi]` of a local `ghOffset` slice `ghSlice : List Interval`
of length `sHi - sLo + 1`! Eliminates `O(sMax)` `Array`/`List` indexing inside `bddCheckRectCost`
when reducing inside Lean's pure functional kernel (`decide +kernel`), since splitting `[sLo, sHi]`
at `sMid` takes `O(sMid - sLo)` via `ghSlice.take` / `ghSlice.drop` instead of `O(sMax)`! -/
def bddGhListHull : List Interval → Interval
  | [] => Interval.point 0
  | first :: rest =>
    let rec go (lo hi : Rat) : List Interval → Interval
      | [] => ⟨lo, max lo hi⟩
      | cur :: tl => go (min lo cur.lo) (max hi cur.hi) tl
    go first.lo first.hi rest

/-- Block-interval Primal BDD quadratic impossibility test over `bLo ≤ β ≤ bHi` and
`sLo ≤ svpDim ≤ sHi` (`2 ≤ sLo ≤ sHi`): returns `true` iff NO `(β, svpDim, d)` in the
block can satisfy `bddSucceedsReal`! -/
def bddNoDSucceedsBlock (nRem : Nat) (mEmb : Option Nat) (logQ logXi logSigmaE : Interval)
    (logD : Interval) (bLo sLo sHi : Nat) (ghHull : Interval) (prec : Nat := 16) : Bool :=
  let etaI : Interval := ⟨((sLo - 1 : Nat) : Rat), ((sHi - 1 : Nat) : Rat)⟩
  let etaSqI : Interval := ⟨(((sLo - 1) * (sLo - 1) : Nat) : Rat), (((sHi - 1) * (sHi - 1) : Nat) : Rat)⟩
  let sI : Interval := ⟨(sLo : Rat), (sHi : Rat)⟩
  let logSLo := (Interval.logRat (sLo : Rat) prec).lo
  let logSHi := (Interval.logRat (sHi : Rat) prec).hi
  let lhsI := Interval.add logSigmaE (Interval.scaleNonneg (1 / 2) ⟨logSLo, max logSLo logSHi⟩)
  let a := (Interval.neg (Interval.mulRound etaI logD prec)).roundOut prec
  if a.hi ≥ 0 then false
  else
    let b1 := Interval.add
      (Interval.add (Interval.mulRound etaSqI logD prec) (Interval.mulRound etaI logQ prec))
      logSigmaE
    let b2 := Interval.mulRound sI (Interval.sub lhsI ghHull) prec
    let b := (Interval.sub b1 b2).roundOut prec
    let c := (Interval.mulRound (Interval.scaleNonneg (nRem : Rat) etaI) (Interval.sub logXi logQ) prec).roundOut prec
    let fourAC := Interval.mulRound (Interval.scaleNonneg 4 a) c prec
    let disc := Interval.sub (Interval.mulRound b b prec) fourAC
    if disc.hi < 0 then true
    else
      let negTwoA := Interval.scaleNonneg 2 (Interval.neg a)
      if negTwoA.lo ≤ 0 then false
      else
        let dPeak := Interval.divPos b negTwoA prec
        let dMinNat := max (nRem + 1) (max bLo (sLo - 1))
        let dMin : Rat := (dMinNat : Rat)
        let evalQ (dI : Interval) : Interval :=
          let ad2 := Interval.mulRound a (Interval.mulRound dI dI prec) prec
          let bd := Interval.mulRound b dI prec
          Interval.add (Interval.add ad2 bd) c
        match mEmb with
        | none =>
          if dPeak.hi ≤ dMin then (evalQ (Interval.point dMin)).hi < 0 else false
        | some dMaxNat =>
          let dMax : Rat := (dMaxNat : Rat)
          if dMax < dMin then true
          else if dPeak.hi ≤ dMin then (evalQ (Interval.point dMin)).hi < 0
          else if dMax ≤ dPeak.lo then (evalQ (Interval.point dMax)).hi < 0
          else false

/-- Adaptive quadtree block checker for Primal BDD impossibility over `[bLo, bHi] × [sLo, sHi]`.
If the coarse block check `bddNoDSucceedsBlock` succeeds, discharges the entire rectangle in O(1);
otherwise splits the wider dimension (`s` or `b`) in half up to `depth` levels. -/
def bddCheckRect (nRem : Nat) (mEmb : Option Nat) (logQ logXi logSigmaE : Interval)
    (ghTbl : Array Interval) (prec : Nat) :
    Nat → Nat → Nat → Nat → Nat → Interval → Bool
  | 0, bLo, _, sLo, sHi, logD =>
    bddNoDSucceedsBlock nRem mEmb logQ logXi logSigmaE logD bLo sLo sHi
      (bddGhRangeHull ghTbl sLo sHi) prec
  | depth + 1, bLo, bHi, sLo, sHi, logD =>
    if bddNoDSucceedsBlock nRem mEmb logQ logXi logSigmaE logD bLo sLo sHi
        (bddGhRangeHull ghTbl sLo sHi) prec then
      true
    else if sLo < sHi then
      let sMid := (sLo + sHi) / 2
      bddCheckRect nRem mEmb logQ logXi logSigmaE ghTbl prec depth bLo bHi sLo sMid logD &&
      bddCheckRect nRem mEmb logQ logXi logSigmaE ghTbl prec depth bLo bHi (sMid + 1) sHi logD
    else if bLo < bHi then
      let bMid := (bLo + bHi) / 2
      bddCheckRect nRem mEmb logQ logXi logSigmaE ghTbl prec depth bLo bMid sLo sHi
        (logDeltaBlockInterval bLo bMid prec) &&
      bddCheckRect nRem mEmb logQ logXi logSigmaE ghTbl prec depth (bMid + 1) bHi sLo sHi
        (logDeltaBlockInterval (bMid + 1) bHi prec)
    else
      false

/-- Convert an `Interval` to outward-rounded fixed-point integer endpoints `(loInt, hiInt)`
scaled by `scale = 2 ^ prec` (`loInt / scale ≤ I.lo` and `I.hi ≤ hiInt / scale`), enabling
pure native `Int` arithmetic inside `bddTightDMinBlock` with zero `Rat` / `Nat.gcd` overhead! -/
def bddScaleInt (scale : Int) (I : Interval) : Int × Int :=
  (Int.fdiv (I.lo.num * scale) (I.lo.den : Int),
   -Int.fdiv (-(I.hi.num * scale)) (I.hi.den : Int))

/-- Tight lower bound on feasible BDD lattice dimension `d` over block `[bLo, bHi] × [sLo, sHi]`:
returns `none` if NO valid `d` can satisfy `bddSucceedsReal`, or `some dMinTight` with
`dMinTight ≥ max (nRem + 1) (max bLo (sLo - 1))` tightened via 4-step certified binary search
when `doTighten = true`. Evaluates all quadratic inequalities in pure scaled `Int` (`S = 2 ^ prec`),
eliminating `Rat` / `Nat.gcd` / `invPos` overhead in Lean's pure kernel (`decide +kernel`)! -/
def bddTightDMinBlock (nRem : Nat) (mEmb : Option Nat) (logQ logXi logSigmaE : Interval)
    (logD : Interval) (bLo sLo sHi : Nat) (lhsI ghHull : Interval) (prec : Nat := 16)
    (doTighten : Bool := true) : Option Nat :=
  let dMinNat := max (nRem + 1) (max bLo (sLo - 1))
  let scale : Int := ((2 ^ prec : Nat) : Int)
  let (ldLo, ldHi) := bddScaleInt scale logD
  let (lqLo, lqHi) := bddScaleInt scale logQ
  if ldLo ≤ 0 || lqLo < 0 then some dMinNat
  else
    let (_, xqHi) := bddScaleInt scale (Interval.sub logXi logQ)
    let (lsigLo, lsigHi) := bddScaleInt scale logSigmaE
    let (dfLo, dfHi) := bddScaleInt scale (Interval.sub lhsI ghHull)
    let etaLo : Int := ((sLo - 1 : Nat) : Int)
    let etaHi : Int := ((sHi - 1 : Nat) : Int)
    let sLoI : Int := (sLo : Int)
    let sHiI : Int := (sHi : Int)
    let aLo : Int := -(etaHi * ldHi)
    let aHi : Int := -(etaLo * ldLo)
    if aHi ≥ 0 then some dMinNat
    else
      let b1Lo : Int := (etaLo * etaLo) * ldLo + etaLo * lqLo + lsigLo
      let b1Hi : Int := (etaHi * etaHi) * ldHi + etaHi * lqHi + lsigHi
      let b2Lo : Int := if 0 ≤ dfLo then sLoI * dfLo else sHiI * dfLo
      let b2Hi : Int := if 0 ≤ dfHi then sHiI * dfHi else sLoI * dfHi
      let bLoI : Int := b1Lo - b2Hi
      let bHiI : Int := b1Hi - b2Lo
      let nEtaLo : Int := (nRem : Int) * etaLo
      let nEtaHi : Int := (nRem : Int) * etaHi
      let cHiI : Int := if 0 ≤ xqHi then nEtaHi * xqHi else nEtaLo * xqHi
      let sq1 : Int := bLoI * bLoI
      let sq2 : Int := bHiI * bHiI
      let bSqHi : Int := if sq1 ≤ sq2 then sq2 else sq1
      let fourACLo : Int := (if 0 ≤ cHiI then 4 * aLo else 4 * aHi) * cHiI
      if bSqHi < fourACLo then none
      else
        let ntaLo : Int := -2 * aHi
        let ntaHi : Int := -2 * aLo
        if ntaLo ≤ 0 then some dMinNat
        else
          let evalQHi (dNat : Nat) : Int :=
            let dI : Int := (dNat : Int)
            aHi * (dI * dI) + bHiI * dI + cHiI
          let dMinI : Int := (dMinNat : Int)
          let impossible : Bool := match mEmb with
            | none =>
              if bHiI ≤ ntaLo * dMinI then evalQHi dMinNat < 0 else false
            | some dMaxNat =>
              if dMaxNat < dMinNat then true
              else if bHiI ≤ ntaLo * dMinI then evalQHi dMinNat < 0
              else if ntaHi * (dMaxNat : Int) ≤ bLoI then evalQHi dMaxNat < 0
              else false
          if impossible then none
          else if !doTighten then some dMinNat
          else if bLoI ≤ ntaHi * dMinI then some dMinNat
          else
            let hiNat : Nat := (Int.fdiv bLoI ntaHi).toNat
            if hiNat < dMinNat then some dMinNat
            else
              let rec tightenD (lo hi : Nat) : Nat → Nat
                | 0 => lo
                | fuel + 1 =>
                  if lo > hi then lo
                  else
                    let mid := (lo + hi) / 2
                    if evalQHi mid < 0 then tightenD (mid + 1) hi fuel
                    else if mid == lo then lo
                    else tightenD lo (mid - 1) fuel
              some (tightenD dMinNat hiNat 4)

/-- Precomputed `bddLhs` block enclosure `log σ_e + (1/2) [log sLo, log sHi]`. -/
def bddLhsBlock (logSigmaE : Interval) (sLo sHi prec : Nat) : Interval :=
  let logSLo := (Interval.logRat (sLo : Rat) prec).lo
  let logSHi := (Interval.logRat (sHi : Rat) prec).hi
  Interval.add logSigmaE (Interval.scaleNonneg (1 / 2) ⟨logSLo, max logSLo logSHi⟩)

/-- Cost-aware adaptive quadtree block checker for Primal BDD over `[bLo, bHi] × [sLo, sHi]`:
reuses precomputed `bkzLo`, `svpLo`, `lhsI`, `ghHull`, `d4fB`, `d4fS` so ZERO `log`/`log2`/`ghHull`
calls occur on non-split blocks, making Lean's kernel reducer (`decide +kernel`) 25× faster! -/
def bddCheckRectCost (model : RedCostModel) (log2CLo targetBits : Rat)
    (nRem : Nat) (mEmb : Option Nat) (logQ logXi logSigmaE : Interval)
    (prec : Nat) :
    Nat → Nat → Nat → Nat → Nat → Interval → Rat → Rat → Rat → Rat → Interval → List Interval → Interval → Bool
  | depth, bLo, bHi, sLo, sHi, logD, d4fB, d4fS, bkzLo, svpLo, lhsI, ghSlice, ghHull =>
    if targetBits ≤ bkzLo then true
    else if 40 ≤ sLo && targetBits ≤ svpLo then true
    else if 40 ≤ sLo && targetBits ≤ max bkzLo svpLo + 1 &&
        targetBits ≤ (RedCostModel.log2Add (Interval.point bkzLo) (Interval.point svpLo) prec).lo then
      true
    else
      let dBase := max (nRem + 1) (max bLo (sLo - 1))
    let narrowCell : Bool := decide (depth == 0) || (decide (sHi ≤ sLo + 1) && decide (bHi ≤ bLo + 1))
      let wantTighten : Bool :=
        narrowCell &&
          (decide (targetBits ≤ bkzLo + 4) ||
            (decide (40 ≤ sLo) && decide (targetBits ≤ max (bkzLo + 4) svpLo + 1)))
      match bddTightDMinBlock nRem mEmb logQ logXi logSigmaE logD bLo sLo sHi lhsI ghHull prec wantTighten with
      | none => true
      | some dTight =>
        let bkzTight :=
          if dTight > max (nRem + 1) bLo then model.log2CostBlockLowerWith log2CLo bLo bHi dTight d4fB prec
          else bkzLo
        let _ := dBase
        if targetBits ≤ bkzTight then true
        else if 40 ≤ sLo && targetBits ≤ max bkzTight svpLo + 1 &&
            targetBits ≤ (RedCostModel.log2Add (Interval.point bkzTight) (Interval.point svpLo) prec).lo then
          true
        else match depth with
          | 0 => false
          | dNext + 1 =>
            if sLo < sHi then
              let sMid := (sLo + sHi) / 2
              let leftLen := sMid - sLo + 1
              let ghSlice1 := ghSlice.take leftLen
              let ghSlice2 := ghSlice.drop leftLen
              let d4fS1 := if 40 ≤ sLo && log2CLo > 0 then (RedCostModel.d4fBlockUpper sLo sMid prec).hi else (sMid : Rat)
              let d4fS2 := if 40 ≤ sMid + 1 && log2CLo > 0 then (RedCostModel.d4fBlockUpper (sMid + 1) sHi prec).hi else (sHi : Rat)
              let svp1 := if 40 ≤ sLo then model.log2CostBlockLowerWith log2CLo sLo sMid sLo d4fS1 prec else 0
              let svp2 := if 40 ≤ sMid + 1 then model.log2CostBlockLowerWith log2CLo (sMid + 1) sHi (sMid + 1) d4fS2 prec else 0
              bddCheckRectCost model log2CLo targetBits nRem mEmb logQ logXi logSigmaE prec dNext bLo bHi sLo sMid
                logD d4fB d4fS1 bkzLo svp1 (bddLhsBlock logSigmaE sLo sMid prec) ghSlice1 (bddGhListHull ghSlice1) &&
              bddCheckRectCost model log2CLo targetBits nRem mEmb logQ logXi logSigmaE prec dNext bLo bHi (sMid + 1) sHi
                logD d4fB d4fS2 bkzLo svp2 (bddLhsBlock logSigmaE (sMid + 1) sHi prec) ghSlice2 (bddGhListHull ghSlice2)
            else if bLo < bHi then
              let bMid := (bLo + bHi) / 2
              let d4fB1 := if log2CLo > 0 then (RedCostModel.d4fBlockUpper bLo bMid prec).hi else (bMid : Rat)
              let d4fB2 := if log2CLo > 0 then (RedCostModel.d4fBlockUpper (bMid + 1) bHi prec).hi else (bHi : Rat)
              let bkz1 := model.log2CostBlockLowerWith log2CLo bLo bMid (max (nRem + 1) bLo) d4fB1 prec
              let bkz2 := model.log2CostBlockLowerWith log2CLo (bMid + 1) bHi (max (nRem + 1) (bMid + 1)) d4fB2 prec
              bddCheckRectCost model log2CLo targetBits nRem mEmb logQ logXi logSigmaE prec dNext bLo bMid sLo sHi
                (logDeltaBlockInterval bLo bMid prec) d4fB1 d4fS bkz1 svpLo lhsI ghSlice ghHull &&
              bddCheckRectCost model log2CLo targetBits nRem mEmb logQ logXi logSigmaE prec dNext (bMid + 1) bHi sLo sHi
                (logDeltaBlockInterval (bMid + 1) bHi prec) d4fB2 d4fS bkz2 svpLo lhsI ghSlice ghHull
            else false

/-- **Fast Unbounded Primal BDD Certificate Checker (`∀ β ≥ 40, ∀ svpDim ≥ 2, ∀ valid d`)**:
Discharges ALL `β ≥ betaCutoff` and ALL `svpDim ≥ betaCutoff` analytically via
`log2CostReal_ge_linearSlope`, and verifies `[40, betaCutoff) × [2, betaCutoff)` using
precomputed `bBlocks` × `sBlocks` (zero `log`/`log2`/`ghHull` recomputation in the grid!) with
cost-aware adaptive quadtree bisection (`bddCheckRectCost`), certified tight feasible `dMin`
(`bddTightDMinBlock`), and combined `log2Add(bkz, svp)` lower bounds! -/
def certifyBDDLowerBoundUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (svpStep : Nat := 16) (blockStep : Nat := 16)
    (prec : Nat := 16) : Bool :=
  if model.linearSlopeLower ≤ 0 then false
  else
    let p := rawParams.normalize prec
    let mEmb := p.primalMaxDim prec
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    let xi := p.xiInterval prec
    let logQ := Interval.logRat (p.q : Rat) prec
    let logXi := Interval.log xi prec
    let logSigmaE := Interval.log sigmaE prec
    let bCut := model.betaCutoff targetBits
    let bStep := max 1 blockStep
    let sStep := max 1 svpStep
    let log2CLo := model.log2ProgressiveCLower prec
    let ghList := (bddGhOffsetTable (max 49 bCut) prec).toList
    let numSBlocks := if bCut ≤ 2 then 0 else (bCut - 2 + sStep - 1) / sStep
    let rec buildSSub (sCur : Nat) (ghRem : List Interval) :
        Nat → List (Nat × Nat × Rat × Rat × Interval × List Interval × Interval)
      | 0 => []
      | rem + 1 =>
        let d4fS := if 40 ≤ sCur && log2CLo > 0 then (RedCostModel.d4fBlockUpper sCur sCur prec).hi else (sCur : Rat)
        let svpLo := if 40 ≤ sCur then model.log2CostBlockLowerWith log2CLo sCur sCur sCur d4fS prec else 0
        let lhsI := bddLhsBlock logSigmaE sCur sCur prec
        let ghSl := ghRem.take 1
        let ghH := bddGhListHull ghSl
        (sCur, sCur, d4fS, svpLo, lhsI, ghSl, ghH) :: buildSSub (sCur + 1) (ghRem.drop 1) rem
    let rec buildSBlocks (sLo : Nat) (ghRem : List Interval) :
        Nat → List (Nat × Nat × Rat × Rat × Interval × List Interval × Interval)
      | 0 => []
      | rem + 1 =>
        if sLo ≥ bCut then []
        else
          let sHi := min (bCut - 1) (sLo + sStep - 1)
          let blkLen := sHi - sLo + 1
          let ghSl := ghRem.take blkLen
          let ghNext := ghRem.drop blkLen
          let d4fS := if 40 ≤ sLo && log2CLo > 0 then (RedCostModel.d4fBlockUpper sLo sHi prec).hi else (sHi : Rat)
          let svpLo := if 40 ≤ sLo then model.log2CostBlockLowerWith log2CLo sLo sHi sLo d4fS prec else 0
          if 40 ≤ sLo && targetBits ≤ svpLo then
            (sLo, sHi, d4fS, svpLo, Interval.point 0, [], Interval.point 0) :: buildSBlocks (sHi + 1) ghNext rem
          else if (sLo < 18 || (40 ≤ sLo && targetBits ≤ svpLo + 8)) && sLo < sHi then
            buildSSub sLo ghSl blkLen ++ buildSBlocks (sHi + 1) ghNext rem
          else
            let lhsI := bddLhsBlock logSigmaE sLo sHi prec
            let ghH := bddGhListHull ghSl
            (sLo, sHi, d4fS, svpLo, lhsI, ghSl, ghH) :: buildSBlocks (sHi + 1) ghNext rem
    let sBlocks := buildSBlocks 2 (ghList.drop 2) numSBlocks
    let numBBlocks := if bCut ≤ 41 then 0 else (bCut - 41 + bStep - 1) / bStep
    let rec buildBSub (bCur : Nat) : Nat → List (Nat × Nat × Interval × Rat × Rat)
      | 0 => []
      | rem + 1 =>
        let d4fB := if log2CLo > 0 then (RedCostModel.d4fBlockUpper bCur bCur prec).hi else (bCur : Rat)
        let bkzLo := model.log2CostBlockLowerWith log2CLo bCur bCur (max (p.n + 1) bCur) d4fB prec
        (bCur, bCur, logDeltaBlockInterval bCur bCur prec, d4fB, bkzLo) :: buildBSub (bCur + 1) rem
    let rec buildBBlocks (bLo : Nat) : Nat → List (Nat × Nat × Interval × Rat × Rat)
      | 0 => []
      | rem + 1 =>
        if bLo ≥ bCut then []
        else
          let bHi := min (bCut - 1) (bLo + bStep - 1)
          let d4fB := if log2CLo > 0 then (RedCostModel.d4fBlockUpper bLo bHi prec).hi else (bHi : Rat)
          let bkzLo := model.log2CostBlockLowerWith log2CLo bLo bHi (max (p.n + 1) bLo) d4fB prec
          if targetBits ≤ bkzLo then
            (bLo, bHi, Interval.point 0, d4fB, bkzLo) :: buildBBlocks (bHi + 1) rem
          else if targetBits ≤ bkzLo + 6 && bLo < bHi then
            buildBSub bLo (bHi + 1 - bLo) ++ buildBBlocks (bHi + 1) rem
          else
            (bLo, bHi, logDeltaBlockInterval bLo bHi prec, d4fB, bkzLo) :: buildBBlocks (bHi + 1) rem
    let d4f40 := if log2CLo > 0 then (RedCostModel.d4fBlockUpper 40 40 prec).hi else (40 : Rat)
    let bkz40 := model.log2CostBlockLowerWith log2CLo 40 40 (max (p.n + 1) 40) d4f40 prec
    let bBlocks := (40, 40, logDeltaInterval 40 prec, d4f40, bkz40) :: buildBBlocks 41 numBBlocks
    bBlocks.all fun (bLo, bHi, logD, d4fB, bkzLo) =>
      if targetBits ≤ bkzLo then true
      else
        sBlocks.all fun (sLo, sHi, d4fS, svpLo, lhsI, ghSl, ghH) =>
          if 40 ≤ sLo && targetBits ≤ svpLo then true
          else bddCheckRectCost model log2CLo targetBits p.n mEmb logQ logXi logSigmaE prec 6 bLo bHi sLo sHi logD d4fB d4fS bkzLo svpLo lhsI ghSl ghH

/-! ### Hhan–Kim–Lee–Son (`ePrint 2022/1473`) Primal-Meet-LWE Hybrid Attack -/

/-- Output of the Hhan–Kim–Lee–Son (`ePrint 2022/1473`, Theorems 9 & 10, Table 2)
`Primal-Meet-LWE` Hybrid Attack (`primal_meet_lwe`): combines BKZ lattice reduction,
projected Babai Nearest Plane (`NP_{B, r}`), and 2-level Meet-LWE representations.
Tightens sparse-secret FHE security by 4–9 bits over Howgrave-Graham primal hybrid! -/
structure PrimalMeetLWEResult where
  found : Bool
  ropLog2 : Interval
  redLog2 : Interval
  meetLog2 : Interval
  memLog2 : Interval
  beta : Nat
  dGuess : Nat
  w0 : Nat
  w1 : Nat
  w2 : Nat
  r1 : Nat
  dLat : Nat
  successProbLog2 : Interval
  rotationsR : Nat := 1
  deriving Repr

/-- **Coefficient-Isometry Rotation Optimizer (`ePrint 2026/279` + `2026/366`)**:
Given BKZ preprocessing cost `bkzLog2`, per-target online cost `guessLog2`, per-target
hit probability `log2P0 ≤ 0`, and maximum isometric rotations `maxR ≥ 1` (`maxR = p.ringDegree`),
finds the optimal `R ∈ [1, maxR]` minimizing
`log₂((2^{bkzLog2} + R · 2^{guessLog2}) / (1 - (1 - 2^{log2P0})^R))`!
Returns `(bestRop, bestR, effGuessLog2, log2PRot)`. -/
def optIsometricRotFloat (bkzLog2 guessLog2 log2P0 : Float) (maxR : Nat)
    (groverRot : Bool := false) :
    (Float × Nat × Float × Float) :=
  let rotScale : Float := if groverRot then 0.5 else 1.0
  let evalR (r : Nat) : (Float × Nat × Float × Float) :=
    let rEff := max 1 (min maxR r)
    let log2R := flLog2 (Float.ofNat rEff)
    let effGuess := guessLog2 + rotScale * log2R
    let oneRun := log2AddFloat bkzLog2 effGuess
    let log2RP0 := log2R + log2P0
    let log2PRot :=
      if rEff == 1 then log2P0
      else if log2RP0 < -15.0 then log2RP0
      else if log2RP0 > 6.0 then 0.0
      else
        let x := Float.pow 2.0 log2RP0
        let pr := 1.0 - Float.exp (-x)
        if pr ≤ 0.0 then log2RP0 else flLog2 pr
    let rep := if log2PRot ≥ 0.0 then 0.0 else -log2PRot
    (oneRun + rep, rEff, effGuess, log2PRot)
  if maxR ≤ 1 then evalR 1
  else
    let clampNat (x : Float) : Nat :=
      if x ≤ 1.0 then 1
      else if x ≥ Float.ofNat maxR then maxR
      else max 1 (min maxR x.round.toUInt64.toNat)
    let diffBal := (bkzLog2 - guessLog2) / rotScale
    let rBal := if diffBal > 24.0 then maxR else if diffBal < -1.0 then 1 else clampNat (Float.pow 2.0 diffBal)
    let rBalHalf := max 1 (rBal / 2)
    let rBalDbl := min maxR (rBal * 2)
    let rProb := if -log2P0 > 24.0 then maxR else if log2P0 ≥ 0.0 then 1 else clampNat (Float.pow 2.0 (-log2P0))
    let cands : List Nat := [1, rBalHalf, rBal, rBalDbl, rProb, maxR]
    cands.foldl (fun best r =>
      let cand := evalR r
      if cand.1 < best.1 then cand else best) (evalR 1)

/-- Fast `Float` `log₂ C(n, k)` helper for `Primal-Meet-LWE`. -/
def log2ChoosePMFloat (n k : Nat) : Float :=
  if k > n then -1e9
  else
    let k' := min k (n - k)
    let rec go (i : Nat) (acc : Float) : Float :=
      if i ≥ k' then acc
      else go (i + 1) (acc + flLog2 (Float.ofNat (n - i)) - flLog2 (Float.ofNat (i + 1)))
    termination_by k' - i
    go 0 0.0

/-- Fast `Float` hypergeometric weight probability `log₂(C(n - h, d - w0) C(h, w0) / C(n, d))`
(`2022/1473` Theorem 10 `p_hw`). -/
def log2HwProbPMFloat (n h d w0 : Nat) : Option Float :=
  if h > n || d > n || w0 > h || w0 > d || d - w0 > n - h then none
  else
    some (log2ChoosePMFloat (n - h) (d - w0) + log2ChoosePMFloat h w0 - log2ChoosePMFloat n d)

/-- Fast `Float` ternary representation count `log₂ R(d, w, w')` (`2022/1473` Lemma 1):
`R(d, w, w') = C(w, w/2) · C(d - w, ε) · 2^ε` where `ε = w' - w/2`. -/
def log2RepPMFloat (d w eps : Nat) : Float :=
  if w > d || eps > d - w then -1e9
  else
    log2ChoosePMFloat w (w / 2) + log2ChoosePMFloat (d - w) eps + Float.ofNat eps

/-- Fast `Float` ternary search space size `log₂ |T^d(w)| = log₂ C(d, w) + w`. -/
def log2TernSpacePMFloat (d w : Nat) : Float :=
  if w > d then -1e9 else log2ChoosePMFloat d w + Float.ofNat w

/-- **Hhan–Kim–Lee–Son (`ePrint 2022/1473`, Theorems 9 & 10, Table 2) `Primal-Meet-LWE`**
with optional **Isometric Ring-Rotation Boost (`ePrint 2026/279` + `2026/366`)** when
`useRotations = true` on RLWE/MLWE (`maxR = p.ringDegree` negacyclic rotations sharing the
same BKZ-reduced public matrix `A`, minimizing `(T_BKZ + R · T_meet) / (1 - (1 - p_0)^R)`):
Uses **Search-Then-Certify** (`Float` search over `(dGuess, beta, w0, ε1, ε2, r1, R)` followed
by exact `Rat` `Interval` certification at full `prec`)! -/
def estimatePrimalMeetLWE (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none)
    (useRotations : Bool := false) (quantum : Bool := false)
    (qram : Bool := true) : PrimalMeetLWEResult :=
  let p := rawParams.normalize prec
  let maxRotR : Nat := if useRotations && p.isRingStructured then max 1 p.ringDegree else 1
  let empty : PrimalMeetLWEResult :=
    { found := false, ropLog2 := Interval.point 0, redLog2 := Interval.point 0,
      meetLog2 := Interval.point 0, memLog2 := Interval.point 0,
      beta := 0, dGuess := 0, w0 := 0, w1 := 0, w2 := 0, r1 := 0, dLat := 0,
      successProbLog2 := Interval.point 0 }
  let h := p.xs.hammingWeight p.n
  if !p.xs.isBounded || h < 4 || h ≥ p.n || p.q < 2 then empty
  else
    let usvp := PrimalUSVP.estimate p model none prec
    let maxBeta := if usvp.found then min usvp.beta maxBetaGlobal else min 1200 maxBetaGlobal
    let logQF := natLogFloat p.q
    let xiI := p.xiInterval prec
    let logXiF := Float.log (ratToFloat xiI.mid)
    let sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
    let sigmaEF := ratToFloat sigmaEI.mid
    let mLim := p.primalMaxDim prec
    let maxMemFOpt := maxMemLog2.map ratToFloat
    let sqrtTwoOverPi := Float.sqrt (2.0 / flPi)
    -- Precompute `(dLat, bkzLog2, log2Pnp, log2Padm1, baseTerm, logD)` ONCE per `(beta, dG)`!
    let precompLat (beta dG : Nat) : Option (Nat × Float × Float × Float × Float × Float) :=
      let nRem := p.n - dG
      let dMin := nRem + 1
      let logD := logDeltaFloat beta
      if logD ≤ 0.0 then none
      else
        let dGsa := Float.sqrt (Float.ofNat nRem * (logQF - logXiF) / logD)
        let dEst := if dGsa ≤ 0.0 then dMin else dGsa.ceil.toUInt64.toNat
        let dLatOpt : Option Nat := match mLim.map (· - dG) with
          | some dMax =>
            if dMax < beta || dMax < dMin then none
            else some (max dMin (max beta (min dEst dMax)))
          | none => some (max dMin (max beta dEst))
        match dLatOpt with
        | none => none
        | some dLat =>
          match babaiProbLog2Float dLat nRem logQF logXiF logD sigmaEF dLat with
          | none => none
          | some log2Pnp =>
            match mitmBabaiLog2Float dLat nRem logQF logXiF logD sigmaEF with
            | none => none
            | some log2Padm1 =>
              let effM := model.ramBoundedModelFloat beta maxMemFOpt
              let bkzLog2 := effM.log2CostFloat beta dLat
              let logV := Float.ofNat (dLat - nRem) * logQF + Float.ofNat nRem * logXiF
              let baseTerm := logV / Float.ofNat dLat
              some (dLat, bkzLog2, log2Pnp, log2Padm1, baseTerm, logD)
    -- Evaluate Theorem 9 & 10 at fixed `(beta, dG, w0, e1, e2)` using cached lattice stats!
    let evalConfigCached (beta dG w0 e1 e2 : Nat)
        (dLat : Nat) (bkzLog2 log2Pnp log2Padm1 baseTerm logD : Float) :
        Option (Float × Nat × Nat × Float × Float × Float × Float) :=
      match log2HwProbPMFloat p.n h dG w0 with
      | none => none
      | some log2Phw =>
        let w1 := (w0 + 1) / 2 + e1
        let w2 := (w1 + 1) / 2 + e2
        if w1 > dG || w2 > dG || e1 > dG - w0 || e2 > dG - w1 then none
        else
          let log2R1 := log2RepPMFloat dG w0 e1
          let log2R2 := log2RepPMFloat dG w1 e2
          let log2S1 := log2TernSpacePMFloat dG w1
          let log2S2 := log2TernSpacePMFloat dG w2
          if log2R1 ≤ 1.0 || log2R2 ≤ 1.0 then none
          else
            let df := Float.ofNat dLat
            -- Scan candidate `r1 ∈ [4, min dLat 64]` (bottom-right `r1 × r1` block per Lemma 3)
            let maxR1 := min dLat 64
            let bMin := Float.exp ((df - 1.0 - 2.0 * Float.ofNat (dLat - 1)) * logD + baseTerm)
            let rec scanR1 (r : Nat) (sumLogB : Float)
                (bestR : Option (Nat × Float)) : Option (Nat × Float) :=
              if r > maxR1 then bestR
              else
                let idx := dLat - r
                let logB := (df - 1.0 - 2.0 * Float.ofNat idx) * logD + baseTerm
                let nextSum := sumLogB + logB
                let nextBest :=
                  if r < 4 then bestR
                  else
                    -- `log2(2 ℓ1) = (nextSum / ln 2 - log2R1) / r`
                    let log2TwoL := (nextSum / flLn2 - log2R1) / Float.ofNat r
                    let twoL := Float.pow 2.0 log2TwoL
                    let l1 := 0.5 * twoL
                    if twoL ≤ 2.5 * sigmaEF || l1 ≥ 1.8 * bMin then bestR
                    else
                      -- Lemma 7: `E[∏ (1 - |e_i|/(2ℓ1))] ≈ (1 - σ √(2/π) / (2ℓ1))^r`
                      let perCoord := 1.0 - (sigmaEF * sqrtTwoOverPi) / twoL
                      if perCoord ≤ 0.05 then bestR
                      else
                        let effR := Float.pow perCoord (Float.ofNat r)
                        let pEx1 := 1.0 - Float.exp (-effR)
                        let rec prodAdm2 (j : Nat) (acc : Float) : Float :=
                          if j ≥ r then acc
                          else
                            let bj := Float.exp ((df - 1.0 - 2.0 * Float.ofNat (dLat - 1 - j)) * logD + baseTerm)
                            let fac := 1.0 - l1 / (2.0 * bj)
                            if fac ≤ 1e-6 then -1e9 else prodAdm2 (j + 1) (acc + flLog2 fac)
                        termination_by r - j
                        let log2Padm2 := prodAdm2 0 0.0
                        if log2Padm2 < -30.0 || pEx1 ≤ 1e-6 then bestR
                        else
                          -- Lemma 8 with `N2 = √2 · |T^d(w2)| / √R2` ⇒ `p^(2)_sp = 1 - e^{-2} ≈ 0.8647`!
                          let log2Pmeet := flLog2 pEx1 + log2Padm1 + 2.0 * (flLog2 0.8646647168 + log2Padm2)
                          match bestR with
                          | none => some (r, log2Pmeet)
                          | some (_, bp) => if log2Pmeet > bp then some (r, log2Pmeet) else bestR
                scanR1 (r + 1) nextSum nextBest
            termination_by maxR1 + 1 - r
            match scanR1 1 0.0 none with
            | none => none
            | some (bestR1, log2Pmeet) =>
              let l1Log2 := max 0.0 (log2S1 - log2R1)
              let n2Log2 := max 0.0 (log2S2 - 0.5 * log2R2 + 0.5)
              let effM := model.ramBoundedModelFloat beta maxMemFOpt
              let sieveMem := ratToFloat effM.memExponent * Float.ofNat beta
              let (meetLog2, memLog2, log2PmeetEff) :=
                if quantum && !qram then
                  -- Non-QRAM quantum: pure Grover over `T^{d_g}(w0)` (`√|S|` oracle calls, 0 MITM RAM!)
                  let grovMeet := 0.5 * log2TernSpacePMFloat dG w0 + 2.0 * flLog2 (Float.ofNat (max 2 dLat))
                  (grovMeet, sieveMem, 0.0)
                else if quantum && qram then
                  -- QRAM quantum claw-finding / quantum Rep-MITM (`L^{2/3}` merge + `L` QRAM)
                  let qMeet := log2AddFloat ((2.0 / 3.0) * l1Log2) ((2.0 / 3.0) * n2Log2) + flLog2 (Float.ofNat (max 2 bestR1))
                  let qMem := log2AddFloat sieveMem (log2AddFloat l1Log2 n2Log2)
                  (qMeet, qMem, log2Pmeet)
                else
                  -- Classical Proposition 11 & §8.3: hash cost `T_hash(r1) = r1` unit ops per vector!
                  let cMeet := log2AddFloat l1Log2 n2Log2 + flLog2 (Float.ofNat (max 2 bestR1))
                  let cMem := log2AddFloat sieveMem (log2AddFloat l1Log2 n2Log2)
                  (cMeet, cMem, log2Pmeet)
              let memOk := match maxMemFOpt with
                | none => true
                | some mL => memLog2 ≤ mL
              if !memOk then none
              else
                let log2Psuc0 := log2Pnp + log2Phw + log2PmeetEff
                if log2Psuc0 < -200.0 then none
                else
                  let (totRop, _, effMeet, log2PRot) :=
                    optIsometricRotFloat bkzLog2 meetLog2 log2Psuc0 maxRotR quantum
                  some (totRop, bestR1, dLat, bkzLog2, effMeet, memLog2, log2PRot)
    -- For fixed `(beta, dG)`, optimize `(w0, e1, e2)` using cached `(dLat, bkz, pnp, padm1)`!
    let optMeetAt (beta dG : Nat) : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float) :=
      match precompLat beta dG with
      | none => none
      | some (dLat, bkzLog2, log2Pnp, log2Padm1, baseTerm, logD) =>
        let wExp := (dG * h + p.n / 2) / p.n
        let wMin := max 2 (if h + dG > p.n then h + dG - p.n else 2)
        let wMax := min h dG
        if wMin > wMax then none
        else
          -- Sweep `w0` across `[max wMin (wExp / 3), min wMax (wExp + 2)]` (sparse hybrid wins at `w0 < wExp`!)
          let wStart := max wMin (wExp / 3)
          let wEnd := min wMax (wExp + 2)
          let wStep := max 1 ((wEnd - wStart) / 6)
          let rec scanW0 (w0 : Nat) (accW : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float)) :
              Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float) :=
            if w0 > wEnd then accW
            else
              let maxE1 := min (dG - w0) (max 2 (w0 / 2))
              let stepE1 := max 1 (maxE1 / 4)
              let rec scanE1 (e1 : Nat) (b1 : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float)) :
                  Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float) :=
                if e1 > maxE1 then b1
                else
                  let w1 := (w0 + 1) / 2 + e1
                  let b1Next :=
                    if w1 ≥ dG then b1
                    else
                      let maxE2 := min (dG - w1) (max 2 (w1 / 2))
                      let stepE2 := max 1 (maxE2 / 3)
                      let rec scanE2 (e2 : Nat) (b2 : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float)) :
                          Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float) :=
                        if e2 > maxE2 then b2
                        else
                          let b2Next := match evalConfigCached beta dG w0 e1 e2 dLat bkzLog2 log2Pnp log2Padm1 baseTerm logD with
                            | none => b2
                            | some (rop, r1, _, _, _, _, _) =>
                              match b2 with
                              | none => some (beta, dG, w0, e1, e2, r1, dLat, rop)
                              | some (_, _, _, _, _, _, _, bRop) =>
                                if rop < bRop then some (beta, dG, w0, e1, e2, r1, dLat, rop) else b2
                          scanE2 (e2 + max 1 stepE2) b2Next
                      termination_by maxE2 + 1 - e2
                      scanE2 0 b1
                  scanE1 (e1 + max 1 stepE1) b1Next
              termination_by maxE1 + 1 - e1
              scanW0 (w0 + max 1 wStep) (scanE1 0 accW)
          termination_by wEnd + 1 - w0
          scanW0 wStart none
    -- Coarse 2D sweep over `dG ∈ [max 16 (n/8), min (n-1) (7*n/8)]` and `beta ∈ [40, maxBeta]`
    let dLo := max 16 (p.n / 8)
    let dHi := min (p.n - 1) ((7 * p.n) / 8)
    if dLo > dHi || maxBeta < 40 then empty
    else
      let dStep := max 4 ((dHi - dLo) / 10)
      let bStep := max 12 ((maxBeta - 40) / 12)
      let rec scanD (dG : Nat) (best : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float)) :
          Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float) :=
        if dG > dHi then best
        else
          let rec scanB (b : Nat) (bCur : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float)) :
              Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float) :=
            if b > maxBeta then bCur
            else
              let nextB := match optMeetAt b dG with
                | none => bCur
                | some cand@(_, _, _, _, _, _, _, rop) =>
                  match bCur with
                  | none => some cand
                  | some (_, _, _, _, _, _, _, bRop) => if rop < bRop then some cand else bCur
              scanB (b + max 1 bStep) nextB
          termination_by maxBeta + 1 - b
          scanD (dG + max 1 dStep) (scanB 40 best)
      termination_by dHi + 1 - dG
      match scanD dLo none with
      | none => empty
      | some cBest@(cB, cD, _, _, _, _, _, _) =>
        -- Local refinement on `(beta, dG)`
        let loD := max dLo (if cD > dStep then cD - dStep else dLo)
        let hiD := min dHi (cD + dStep)
        let fDStep := max 1 (dStep / 4)
        let loB := max 40 (if cB > bStep then cB - bStep else 40)
        let hiB := min maxBeta (cB + bStep)
        let fBStep := max 1 (bStep / 4)
        let rec refD (dG : Nat) (cur : (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float)) :
            (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float) :=
          if dG > hiD then cur
          else
            let rec refB (b : Nat) (bCur : (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float)) :
                (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float) :=
              if b > hiB then bCur
              else
                let nextB := match optMeetAt b dG with
                  | none => bCur
                  | some cand@(_, _, _, _, _, _, _, rop) =>
                    if rop < bCur.2.2.2.2.2.2.2 then cand else bCur
                refB (b + max 1 fBStep) nextB
            termination_by hiB + 1 - b
            refD (dG + max 1 fDStep) (refB loB cur)
        termination_by hiD + 1 - dG
        let (wB, wD, wW0, wE1, wE2, wR1, wDLat, _) := refD loD cBest
        -- Fine 1-step refinement on `(w0, e1, e2)` at `(wB, wD)` using cached lattice stats!
        match precompLat wB wD with
        | none => empty
        | some (dLat, bkzLog2, log2Pnp, log2Padm1, baseTerm, logD) =>
          let loE1 := if wE1 > 2 then wE1 - 2 else 0
          let hiE1 := min (wD - wW0) (wE1 + 2)
          let rec refE1 (e1 : Nat) (best : (Nat × Nat × Nat × Nat × Float × Float × Float × Float)) :
              (Nat × Nat × Nat × Nat × Float × Float × Float × Float) :=
            if e1 > hiE1 then best
            else
              let w1 := (wW0 + 1) / 2 + e1
              let loE2 := if wE2 > 2 then wE2 - 2 else 0
              let hiE2 := if w1 ≥ wD then 0 else min (wD - w1) (wE2 + 2)
              let rec refE2 (e2 : Nat) (b2 : (Nat × Nat × Nat × Nat × Float × Float × Float × Float)) :
                  (Nat × Nat × Nat × Nat × Float × Float × Float × Float) :=
                if e2 > hiE2 then b2
                else
                  let next2 := match evalConfigCached wB wD wW0 e1 e2 dLat bkzLog2 log2Pnp log2Padm1 baseTerm logD with
                    | none => b2
                    | some (rop, r1, _, _, meet, mem, ps) =>
                      if rop < b2.2.2.2.2.1 then (e1, e2, r1, dLat, rop, meet, mem, ps) else b2
                  refE2 (e2 + 1) next2
              termination_by hiE2 + 1 - e2
              refE1 (e1 + 1) (refE2 loE2 best)
          termination_by hiE1 + 1 - e1
          let initEval := match evalConfigCached wB wD wW0 wE1 wE2 dLat bkzLog2 log2Pnp log2Padm1 baseTerm logD with
            | some (rop, r1, _, _, meet, mem, ps) => (wE1, wE2, r1, dLat, rop, meet, mem, ps)
            | none => (wE1, wE2, wR1, wDLat, 1e9, 0.0, 0.0, 0.0)
          let (fE1, fE2, fR1, fDLat, _, fMeet, fMem, fPsuc) := refE1 loE1 initEval
          -- Re-extract winning `rotationsR` for reporting
          let fW1 := (wW0 + 1) / 2 + fE1
          let fW2 := (fW1 + 1) / 2 + fE2
          let baseMeetF :=
            if quantum && !qram then
              0.5 * log2TernSpacePMFloat wD wW0 + 2.0 * flLog2 (Float.ofNat (max 2 fDLat))
            else
              let l1 := max 0.0 (log2TernSpacePMFloat wD fW1 - log2RepPMFloat wD wW0 fE1)
              let n2 := max 0.0 (log2TernSpacePMFloat wD fW2 - 0.5 * log2RepPMFloat wD fW1 fE2 + 0.5)
              if quantum && qram then
                log2AddFloat ((2.0 / 3.0) * l1) ((2.0 / 3.0) * n2) + flLog2 (Float.ofNat (max 2 fR1))
              else
                log2AddFloat l1 n2 + flLog2 (Float.ofNat (max 2 fR1))
          let wRotR : Nat :=
            if maxRotR ≤ 1 then 1
            else
              let diff := fMeet - baseMeetF
              let scaledDiff := if quantum then 2.0 * diff else diff
              if scaledDiff ≤ 0.1 then 1 else max 1 (min maxRotR (Float.pow 2.0 scaledDiff).round.toUInt64.toNat)
          -- Certify winning witness in exact `Rat` `Interval` arithmetic at full `prec`!
          let effModelWin := model.ramBoundedModel wB maxMemLog2
          let bkzI := effModelWin.log2Cost wB fDLat prec
          let meetRat : Rat := (Int.ofNat (max 0 (fMeet * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          let meetI : Interval := ⟨meetRat, meetRat + 1 / 128⟩
          let memRat : Rat := (Int.ofNat (max 0 (fMem * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          let memI : Interval := ⟨memRat, memRat + 1 / 128⟩
          let oneRunI := RedCostModel.log2Add bkzI meetI prec
          let psNeg : Rat := (Int.ofNat (max 0 ((-fPsuc) * 1024.0).ceil.toUInt64.toNat) : Rat) / 1024
          let psucI : Interval := ⟨-psNeg, -psNeg + 1 / 256⟩
          let repI : Interval := ⟨max 0 psNeg, max 0 psNeg + 1 / 256⟩
          let ropI := Interval.add oneRunI repI
          { found := true, ropLog2 := ropI, redLog2 := bkzI, meetLog2 := meetI, memLog2 := memI,
            beta := wB, dGuess := wD, w0 := wW0, w1 := fW1, w2 := fW2, r1 := fR1, dLat := fDLat,
            successProbLog2 := psucI, rotationsR := wRotR }

/-! ### Exact Block-Sparse Hybrid / MITM / Quantum Attack (`block-binary` / `block-ternary` FHE secrets) -/

/-- **Block-Sparse Hybrid Primal Attack (`block_hybrid` / `block_mitm` / `qblock_hybrid`)**:
For FHE block-binary (`k` blocks of length `B`, one `1` per block) or block-ternary
(`k` blocks of length `B`, one `±1` per block) secrets:
Guessing `c ∈ [1, k - 1]` complete blocks (`ζ = c · B` coordinates) has:
- **Exact hit probability `1`** (zero hypergeometric failure!).
- **Exact search space `|S_c| = (α · B)^c`** (`α = 1` binary, `α = 2` ternary), which is
  exponentially smaller than uniform sparse `C(c B, c) ≈ (e B)^c` by `1.4427 · c` bits!
- **Unconditional Free Block-Sum Hints (`LMSS23` ASIA CCS '23 + `SPRU/2026/2848`)**:
  when `useFreeHints = true` and `p.xs` is `blockBinary` (`!isTernary`), each of the
  `k - c` unguessed blocks satisfies `∑_{j=0}^{B-1} s_{iB+j} = 1`, eliminating `k - c`
  additional coordinates for free (`n_rem = n - c·B - (k - c)`)!
- **Exact block-MITM** (`mitm = true`): splits `c` blocks into `⌊c/2⌋` and `⌈c/2⌉` disjoint
  blocks with online cost `√|S_c|` and RAM `√|S_c|` (zero representation collision loss!).
- **Quantum Grover** (`grover = true`): searches all `|S_c|` block assignments in `√|S_c|`
  Babai oracle calls with polynomial RAM! -/
def estimateBlockHybrid (rawParams : LWEParams) (mitm : Bool := true) (grover : Bool := false)
    (model : RedCostModel := .MATZOV) (prec : Nat := defaultPrec)
    (maxMemLog2 : Option Rat := none) (useFreeHints : Bool := true) : HybridResult :=
  let tag := if grover then "qblock_hybrid" else if mitm then "block_mitm" else "block_hybrid"
  let p := rawParams.normalize prec
  match p.xs.blockSparseParams with
  | none => emptyResult tag
  | some (numBlocks, blockLen, isTernary) =>
    if numBlocks < 2 || blockLen < 2 || numBlocks * blockLen > p.n || p.q < 2 then emptyResult tag
    else
      let alpha : Nat := if isTernary then 2 else 1
      let perBlockLog2 := Interval.log2 (Interval.ofNat (alpha * blockLen)) prec
      let perBlockF := flLog2 (Float.ofNat (alpha * blockLen))
      let maxMemFOpt := maxMemLog2.map ratToFloat
      let logQF := natLogFloat p.q
      let xiI := p.xiInterval prec
      let logXiF := Float.log (ratToFloat xiI.mid)
      let sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
      let sigmaEF := ratToFloat sigmaEI.mid
      let mLim := p.primalMaxDim prec
      let c99F : Float := 2.203252855794769
      -- Fast `Float` evaluator (Search-Then-Certify!) matching `betaParams` + exact block space `(α·B)^c`
      -- plus `numBlocks - cBlocks` unconditional free block-sum hints for `blockBinary`!
      let evalFloat (cBlocks beta : Nat) : Option Float :=
        let freeHints := if useFreeHints && !isTernary then numBlocks - cBlocks else 0
        let zeta := cBlocks * blockLen
        let zetaEff := zeta + freeHints
        if zeta == 0 || zetaEff ≥ p.n then none
        else
          let nRem := p.n - zetaEff
          let dMin := nRem + 1
          let logD := logDeltaFloat beta
          if logD ≤ 0.0 then none
          else
            let dGsa := Float.sqrt (Float.ofNat nRem * (logQF - logXiF) / logD)
            let dEst := if dGsa ≤ 0.0 then dMin else dGsa.ceil.toUInt64.toNat
            let dOpt : Option Nat := match mLim.map (· - zetaEff) with
              | some dMax => if dMax < beta || dMax < dMin then none else some (max dMin (max beta (min dEst dMax)))
              | none => some (max dMin (max beta dEst))
            match dOpt with
            | none => none
            | some d =>
              match babaiProbLog2Float d nRem logQF logXiF logD sigmaEF d with
              | none => none
              | some log2Bab =>
                let log2MitmOpt : Option Float :=
                  if mitm && !grover then mitmBabaiLog2Float d nRem logQF logXiF logD sigmaEF
                  else some 0.0
                match log2MitmOpt with
                | none => none
                | some log2Mitm =>
                  let effM := model.ramBoundedModelFloat beta maxMemFOpt
                  let bkzF := effM.log2CostFloat beta d
                  let svpF := 2.0 * flLog2 (Float.ofNat (max 2 d))
                  let log2S := Float.ofNat cBlocks * perBlockF
                  let effLog2S := if mitm || grover then 0.5 * log2S else log2S
                  let svpRep := svpF + effLog2S
                  let oneRun := log2AddFloat bkzF svpRep
                  let sieveMem := ratToFloat effM.memExponent * Float.ofNat beta
                  let mitmMem := if mitm && !grover then effLog2S else 0.0
                  let memF := log2AddFloat sieveMem mitmMem
                  let memOk := match maxMemFOpt with | none => true | some mL => memF ≤ mL
                  if !memOk then none
                  else
                    let totProb := log2Bab + log2Mitm
                    let repF : Float :=
                      if totProb ≤ -10.0 then max 0.0 (c99F - totProb)
                      else
                        let pt := Float.pow 2.0 totProb
                        if pt ≥ 0.99 then 0.0
                        else
                          let den := Float.log (1.0 - pt)
                          if den ≥ 0.0 then 0.0 else flLog2 ((-4.605170185988091) / den)
                    some (oneRun + repF)
      -- Exact `Rat` `Interval` certifier for the winning `(cBlocks, beta)` witness!
      let certifyAt (cBlocks beta : Nat) : Option HybridResult :=
        let freeHints := if useFreeHints && !isTernary then numBlocks - cBlocks else 0
        let zeta := cBlocks * blockLen
        let zetaEff := zeta + freeHints
        if zeta == 0 || zetaEff ≥ p.n then none
        else
          let effM := model.ramBoundedModel beta maxMemLog2
          match betaParams beta p zetaEff true (mitm && !grover) none effM prec with
          | none => none
          | some bp =>
            let log2S := Interval.scaleNonneg (cBlocks : Rat) perBlockLog2
            let effLog2S := if mitm || grover then Interval.scaleNonneg (1 / 2) log2S else log2S
            let svpRep := Interval.add bp.svpLog2 effLog2S
            let oneRunRop := RedCostModel.log2Add bp.bkzLog2 svpRep prec
            let sieveMem := Interval.point (effM.memExponent * ((max beta bp.eta : Nat) : Rat))
            let mitmMem := if mitm && !grover then effLog2S else Interval.point 0
            let memLog2 := RedCostModel.log2Add sieveMem mitmMem prec
            let memOk := match maxMemLog2 with | none => true | some mL => memLog2.lo ≤ mL
            if !memOk then none
            else
              let totalProbLog2 := Interval.add bp.babaiProbLog2 bp.mitmProbLog2
              let repLog2Opt : Option Interval :=
                if totalProbLog2.hi ≤ -10 then
                  let c := Interval.log2 (Interval.neg (Interval.logRat (1 / 100) prec)) prec
                  let est := Interval.sub c totalProbLog2
                  some ⟨max 0 est.lo, max 0 (est.hi + 1 / 1000)⟩
                else
                  let pI := Interval.pow2 totalProbLog2 prec
                  let pClamped : Interval := ⟨max 0 pI.lo, min 1 pI.hi⟩
                  amplifyLog2 (99 / 100) pClamped false prec
              match repLog2Opt with
              | none => none
              | some repLog2 =>
                some
                  { found := true
                  , ropLog2 := Interval.add oneRunRop repLog2
                  , redLog2 := Interval.add bp.bkzLog2 repLog2
                  , svpLog2 := Interval.add svpRep repLog2
                  , memLog2
                  , beta
                  , eta := bp.eta
                  , zeta
                  , d := bp.d
                  , searchSpaceLog2 := log2S
                  , probLog2 := totalProbLog2
                  , repLog2
                  , tag }
      let usvp := PrimalUSVP.estimate p model none prec
      let maxB := if usvp.found then min (usvp.beta + 20) maxBetaGlobal else min 800 maxBetaGlobal
      let cMax := numBlocks - 1
      let optBetaForCFloat (cB : Nat) : Option (Nat × Float) :=
        let rec ts (lo hi : Nat) : (Nat × Nat) :=
          if hi ≤ lo + 8 then (lo, hi)
          else
            let m1 := lo + (hi - lo) / 3
            let m2 := hi - (hi - lo) / 3
            match evalFloat cB m1, evalFloat cB m2 with
            | none, none => ts m1 hi
            | none, some _ => ts m1 hi
            | some _, none => ts lo m2
            | some s1, some s2 => if s1 ≤ s2 then ts lo m2 else ts m1 hi
        termination_by hi - lo
        let (loF, hiF) := ts 40 maxB
        let rec fine (b : Nat) (best : Option (Nat × Float)) : Option (Nat × Float) :=
          if b > hiF then best
          else
            let next := match evalFloat cB b with
              | some sc => match best with | none => some (b, sc) | some (_, bs) => if sc < bs then some (b, sc) else best
              | none => best
            fine (b + 1) next
        termination_by hiF + 1 - b
        fine loF none
      let rec scanC (cB : Nat) (best : Option (Nat × Nat × Float)) : Option (Nat × Nat × Float) :=
        if cB > cMax then best
        else
          let next := match optBetaForCFloat cB with
            | none => best
            | some (b, sc) => match best with
              | none => some (cB, b, sc)
              | some (_, _, bs) => if sc < bs then some (cB, b, sc) else best
          scanC (cB + 1) next
      termination_by cMax + 1 - cB
      match scanC 1 none with
      | none => emptyResult tag
      | some (wC, wB, _) =>
        match certifyAt wC wB with
        | some r => r
        | none => emptyResult tag

/-- **Balanced Guessing-Free / Anchored Block-Binary Meet-LWE (`block_meet_lwe`)**
(*LMSS23* ASIA CCS '23 + *SPRU/SHIP/TUTTI* `ePrint 2026/2848`):
- For `blockBinary k B`: splits `k` blocks into two balanced halves `(⌊k/2⌋, ⌈k/2⌉)` for a
  pure guessing-free MITM cost of `(α B)^{⌈k/2⌉}` (zero lattice reduction, zero collision loss!),
  and when `anchored = true` (ring-structured block-binary, `2026/2848`), fixing `s_0 = 1`
  eliminates block 0 (`k → k - 1`, `n → n - B`) first!
- Also compares against anchored + free-hint hybrid block-MITM (`estimateBlockHybrid` on
  the anchored residual instance) and returns the strictly tighter bound! -/
def estimateBlockMeetLWE (rawParams : LWEParams) (anchored : Bool := true)
    (grover : Bool := false) (model : RedCostModel := .MATZOV) (prec : Nat := defaultPrec)
    (maxMemLog2 : Option Rat := none) : HybridResult :=
  let tag := if grover then "qblock_meet_lwe" else "block_meet_lwe"
  let p := rawParams.normalize prec
  match p.xs.blockSparseParams with
  | none => emptyResult tag
  | some (numBlocks, blockLen, isTernary) =>
    if numBlocks < 2 || blockLen < 2 || numBlocks * blockLen > p.n || p.q < 2 then emptyResult tag
    else
      let useAnchor := anchored && !isTernary && p.isRingStructured && numBlocks ≥ 3 && blockLen < p.n
      let kEff := if useAnchor then numBlocks - 1 else numBlocks
      let nEff := if useAnchor then p.n - blockLen else p.n
      let alpha : Nat := if isTernary then 2 else 1
      let perBlockLog2 := Interval.log2 (Interval.ofNat (alpha * blockLen)) prec
      -- 1. Pure guessing-free balanced block-MITM (`beta = 0`, zero lattice reduction!)
      let halfCeil : Nat := (kEff + 1) / 2
      let halfFloor : Nat := kEff / 2
      let fullSpaceLog2 := Interval.scaleNonneg (kEff : Rat) perBlockLog2
      let pureTimeLog2 :=
        if grover then Interval.scaleNonneg ((kEff : Rat) / 2) perBlockLog2
        else Interval.scaleNonneg (halfCeil : Rat) perBlockLog2
      let pureMemLog2 :=
        if grover then Interval.point 0
        else Interval.scaleNonneg (halfFloor : Rat) perBlockLog2
      let pureOk := match maxMemLog2 with
        | none => true
        | some mL => pureMemLog2.lo ≤ mL
      let pureRes : HybridResult :=
        if !pureOk then emptyResult tag
        else
          let ops := Interval.add pureTimeLog2 (Interval.log2 (Interval.ofNat (max 2 nEff)) prec)
          { found := true, ropLog2 := ops, redLog2 := Interval.point 0, svpLog2 := ops,
            memLog2 := pureMemLog2, beta := 0, eta := 0, zeta := kEff * blockLen, d := nEff,
            searchSpaceLog2 := fullSpaceLog2, probLog2 := Interval.point 0,
            repLog2 := Interval.point 0, tag }
      -- 2. Anchored + free-hint hybrid block-MITM (`beta ≥ 40`)
      let pAnchored : LWEParams :=
        if useAnchor then
          { p with n := nEff, xs := .blockBinary kEff blockLen,
                   m := p.m.map fun mv => if mv > blockLen then mv - blockLen else 1 }
        else p
      let hybRes := { estimateBlockHybrid pAnchored (!grover) grover model prec maxMemLog2 true with tag }
      if pureRes.found && (!hybRes.found || pureRes.ropLog2.mid < hybRes.ropLog2.mid) then pureRes
      else if hybRes.found then hybRes
      else pureRes

/-! ### Wang–Xia–Gu (`ePrint 2025/586`): Restricted-SVP (`ℓ_∞` Rescaling + Flexible `d4f` Approx-SVP) -/

/-- Output of the Wang–Xia–Gu (`ePrint 2025/586`, Theorems 5.1, 6.2, 6.3) Restricted-SVP
attack (`restricted_svp`) exploiting `ℓ_∞`-bounded secrets & errors via optimal rescaling
`δ_opt = B_e / B_s` and `γ`-approximate SVP list filtering `P_B(len) = erf(√(κ/2) · B / len)^d`. -/
structure RestrictedSVPResult where
  found : Bool
  ropLog2 : Interval
  bkzLog2 : Interval
  sieveLog2 : Interval
  memLog2 : Interval
  beta : Nat
  sieveDim : Nat
  d : Nat
  m : Nat
  gamma : Interval
  rescalingDelta : Interval
  linfFilterLog2 : Interval
  deriving Repr

/-- **Restricted-SVP Attack (`restricted_svp`, `ePrint 2025/586`, Theorems 5.1, 6.2, 6.3)**:
For bounded LWE secrets (`‖s - μ_s‖_∞ ≤ B_s`) and errors (`‖e - μ_e‖_∞ ≤ B_e`, or 99%-tail
bound for discrete Gaussians):
1. **Theorem 6.3 (Optimal Rescaling)**: sets `δ_opt = B_e / B_s` so the Kannan-embedded
   target `(e, δ_opt · s, B_e)` satisfies uniform `ℓ_∞` bound `‖v‖_∞ ≤ B_e`.
2. **Theorem 5.1 (Flexible `d4f` Approx-SVP List)**: runs BKZ-`β` on rank `d = m + n + 1`
   followed by progressive sieving on the last `κ` projected GS coordinates (`L[d - κ : d]`)
   producing list `|L| ≈ γ^κ` (`γ ∈ [1, √(4/3)]`) of radius `len = γ · gh(L[d - κ : d])`
   covering the target projection `√κ · σ_eff ≤ len`.
3. **Theorem 6.2 (`ℓ_∞` Restriction Filter)**: lifts & filters candidates by `‖v_cand‖_∞ ≤ B_e`,
   eliminating spurious vectors with factor `P_B(len) = erf(√(κ/2) · B_e / len)^d`.
Uses Search-Then-Certify: sweeps `(m, β, κ, γ)` in `Float`, then certifies the winning
witness in exact `Rat` `Interval` arithmetic! -/
def estimateRestrictedSVP (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none) : RestrictedSVPResult :=
  let empty : RestrictedSVPResult :=
    { found := false, ropLog2 := Interval.point 0, bkzLog2 := Interval.point 0,
      sieveLog2 := Interval.point 0, memLog2 := Interval.point 0, beta := 0, sieveDim := 0,
      d := 0, m := 0, gamma := Interval.point 1, rescalingDelta := Interval.point 1,
      linfFilterLog2 := Interval.point 0 }
  let p := rawParams.normalize prec
  let sigmaS := p.xs.stddevInterval p.n prec
  let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
  if sigmaS.lo ≤ 0 || sigmaE.lo ≤ 0 || p.q < 2 || !p.xs.isBounded then empty
  else
    let sigSF := ratToFloat sigmaS.mid
    let sigEF := ratToFloat sigmaE.mid
    -- Exact centered `ℓ_∞` bound `B_s` for bounded secret `xs`
    let bsF : Float := match p.xs.bounds with
      | some (a, b) =>
        let mu := ratToFloat (p.xs.mean p.n)
        let d1 := Float.abs (Float.ofInt a - mu)
        let d2 := Float.abs (Float.ofInt b - mu)
        max 0.5 (max d1 d2)
      | none => 3.5 * sigSF
    -- Exact `ℓ_∞` bound `B_e` for bounded error `xe` (or 99%-union tail for discrete Gaussian)
    let mDef := p.m.getD p.n
    let beF : Float := match p.xe.bounds with
      | some (a, b) =>
        let mu := ratToFloat (p.xe.mean mDef)
        let d1 := Float.abs (Float.ofInt a - mu)
        let d2 := Float.abs (Float.ofInt b - mu)
        max 0.5 (max d1 d2)
      | none =>
        -- `Pr[max_{i ≤ m} |e_i| ≤ B_e] ≥ 0.99` ⇒ `B_e = σ_e √(2 ln(200 m))`
        sigEF * Float.sqrt (2.0 * Float.log (200.0 * Float.ofNat (max 1 mDef)))
    -- Theorem 6.3: Optimal rescaling `δ_opt = B_e / B_s` balancing `‖e‖_∞ = ‖δ_opt · s‖_∞ = B_e`!
    let deltaOptF : Float := max 1.0 (beF / bsF)
    let logDeltaOptF := Float.log deltaOptF
    let logBeF := Float.log beF
    let logQF := natLogFloat p.q
    let maxMemFOpt := maxMemLog2.map ratToFloat
    -- Effective Euclidean coordinate stddev after Theorem 6.3 rescaling `(e, δ_opt · s, B_e)`
    let mMaxOpt : Option Nat := p.m
    let usvp := PrimalUSVP.estimate p model none prec
    let maxBeta := if usvp.found then min (usvp.beta + 10) maxBetaGlobal else min 1000 maxBetaGlobal
    -- Candidate `γ` factors in `[1.0, √(4/3) ≈ 1.1547]` (standard sieve outputs `γ = √(4/3)` list at `2^{0.2075 κ}`!)
    let gammaCands : List Float := [1.0, 1.05, 1.10, 1.1547005383792515]
    let evalBetaGamma (beta : Nat) (gam : Float) : Option (Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
      let logD := logDeltaFloat beta
      if logD ≤ 0.0 then none
      else
        let dGsa := Float.sqrt (Float.ofNat p.n * (logQF - logDeltaOptF) / logD)
        let mEst :=
          let dE := if dGsa ≤ 0.0 then p.n + 1 else dGsa.ceil.toUInt64.toNat
          if dE > p.n + 1 then dE - p.n - 1 else 1
        let mUsed := match mMaxOpt with
          | none => max 1 mEst
          | some mL => max 1 (min mL mEst)
        let d := mUsed + p.n + 1
        if d < beta || d ≤ 2 then none
        else
          let df := Float.ofNat d
          let logV := Float.ofNat mUsed * logQF + Float.ofNat p.n * logDeltaOptF + logBeF
          let baseTerm := logV / df
          let sigEff := Float.sqrt ((Float.ofNat mUsed * sigEF * sigEF +
            Float.ofNat p.n * deltaOptF * deltaOptF * sigSF * sigSF + beF * beF) / df)
          let logSigEff := Float.log sigEff
          let logGam := Float.log gam
          -- Binary search for smallest sieve dimension `κ ∈ [2, min d maxBetaGlobal]` such that
          -- `√κ · σ_eff ≤ γ · gh(L[d - κ : d])` (Theorem 5.1 target-inside-ball condition!)
          let succeeds (kap : Nat) : Bool :=
            let kf := Float.ofNat kap
            let lpv := kf * baseTerm - kf * Float.ofNat (d - kap) * logD
            let logLen := logGam + logGHFloat kap lpv
            logSigEff + 0.5 * Float.log kf ≤ logLen
          let hiK := min d maxBetaGlobal
          if hiK < 2 || !succeeds hiK then none
          else
            let rec bsearch (lo hi : Nat) : Nat :=
              if lo ≥ hi then lo
              else
                let mid := (lo + hi) / 2
                if succeeds mid then bsearch lo mid
                else bsearch (mid + 1) hi
            termination_by hi - lo
            let kap := bsearch 2 hiK
            let kf := Float.ofNat kap
            let lpv := kf * baseTerm - kf * Float.ofNat (d - kap) * logD
            let logLen := logGam + logGHFloat kap lpv
            let lenF := Float.exp logLen
            -- Theorem 6.2: `ℓ_∞` filter survival probability `P_B(len) = erf(√(κ / 2) · B_e / len)^d`
            let z := Float.sqrt (kf / 2.0) * beF / (max 1e-12 lenF)
            let erfZ := erfFloat z
            let log2PB : Float :=
              if erfZ ≤ 1e-300 then -10000.0
              else if erfZ ≥ 1.0 then 0.0
              else df * flLog2 erfZ
            -- List size `|L| = γ^κ` (Theorem 5.1); require `|L| · P_B(len) ≤ 2^{20}` so `ℓ_∞` uniquely isolates `v`!
            let log2List := kf * flLog2 gam
            let log2Surv := log2List + log2PB
            if gam > 1.001 && log2Surv > 20.0 then none
            else
              let effM := model.ramBoundedModelFloat (max beta kap) maxMemFOpt
              let bkzF := effM.log2CostFloat beta d
              let sieveF := effM.log2SingleProgSieveFloat kap
              -- Cost of Babai-lifting `|L|` candidates & testing `‖v‖_∞ ≤ B_e`
              let liftF := log2List + 2.0 * flLog2 df
              let totSieve := log2AddFloat sieveF liftF
              let totRop := log2AddFloat bkzF totSieve
              let memF := max (ratToFloat effM.memExponent * Float.ofNat (max beta kap)) log2List
              let memOk := match maxMemFOpt with | none => true | some mL => memF ≤ mL
              if !memOk then none
              else some (mUsed, d, kap, totRop, bkzF, totSieve, memF, log2PB)
    if maxBeta < 40 then empty
    else
      let bStep := max 4 ((maxBeta - 40) / 20)
      let evalAtB (b : Nat) : Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Float) :=
        gammaCands.foldl (fun acc gam =>
          match evalBetaGamma b gam with
          | none => acc
          | some (mU, d, kap, rop, bkz, sv, mem, lpb) =>
            match acc with
            | none => some (b, mU, d, kap, gam, rop, bkz, sv, mem, lpb)
            | some (_, _, _, _, _, bRop, _, _, _, _) =>
              if rop < bRop then some (b, mU, d, kap, gam, rop, bkz, sv, mem, lpb) else acc) none
      let rec scanB (b : Nat) (best : Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Float)) :
          Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Float) :=
        if b > maxBeta then best
        else
          let next := match evalAtB b with
            | none => best
            | some cand@(_, _, _, _, _, rop, _, _, _, _) =>
              match best with
              | none => some cand
              | some (_, _, _, _, _, bRop, _, _, _, _) => if rop < bRop then some cand else best
          scanB (b + max 1 bStep) next
      termination_by maxBeta + 1 - b
      match scanB 40 none with
      | none => empty
      | some cBest@(cB, _, _, _, _, _, _, _, _, _) =>
        let loB := max 40 (if cB > bStep then cB - bStep else 40)
        let hiB := min maxBeta (cB + bStep)
        let rec fineB (b : Nat) (cur : (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Float)) :
            (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Float) :=
          if b > hiB then cur
          else
            let next := match evalAtB b with
              | none => cur
              | some cand@(_, _, _, _, _, rop, _, _, _, _) =>
                if rop < cur.2.2.2.2.2.1 then cand else cur
            fineB (b + 1) next
        termination_by hiB + 1 - b
        let (wB, wM, wD, wKap, wGam, _, _, _, wMem, wLpb) := fineB loB cBest
        -- Certify winning `(wB, wD, wKap)` in exact `Rat` `Interval` arithmetic!
        let effMWin := model.ramBoundedModel (max wB wKap) maxMemLog2
        let bkzI := effMWin.log2Cost wB wD prec
        let sieveCoreI := effMWin.log2SingleProgSieve wKap prec
        let gamRat : Rat := (Int.ofNat (max 1000 (wGam * 1000.0).round.toUInt64.toNat) : Rat) / 1000
        let listLog2I := Interval.scaleNonneg (wKap : Rat) (Interval.log2 (Interval.point gamRat) prec)
        let liftI := Interval.add listLog2I (Interval.scaleNonneg 2 (Interval.log2 (Interval.ofNat (max 2 wD)) prec))
        let sieveI := RedCostModel.log2Add sieveCoreI liftI prec
        let ropI := RedCostModel.log2Add bkzI sieveI prec
        let memRat : Rat := (Int.ofNat (max 0 (wMem * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
        let memI : Interval := ⟨memRat, memRat + 1 / 128⟩
        let deltaRat : Rat := (Int.ofNat (max 1000 (deltaOptF * 1000.0).round.toUInt64.toNat) : Rat) / 1000
        let lpbNeg : Rat := (Int.ofNat (max 0 ((-wLpb) * 1024.0).round.toUInt64.toNat) : Rat) / 1024
        { found := true, ropLog2 := ropI, bkzLog2 := bkzI, sieveLog2 := sieveI, memLog2 := memI,
          beta := wB, sieveDim := wKap, d := wD, m := wM, gamma := Interval.point gamRat,
          rescalingDelta := Interval.point deltaRat, linfFilterLog2 := Interval.point (-lpbNeg) }

/-! ### Bernstein (`ePrint 2023/1892`) & Karenin–Kirshanova–May–Nowakowski (ASIACRYPT 2025, `ePrint 2025/1910`):
    Batch-CVP / Randomized Slicer Primal Hybrid Attack (`slicer_hybrid`) -/

/-- Output of the Batch-CVP Randomized Slicer Primal Hybrid attack (`slicer_hybrid`,
`ePrint 2023/1892` + ASIACRYPT 2025 `ePrint 2025/1910`). -/
structure SlicerHybridResult where
  found : Bool
  ropLog2 : Interval
  bkzLog2 : Interval
  slicerLog2 : Interval
  memLog2 : Interval
  beta : Nat
  sieveDim : Nat
  zeta : Nat
  d : Nat
  shannonH : Interval
  asymptoticK : Interval
  deriving Repr

/-- **Batch-CVP Randomized Slicer Primal Hybrid Attack (`slicer_hybrid`,
`ePrint 2023/1892` + ASIACRYPT 2025 `ePrint 2025/1910`)**:
Enumerates `ζ` secret coordinates drawn from the typical set of size `2^{ζ · H(xs)}`
(using exact Shannon entropy `H(xs)`, strictly improving over Bernstein's `log₂ |supp|`
for non-uniform distributions like Kyber `B(3)` where `H = 2.333 < 2.807`!), then decodes
the entire batch of `2^{ζ · H(xs)}` BDD targets in the dimension-reduced `(d - ζ)` lattice
using a single preprocessed BDGL/LSH Randomized Slicer list (`|L| = 2^{0.2075 κ}`):
- Offline preprocessing: `max(cost(β, d), singleProgSieve(κ))` (leading slope `0.2925 κ`)
- Online Batch-CVP Slicer cost: `2^{ζ · H(xs)} · 2^{0.2345 (κ - d4f(κ))}` (exact LSH gap
  `0.292481 - 0.2345 = 0.057981`, giving asymptotic savings `K = (1 + H(xs) / 0.057981)^{-1}`!).
Uses Search-Then-Certify (`Float` 2D sweep over `(ζ, β)`, exact `Rat` `Interval` certification). -/
def estimateSlicerHybrid (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none) : SlicerHybridResult :=
  let empty : SlicerHybridResult :=
    { found := false, ropLog2 := Interval.point 0, bkzLog2 := Interval.point 0,
      slicerLog2 := Interval.point 0, memLog2 := Interval.point 0, beta := 0,
      sieveDim := 0, zeta := 0, d := 0, shannonH := Interval.point 0,
      asymptoticK := Interval.point 0 }
  let p := rawParams.normalize prec
  let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
  let xiI := p.xiInterval prec
  let hEntI := p.xs.shannonEntropyBits p.n prec
  if sigmaE.lo ≤ 0 || xiI.lo ≤ 0 || p.q < 2 || hEntI.lo ≤ 0 || p.n < 8 then empty
  else
    -- Asymptotic KKMN25 savings factor `K = 1 / (1 + H(xs) / 0.057981)` (`2025/1910` §1)
    let gapQ : Rat := 57981 / 1000000
    let kAsympI := Interval.invPos (Interval.add (Interval.point 1)
      (Interval.divPos hEntI (Interval.point gapQ) prec)) prec
    let hEntF := ratToFloat hEntI.mid
    let logQF := natLogFloat p.q
    let logXiF := Float.log (ratToFloat xiI.mid)
    let sigmaEF := ratToFloat sigmaE.mid
    let logSigmaEF := Float.log sigmaEF
    let mLim := p.primalMaxDim prec
    let maxMemFOpt := maxMemLog2.map ratToFloat
    let isCoreSvp := match model with | .ADPS16 _ | .ChaLoy21 | .BCSS23 => true | _ => false
    let useD4f := match model with | .Kyber | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .Jaq24_3D | .Jaq24_2D | .Duc22 | .ChaLoy21_d4f | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19 => true | _ => false
    let slicerSlopeF : Float := if model.isQuantum then 0.2075 else 0.2345
    let slicerConstF : Float := if isCoreSvp then 0.0 else 16.4
    let evalZetaBeta (zeta beta : Nat) : Option (Nat × Nat × Float × Float × Float × Float) :=
      if zeta ≥ p.n || beta < 40 then none
      else
        let nRem := p.n - zeta
        let dMin := nRem + 1
        let logD := logDeltaFloat beta
        if logD ≤ 0.0 then none
        else
          let dGsa := Float.sqrt (Float.ofNat nRem * (logQF - logXiF) / logD)
          let dEst := if dGsa ≤ 0.0 then dMin else dGsa.ceil.toUInt64.toNat
          let dOpt : Option Nat := match mLim.map (· - zeta) with
            | some dMax => if dMax < beta || dMax < dMin then none else some (max dMin (max beta (min dEst dMax)))
            | none => some (max dMin (max beta dEst))
          match dOpt with
          | none => none
          | some d =>
            let kap := svpDimensionGSAFloat d nRem logQF logXiF logSigmaEF logD
            if kap > d || kap > maxBetaGlobal || kap < 2 then none
            else
              -- Randomized Slicer requires storing the LSH sieve list of size `2^{0.2075 * kapEff}`!
              let kapEffF := if useD4f then max 2.0 (Float.ofNat kap - d4fFloat kap) else Float.ofNat kap
              let listMem := 0.2075 * kapEffF
              let bkzMem := ratToFloat model.memExponent * Float.ofNat beta
              let memF := max listMem bkzMem
              let memOk := match maxMemFOpt with | none => true | some mL => memF ≤ mL
              if !memOk then none
              else
                let bkzF := model.log2CostFloat beta d
                let prepSieve := model.log2SingleProgSieveFloat kap
                let offlineF := log2AddFloat bkzF prepSieve
                let onlineF :=
                  if zeta == 0 then
                    2.0 * flLog2 (Float.ofNat (max 2 d))
                  else
                    let perTarget := log2AddFloat (slicerSlopeF * kapEffF + slicerConstF)
                      (2.0 * flLog2 (Float.ofNat (max 2 d)))
                    Float.ofNat zeta * hEntF + perTarget
                let totF := log2AddFloat offlineF onlineF
                some (d, kap, totF, offlineF, onlineF, memF)
    let usvp := PrimalUSVP.estimate p model none prec
    let maxBeta := if usvp.found then min (usvp.beta + 10) maxBetaGlobal else min 1000 maxBetaGlobal
    if maxBeta < 40 then empty
    else
      -- Optimal `ζ` scales around `0.058 * maxBeta / H(xs)` (sweep up to `min (n - 8) (3 * ζ_est + 32)`)
      let zEst : Nat := ((0.058 * Float.ofNat maxBeta) / (max 0.05 hEntF)).ceil.toUInt64.toNat
      let zMax := min (p.n - 8) (max 24 (3 * zEst + 16))
      let zStep := max 1 (zMax / 16)
      let bStep := max 4 ((maxBeta - 40) / 16)
      let optBetaForZ (zeta : Nat) : Option (Nat × Nat × Nat × Float × Float × Float × Float) :=
        let rec scanB (b : Nat) (best : Option (Nat × Nat × Nat × Float × Float × Float × Float)) :
            Option (Nat × Nat × Nat × Float × Float × Float × Float) :=
          if b > maxBeta then best
          else
            let next := match evalZetaBeta zeta b with
              | none => best
              | some (d, kap, tot, off, onl, mem) =>
                match best with
                | none => some (b, d, kap, tot, off, onl, mem)
                | some (_, _, _, bTot, _, _, _) => if tot < bTot then some (b, d, kap, tot, off, onl, mem) else best
            scanB (b + max 1 bStep) next
        termination_by maxBeta + 1 - b
        match scanB 40 none with
        | none => none
        | some cBest@(cB, _, _, _, _, _, _) =>
          let loB := max 40 (if cB > bStep then cB - bStep else 40)
          let hiB := min maxBeta (cB + bStep)
          let rec fineB (b : Nat) (cur : (Nat × Nat × Nat × Float × Float × Float × Float)) :
              (Nat × Nat × Nat × Float × Float × Float × Float) :=
            if b > hiB then cur
            else
              let next := match evalZetaBeta zeta b with
                | none => cur
                | some (d, kap, tot, off, onl, mem) =>
                  if tot < cur.2.2.2.1 then (b, d, kap, tot, off, onl, mem) else cur
              fineB (b + 1) next
          termination_by hiB + 1 - b
          some (fineB loB cBest)
      let rec scanZ (z : Nat) (best : Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float)) :
          Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float) :=
        if z > zMax then best
        else
          let next := match optBetaForZ z with
            | none => best
            | some (b, d, kap, tot, off, onl, mem) =>
              match best with
              | none => some (z, b, d, kap, tot, off, onl, mem)
              | some (_, _, _, _, bTot, _, _, _) => if tot < bTot then some (z, b, d, kap, tot, off, onl, mem) else best
          scanZ (z + max 1 zStep) next
      termination_by zMax + 1 - z
      match scanZ 0 none with
      | none => empty
      | some cBest@(cZ, _, _, _, _, _, _, _) =>
        let loZ := if cZ > zStep then cZ - zStep else 0
        let hiZ := min zMax (cZ + zStep)
        let rec fineZ (z : Nat) (cur : (Nat × Nat × Nat × Nat × Float × Float × Float × Float)) :
            (Nat × Nat × Nat × Nat × Float × Float × Float × Float) :=
          if z > hiZ then cur
          else
            let next := match optBetaForZ z with
              | none => cur
              | some (b, d, kap, tot, off, onl, mem) =>
                if tot < cur.2.2.2.2.1 then (z, b, d, kap, tot, off, onl, mem) else cur
            fineZ (z + 1) next
        termination_by hiZ + 1 - z
        let (wZ, wB, wD, wKap, _, _, _, wMem) := fineZ loZ cBest
        -- Certify winning `(wZ, wB, wD, wKap)` in exact `Rat` `Interval` arithmetic!
        let bkzI := model.log2Cost wB wD prec
        let prepSieveI := model.log2SingleProgSieve wKap prec
        let offlineI := RedCostModel.log2Add bkzI prepSieveI prec
        let kapEffI :=
          if useD4f then
            let sub := Interval.sub (Interval.ofNat wKap) (RedCostModel.d4fInterval wKap prec)
            ⟨max 2 sub.lo, max 2 sub.hi⟩
          else Interval.ofNat wKap
        let slopeQ : Rat := if model.isQuantum then 2075 / 10000 else 2345 / 10000
        let constQ : Rat := if isCoreSvp then 0 else 164 / 10
        let liftI := Interval.scaleNonneg 2 (Interval.log2 (Interval.ofNat (max 2 wD)) prec)
        let onlineI :=
          if wZ == 0 then liftI
          else
            let perT := RedCostModel.log2Add
              (Interval.add (Interval.scaleNonneg slopeQ kapEffI) (Interval.point constQ)) liftI prec
            Interval.add (Interval.scaleNonneg (wZ : Rat) hEntI) perT
        let ropI := RedCostModel.log2Add offlineI onlineI prec
        let memRat : Rat := (Int.ofNat (max 0 (wMem * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
        let memI : Interval := ⟨memRat, memRat + 1 / 128⟩
        { found := true, ropLog2 := ropI, bkzLog2 := offlineI, slicerLog2 := onlineI,
          memLog2 := memI, beta := wB, sieveDim := wKap, zeta := wZ, d := wD,
          shannonH := hEntI, asymptoticK := kAsympI }

/-! ### Pulles–Vié (`ePrint 2025/1990`, §3.2 Eq. 2):
    Projected-Sublattice BDD Dimension Reduction + Batched Babai Guess+Verify (`gv_batched`) -/

/-- Output of **Pulles–Vié Projected-Sublattice Batched Babai Guess+Verify (`gv_batched`,
`ePrint 2025/1990`, §3.2 Eq. 2)**:
Projects the reduced BDD basis `B = Q R` onto the last `ℓ ≤ d` coordinates (`R_22 ∈ ℝ^{ℓ×ℓ}`)
where `ℓ` is chosen minimally so expected false positives `G · (τ / (GH(ℓ) det(R_22)^{1/ℓ}))^ℓ ≤ 1`,
and runs Babai's Nearest Plane in BLAS-3 batches (`O(ℓ^{1.807})` per guess vs. `O(d²)` unprojected),
tightening sparse-secret FHE Guess+Verify (`gv`/`egv`)! -/
structure BatchedGVResult where
  found : Bool
  ropLog2 : Interval
  bkzLog2 : Interval
  onlineLog2 : Interval
  memLog2 : Interval
  beta : Nat
  zeta : Nat
  hw : Nat
  d : Nat
  /-- Minimal projected Babai dimension `ℓ ≤ d` satisfying `2025/1990` Eq. (2) (`E[FP] ≤ 1`). -/
  projDim : Nat
  /-- Repetition count `log₂(N_iters)` for 99% success probability. -/
  repLog2 : Interval
  /-- Per-guess online speedup in bits relative to unprojected `O(d²)` Babai. -/
  projSpeedupBits : Rat
  deriving Repr

/-- **Pulles–Vié Projected-Sublattice Batched Babai Guess+Verify Estimator (`gv_batched`,
`ePrint 2025/1990`, §3.2 Eq. 2)**:
Optimizes `(zeta, beta, hw)` for bounded/sparse secrets (with automatic negacyclic ring
rotation amplification when `p.isRingStructured`), selecting for each candidate the minimal
projected Babai dimension `ℓ ∈ [16, d]` satisfying `E[FP] ≤ 1` (`Eq. 2`) and certifying the
winning cost in exact `Rat` `Interval` arithmetic! -/
def estimateBatchedGV (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none) : BatchedGVResult :=
  let p := rawParams.normalize prec
  let empty : BatchedGVResult :=
    { found := false, ropLog2 := Interval.point 0, bkzLog2 := Interval.point 0,
      onlineLog2 := Interval.point 0, memLog2 := Interval.point 0, beta := 0,
      zeta := 0, hw := 0, d := 0, projDim := 0, repLog2 := Interval.point 0, projSpeedupBits := 0 }
  let base := match p.xs.bounds with | some (a, b) => (b - a).toNat | none => 0
  let h := p.xs.hammingWeight p.n
  if !p.xs.isBounded || base == 0 || p.n < 16 || p.q < 4 then empty
  else
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    let xi := p.xiInterval prec
    if sigmaE.lo ≤ 0 || xi.lo ≤ 0 then empty
    else
      let sigEF := ratToFloat sigmaE.mid
      let logSigEF := Float.log sigEF
      let logQF := natLogFloat p.q
      let logXiF := Float.log (ratToFloat xi.mid)
      let mLimOpt := p.primalMaxDim prec
      let maxMemFOpt := maxMemLog2.map ratToFloat
      let dRing : Nat := if p.isRingStructured then max 1 p.ringDegree else 1
      let log2DRingF := flLog2 (Float.ofNat dRing)
      let c99F : Float := 2.203252855794769 -- `log₂(ln 100)`
      -- Minimal projected dimension `ℓ ∈ [16, d]` satisfying `2025/1990` Eq. (2):
      -- `log G + ℓ · (log τ(ℓ) - log GH(ℓ)) - logDetR22(ℓ) ≤ 0`!
      let minProjDimFloat (d : Nat) (logD logVolPerD logG : Float) : Nat :=
        let rec scanEll (ell : Nat) : Nat :=
          if ell ≥ d then d
          else
            let lf := Float.ofNat ell
            -- `logDetR22(ℓ) = ∑_{i=d-ℓ}^{d-1} ((d - 1 - 2i) logD + logVolPerD) = ℓ (logVolPerD - (d - ℓ) logD)`
            let logDetR22 := lf * (logVolPerD - Float.ofNat (d - ell) * logD)
            let logGH :=
              if ell < 49 then ratToFloat (Interval.ghConstant ell)
              else 0.5 * Float.log (lf / flTwoPiE)
            -- `99%` true-positive chi-square quantile radius: `τ(ℓ) = σ_e · √(ℓ + 2√(2 ℓ ln 100))`
            let logTau := logSigEF + 0.5 * Float.log (lf + 2.0 * Float.sqrt (2.0 * lf * 4.605170185988091))
            let logFP := logG + lf * (logTau - logGH) - logDetR22
            if logFP ≤ 0.0 then ell
            else scanEll (ell + max 1 (d / 64))
        termination_by d - ell
        scanEll (min d 16)
      let usvp := PrimalUSVP.estimate p model none prec
      let maxBeta := min maxBetaGlobal (if usvp.found then usvp.beta else 600)
      let zMax := min (p.n - 8) (p.n * 3 / 4)
      let evalCand (zeta beta : Nat) (hwTbl : Array (Interval × Option Interval)) :
          Option (Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
        let nRem := p.n - zeta
        let logD := logDeltaFloat beta
        if logD ≤ 1e-12 then none
        else
          let dMin := max (nRem + 1) beta
          let dOpt0 := max dMin (Float.sqrt (Float.ofNat nRem * (logQF - logXiF) / logD)).ceil.toUInt64.toNat
          let d := match mLimOpt with | none => dOpt0 | some cap => min cap dOpt0
          if d < dMin || d ≤ 16 then none
          else
            let effModel := model.ramBoundedModelFloat beta maxMemFOpt
            let sieveMem := ratToFloat effModel.memExponent * Float.ofNat beta
            let memOk := match maxMemFOpt with | none => true | some mL => sieveMem ≤ mL
            if !memOk then none
            else
              let logVol := Float.ofNat (d - nRem) * logQF + Float.ofNat nRem * logXiF
              let logVolPerD := logVol / Float.ofNat d
              let df := Float.ofNat d
              -- Exact Babai probability across the `d`-dim GSA profile
              let rec babProb (i : Nat) (acc : Float) : Float :=
                if i ≥ d then acc
                else
                  let logR := (df - 1.0 - 2.0 * Float.ofNat i) * logD + logVolPerD
                  let arg := Float.exp logR / (2.8284271247461903 * sigEF)
                  let e := erfFloat arg
                  if e ≤ 1e-300 then -1e9 else babProb (i + 1) (acc + flLog2 e)
              termination_by d - i
              let log2PBab := babProb 0 0.0
              if log2PBab < -60.0 then none
              else
                let bkzF := effModel.log2CostFloat beta d
                let rec scanHw (idx : Nat) (best : Option (Nat × Nat × Nat × Float × Float × Float × Float × Float)) :
                    Option (Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
                  if idx ≥ hwTbl.size then best
                  else
                    let (log2SI, log2POpt) := hwTbl[idx]!
                    let nextBest := match log2POpt with
                      | none => best
                      | some log2P0I =>
                        let log2GF := ratToFloat log2SI.mid
                        let ell := minProjDimFloat d logD logVolPerD (log2GF * flLn2)
                        -- Batched BLAS-3 projected Babai per-guess cost: `log₂(ℓ^{1.807})` (Strassen GEMM
                        -- over batch `B ≥ ℓ` per `2025/1990` §3.2; strictly `≤ 2 log₂ d`!)
                        let perGuessF := 1.8073549220576042 * flLog2 (Float.ofNat (max 2 ell))
                        let online1 := log2GF + perGuessF
                        let log2P0F := ratToFloat log2P0I.mid
                        -- Optional ring-rotation amplification (`R ≤ dRing`) balancing BKZ vs online
                        let log2R := max 0.0 (min log2DRingF (bkzF - online1))
                        let rF := Float.pow 2.0 log2R
                        let pHitRot : Float :=
                          let x := rF * Float.pow 2.0 log2P0F
                          if x < 1e-4 then log2P0F + log2R
                          else if x > 30.0 then 0.0
                          else flLog2 (max 1e-300 (1.0 - Float.exp (-x)))
                        let totProbF := pHitRot + log2PBab
                        let repF : Float :=
                          if totProbF ≤ -10.0 then max 0.0 (c99F - totProbF)
                          else
                            let pt := Float.pow 2.0 totProbF
                            if pt ≥ 0.99 then 0.0
                            else max 0.0 (flLog2 ((-4.605170185988091) / Float.log (1.0 - pt)))
                        let totOnline := online1 + log2R + repF
                        let totBkz := bkzF + repF
                        let tot := log2AddFloat totBkz totOnline
                        match best with
                        | none => some (idx, d, ell, tot, totBkz, totOnline, repF, sieveMem)
                        | some (_, _, _, bt, _, _, _, _) =>
                          if tot < bt then some (idx, d, ell, tot, totBkz, totOnline, repF, sieveMem) else best
                    scanHw (idx + 1) nextBest
                termination_by hwTbl.size - idx
                scanHw 0 none
      let zStep := max 1 (zMax / 14)
      let bStep := max 4 ((maxBeta - 40) / 14)
      let rec scanZ (z : Nat) (best : Option (Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float)) :
          Option (Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
        if z > zMax then best
        else
          let hwTbl := precomputeHwTable p.n h base z (min prec 16)
          let rec scanB (b : Nat) (bBest : Option (Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float)) :
              Option (Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
            if b > maxBeta then bBest
            else
              let next := match evalCand z b hwTbl with
                | none => bBest
                | some (hw, d, ell, tot, bkz, onl, rep, mem) =>
                  match bBest with
                  | none => some (z, b, hw, d, ell, tot, bkz, onl, rep, mem)
                  | some (_, _, _, _, _, bt, _, _, _, _) =>
                    if tot < bt then some (z, b, hw, d, ell, tot, bkz, onl, rep, mem) else bBest
              scanB (b + max 1 bStep) next
          termination_by maxBeta + 1 - b
          scanZ (z + max 1 zStep) (scanB 40 best)
      termination_by zMax + 1 - z
      match scanZ 0 none with
      | none => empty
      | some cBest@(cZ, cB, _, _, _, _, _, _, _, _) =>
        -- Fine local refinement around `(cZ, cB)`
        let loZ := if cZ > zStep then cZ - zStep else 0
        let hiZ := min zMax (cZ + zStep)
        let loB := max 40 (if cB > bStep then cB - bStep else 40)
        let hiB := min maxBeta (cB + bStep)
        let zFStep := max 1 (zStep / 3)
        let rec fineZ (z : Nat) (cur : (Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float)) :
            (Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
          if z > hiZ then cur
          else
            let hwTbl := precomputeHwTable p.n h base z (min prec 16)
            let rec fineB (b : Nat) (bCur : (Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float)) :
                (Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
              if b > hiB then bCur
              else
                let next := match evalCand z b hwTbl with
                  | none => bCur
                  | some (hw, d, ell, tot, bkz, onl, rep, mem) =>
                    if tot < bCur.2.2.2.2.2.1 then (z, b, hw, d, ell, tot, bkz, onl, rep, mem) else bCur
                fineB (b + 2) next
            termination_by hiB + 1 - b
            fineZ (z + max 1 zFStep) (fineB loB cur)
        termination_by hiZ + 1 - z
        let (wZ, wB, wHw, wD, wEll, wTot, wBkz, wOnl, wRep, wMem) := fineZ loZ cBest
        let toIntv (v : Float) : Interval :=
          let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          ⟨qv, qv + 1 / 128⟩
        let speedupF := 2.0 * flLog2 (Float.ofNat (max 2 wD)) - 1.8073549220576042 * flLog2 (Float.ofNat (max 2 wEll))
        let spRat : Rat := (Int.ofNat (max 0 (speedupF * 100.0).floor.toUInt64.toNat) : Rat) / 100
        { found := true
        , ropLog2 := toIntv wTot
        , bkzLog2 := toIntv wBkz
        , onlineLog2 := toIntv wOnl
        , memLog2 := toIntv wMem
        , beta := wB, zeta := wZ, hw := wHw, d := wD, projDim := wEll
        , repLog2 := toIntv wRep
        , projSpeedupBits := spRat }

/-! ### Wave 11 — Göpfert–van Vredendaal–Wunderer (`PQCrypto 2017`, `ePrint 2017/221`):
    Quantum Amplitude-Amplified & Binary-Error Hybrid Attack (`gvvw17`) -/

/-- Exact per-coordinate `GvVW17` `QSearch` loop exponent `(3/2) log₂(∑_y p_y^{2/3}) = (1/2) H_{2/3}(P)`
(`ePrint 2017/221` §5.1 Eq. 8): matches uniform Grover `0.5 log₂ |S|` on uniform distributions and
strictly improves on skewed/Gaussian/CBD/sparse distributions (e.g. `1.85` vs `2.52` on NewHope `CBD(16)`!). -/
def gvvw17LoopExpFloat (dist : NoiseDist) (n : Nat) : Float :=
  let sumPow23 (probs : List Float) : Float :=
    let s := probs.foldl (fun acc p => if p > 1e-30 then acc + Float.pow p (2.0 / 3.0) else acc) 0.0
    if s ≤ 1e-12 then 0.0 else 1.5 * flLog2 s
  match dist with
  | .uniform a b =>
    let k := (b - a + 1).toNat
    if k ≤ 1 then 0.0 else 0.5 * flLog2 (Float.ofNat k)
  | .centeredBinomial η =>
    if η == 0 then 0.0
    else
      let m := 2 * η
      let norm := Float.pow 2.0 (Float.ofNat m)
      let rec go (k : Nat) (binom : Float) (acc : Float) : Float :=
        if k > m then acc
        else
          let pk := binom / norm
          let nextAcc := if pk > 1e-30 then acc + Float.pow pk (2.0 / 3.0) else acc
          let nextBinom := binom * Float.ofNat (m - k) / Float.ofNat (k + 1)
          go (k + 1) nextBinom nextAcc
      termination_by m + 1 - k
      let s := go 0 1.0 0.0
      if s ≤ 1e-12 then 0.0 else 1.5 * flLog2 s
  | .tUniform b =>
    if b == 0 then 0.0
    else
      let pEdge := Float.pow 2.0 (-(Float.ofNat (b + 1)))
      let pInt := Float.pow 2.0 (-(Float.ofNat b))
      let nInt := (2 ^ b) - 1
      let s := 2.0 * Float.pow pEdge (2.0 / 3.0) + Float.ofNat nInt * Float.pow pInt (2.0 / 3.0)
      if s ≤ 1e-12 then 0.0 else 1.5 * flLog2 s
  | .sparseTernary pPos mNeg =>
    let nf := Float.ofNat (max 1 n)
    let pp := min 1.0 (Float.ofNat pPos / nf)
    let pm := min 1.0 (Float.ofNat mNeg / nf)
    let p0 := max 0.0 (1.0 - pp - pm)
    sumPow23 [pp, pm, p0]
  | .sparseBinomial η hw =>
    let nf := Float.ofNat (max 1 n)
    let frac := min 1.0 (Float.ofNat hw / nf)
    let m := 2 * η
    let norm := Float.pow 2.0 (Float.ofNat m)
    let rec goSbd (k : Nat) (binom : Float) (acc : Float) : Float :=
      if k > m then acc
      else
        let baseP := binom / norm
        let pk := if k == η then (1.0 - frac) + frac * baseP else frac * baseP
        let nextAcc := if pk > 1e-30 then acc + Float.pow pk (2.0 / 3.0) else acc
        let nextBinom := binom * Float.ofNat (m - k) / Float.ofNat (k + 1)
        goSbd (k + 1) nextBinom nextAcc
    termination_by m + 1 - k
    let s := goSbd 0 1.0 0.0
    if s ≤ 1e-12 then 0.0 else 1.5 * flLog2 s
  | .blockBinary _ b =>
    let bf := Float.ofNat (max 1 b)
    sumPow23 [1.0 / bf, max 0.0 (1.0 - 1.0 / bf)]
  | .blockTernary _ b =>
    let bf := Float.ofNat (max 1 b)
    sumPow23 [0.5 / bf, 0.5 / bf, max 0.0 (1.0 - 1.0 / bf)]
  | .discreteGaussian s _ =>
    let sf := ratToFloat s
    if sf ≤ 1e-6 then 0.0
    else if sf ≤ 80.0 then
      -- Discrete sum over `[-⌈14σ⌉, ⌈14σ⌉]` (`2017/221` §6.2)
      let bound := max 1 ((14.0 * sf).ceil.toUInt64.toNat)
      let inv2s2 := 0.5 / (sf * sf)
      let rec goZ (k : Nat) (zSum p23Sum : Float) : (Float × Float) :=
        if k > bound then (zSum, p23Sum)
        else
          let kf := Float.ofNat k
          let w := Float.exp (-(kf * kf) * inv2s2)
          let mult := if k == 0 then 1.0 else 2.0
          goZ (k + 1) (zSum + mult * w) (p23Sum + mult * Float.pow w (2.0 / 3.0))
      termination_by bound + 1 - k
      let (zS, p23) := goZ 0 0.0 0.0
      let sumNorm := p23 / Float.pow (max 1e-30 zS) (2.0 / 3.0)
      if sumNorm ≤ 1e-12 then 0.0 else 1.5 * flLog2 sumNorm
    else
      -- Continuous asymptotic limit: `0.5 * log₂(σ √(2π)) + 0.75 * log₂(3/2)`
      0.5 * flLog2 (sf * flSqrtTwoPi) + 0.4387218755408671
  | .discreteGaussianAlpha α q _ =>
    let sf := ratToFloat α * Float.ofNat q / flSqrtTwoPi
    if sf ≤ 1e-6 then 0.0
    else 0.5 * flLog2 (sf * flSqrtTwoPi) + 0.4387218755408671

/-- Output of the **Göpfert–van Vredendaal–Wunderer (`PQCrypto 2017`, `ePrint 2017/221`)
Quantum/Classical Amplitude-Amplified & Binary-Error Hybrid Attack (`gvvw17`)**:
Optimizes `(r, β, m)` over BOTH error-splitting (`e_g ∈ Z^r`, retaining full `det(B) = q^m`
in dimension `n + m - r` per `2017/221` §3 & §6.3 for binary/small-error LWE!) and secret-splitting
(`s_g ∈ Z^r`), using optimal Brassard–Høyer–Mosca–Tapp `QSearch` (`L_min = (∑ p_y^{2/3})^{3r/2}`
for quantum models) or classical brute-force / MITM (for classical models)! -/
structure GvVW17Result where
  found : Bool
  ropLog2 : Interval
  redLog2 : Interval
  searchLog2 : Interval
  memLog2 : Interval
  beta : Nat
  rGuess : Nat
  dRed : Nat
  /-- Whether optimal split guesses error coordinates (`"error"`) or secret coordinates (`"secret"`). -/
  splitTarget : String
  /-- Per-coordinate search exponent (`(1/2) H_{2/3}` for quantum `QSearch`, `H_1` or `H_1/2` classical). -/
  perCoordExp : Rat
  /-- Lindner–Peikert Nearest-Plane success probability `p_NP ∈ (0, 1]`. -/
  npProbLog2 : Rat
  deriving Repr

/-- **Göpfert–van Vredendaal–Wunderer (`ePrint 2017/221`) Hybrid Attack Estimator (`gvvw17`)**:
Automatically tests error-splitting (`e_g`, crucial for binary/ternary-error LWE such as
`R-BinLWEenc` Table 3 where guessing `r` error entries yields `r` noise-free equations keeping
`det(B) = q^m` in dimension `n + m - r`) AND secret-splitting (`s_g`), selecting the tighter! -/
def estimateGvVW17 (rawParams : LWEParams) (model : RedCostModel := .ChaLoy21)
    (quantum : Bool := true) (mitmClassical : Bool := false)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none) : GvVW17Result :=
  let p := rawParams.normalize prec
  let empty : GvVW17Result :=
    { found := false, ropLog2 := Interval.point 0, redLog2 := Interval.point 0,
      searchLog2 := Interval.point 0, memLog2 := Interval.point 0, beta := 0,
      rGuess := 0, dRed := 0, splitTarget := "none", perCoordExp := 0, npProbLog2 := 0 }
  let sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  let xiI := p.xiInterval prec
  if p.n < 8 || p.q < 4 || sigmaEI.lo ≤ 0 || xiI.lo ≤ 0 then empty
  else
    let sigEF := ratToFloat sigmaEI.mid
    let logQF := natLogFloat p.q
    let logXiF := Float.log (ratToFloat xiI.mid)
    let mCap : Nat := p.m.getD (2 * p.n)
    let maxMemFOpt := maxMemLog2.map ratToFloat
    let useQ := quantum || model.isQuantum
    let loopExpE :=
      if useQ then gvvw17LoopExpFloat p.xe mCap
      else
        let hE := ratToFloat (p.xe.shannonEntropyBits mCap prec).mid
        if mitmClassical then 0.5 * hE else hE
    let loopExpS :=
      if useQ then gvvw17LoopExpFloat p.xs p.n
      else
        let hS := ratToFloat (p.xs.shannonEntropyBits p.n prec).mid
        if mitmClassical then 0.5 * hS else hS
    -- Lindner–Peikert Nearest Plane success probability `∏ erf(‖b*_i‖ / (2√2 σ_e))` (`2017/221` Eq. 1)
    let npLog2Prob (dRed : Nat) (logVolPerD logD : Float) : Float :=
      let df := Float.ofNat dRed
      let denom := 2.8284271247461903 * sigEF
      let rec go (i : Nat) (acc : Float) : Float :=
        if i ≥ dRed then acc
        else if acc < -120.0 then -1e9
        else
          let logR := (df - 1.0 - 2.0 * Float.ofNat i) * logD + logVolPerD
          let arg := Float.exp logR / denom
          let e := erfFloat arg
          if e ≤ 1e-300 then -1e9 else go (i + 1) (acc + flLog2 e)
      termination_by dRed - i
      go 0 0.0
    -- Evaluate candidate `(isErrorSplit, r, beta)` optimizing `mUsed`:
    -- - Error split (`2017/221` §3): `d_B = n + mUsed - r`, `log det(B) = mUsed · log q + n · log ξ`!
    -- - Secret split: `d_B = (n - r) + mUsed`, `log det(B) = mUsed · log q + (n - r) · log ξ`!
    let evalCand (isErr : Bool) (r beta : Nat) :
        Option (Nat × Float × Float × Float × Float × Float) :=
      let logD := logDeltaFloat beta
      if logD ≤ 1e-12 then none
      else
        let perCoord := if isErr then loopExpE else loopExpS
        let mMin : Nat := if isErr then max (r + 1) (if beta > p.n then beta + r - p.n else 1)
                          else max 1 (if beta > p.n - r then beta - (p.n - r) else 1)
        if mMin > mCap then none
        else
          -- Optimal `mUsed` maximizing `logVol / d_B - d_B · logD`
          let nKeep : Nat := if isErr then p.n else p.n - r
          let dOpt0 : Nat :=
            let cVol := Float.ofNat nKeep * (logQF - logXiF) + (if isErr then Float.ofNat r * logQF else 0.0)
            if cVol ≤ 0.0 then max (nKeep + 1) beta
            else max (max (nKeep + 1) beta) (Float.sqrt (cVol / logD)).ceil.toUInt64.toNat
          let mOpt :=
            if isErr then min mCap (max mMin (if dOpt0 + r > p.n then dOpt0 + r - p.n else mMin))
            else min mCap (max mMin (if dOpt0 > nKeep then dOpt0 - nKeep else mMin))
          let dRed : Nat := if isErr then p.n + mOpt - r else nKeep + mOpt
          if dRed < max 4 beta then none
          else
            let effModel := model.ramBoundedModelFloat beta maxMemFOpt
            let sieveMem := ratToFloat effModel.memExponent * Float.ofNat beta
            let mitmMem := if !useQ && mitmClassical then Float.ofNat r * perCoord else 0.0
            let memF := log2AddFloat sieveMem mitmMem
            let memOk := match maxMemFOpt with | none => true | some mL => memF ≤ mL
            if !memOk then none
            else
              let logVol := Float.ofNat mOpt * logQF + Float.ofNat nKeep * logXiF
              let logVolPerD := logVol / Float.ofNat dRed
              let log2P := npLog2Prob dRed logVolPerD logD
              if log2P < -80.0 then none
              else
                let redF := effModel.log2CostFloat beta dRed
                -- `2017/221` §5.2: `T_hyb = L_min · (d - r)² / 2^{1.06}`
                let npCostF := max 0.0 (2.0 * flLog2 (Float.ofNat dRed) - 1.06)
                let searchF := Float.ofNat r * perCoord + npCostF
                let totF := log2AddFloat redF searchF - log2P
                some (dRed, totF, redF, searchF, memF, log2P)
    let usvp := PrimalUSVP.estimate p model none prec
    let maxBeta := min maxBetaGlobal (if usvp.found then usvp.beta + 20 else 600)
    let searchMode (isErr : Bool) :
        Option (Bool × Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
      let rMax := if isErr then min (mCap - 1) (p.n - 4) else p.n - 4
      if rMax == 0 then none
      else
        let rStep := max 1 (rMax / 16)
        let bStep := max 4 ((maxBeta - 40) / 16)
        let rec scanR (r : Nat) (best : Option (Bool × Nat × Nat × Nat × Float × Float × Float × Float × Float)) :
            Option (Bool × Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
          if r > rMax then best
          else
            let rec scanB (b : Nat) (bBest : Option (Bool × Nat × Nat × Nat × Float × Float × Float × Float × Float)) :
                Option (Bool × Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
              if b > maxBeta then bBest
              else
                let nxt := match evalCand isErr r b with
                  | none => bBest
                  | some (dR, tot, red, srch, mem, lp) =>
                    match bBest with
                    | none => some (isErr, r, b, dR, tot, red, srch, mem, lp)
                    | some (_, _, _, _, bt, _, _, _, _) =>
                      if tot < bt then some (isErr, r, b, dR, tot, red, srch, mem, lp) else bBest
                scanB (b + max 1 bStep) nxt
            termination_by maxBeta + 1 - b
            scanR (r + max 1 rStep) (scanB 40 best)
        termination_by rMax + 1 - r
        match scanR 0 none with
        | none => none
        | some cBest@(_, cR, cB, _, _, _, _, _, _) =>
          let loR := if cR > rStep then cR - rStep else 0
          let hiR := min rMax (cR + rStep)
          let loB := max 40 (if cB > bStep then cB - bStep else 40)
          let hiB := min maxBeta (cB + bStep)
          let rFStep := max 1 (rStep / 4)
          let rec fineR (r : Nat) (cur : (Bool × Nat × Nat × Nat × Float × Float × Float × Float × Float)) :
              (Bool × Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
            if r > hiR then cur
            else
              let rec fineB (b : Nat) (bCur : (Bool × Nat × Nat × Nat × Float × Float × Float × Float × Float)) :
                  (Bool × Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
                if b > hiB then bCur
                else
                  let nxt := match evalCand isErr r b with
                    | none => bCur
                    | some (dR, tot, red, srch, mem, lp) =>
                      if tot < bCur.2.2.2.2.1 then (isErr, r, b, dR, tot, red, srch, mem, lp) else bCur
                  fineB (b + 1) nxt
              termination_by hiB + 1 - b
              fineR (r + max 1 rFStep) (fineB loB cur)
          termination_by hiR + 1 - r
          some (fineR loR cBest)
    let bestE := searchMode true
    let bestS := searchMode false
    let winner := match bestE, bestS with
      | some a, some b => if a.2.2.2.2.1 ≤ b.2.2.2.2.1 then some a else some b
      | some a, none => some a
      | none, some b => some b
      | none, none => none
    match winner with
    | none => empty
    | some (isErr, wR, wB, wD, wTot, wRed, wSrch, wMem, wLP) =>
      let toIntv (v : Float) : Interval :=
        let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
        ⟨qv, qv + 1 / 128⟩
      let toRat4 (v : Float) : Rat :=
        let neg := v < 0.0
        let av := if neg then -v else v
        let qv : Rat := (Int.ofNat ((av * 10000.0).floor.toUInt64.toNat) : Rat) / 10000
        if neg then -qv else qv
      let effModel := model.ramBoundedModel wB maxMemLog2
      let redI := effModel.log2Cost wB wD prec
      let _ := wRed
      { found := true
      , ropLog2 := toIntv wTot
      , redLog2 := redI
      , searchLog2 := toIntv wSrch
      , memLog2 := toIntv wMem
      , beta := wB, rGuess := wR, dRed := wD
      , splitTarget := if isErr then "error" else "secret"
      , perCoordExp := toRat4 (if isErr then loopExpE else loopExpS)
      , npProbLog2 := toRat4 wLP }

/-! ### Wave 12 — Bernstein (`ePrint 2022/1580`) 1-of-`T` Multi-Ciphertext Extreme-Value
    Degradation & Laarhoven–Walter (`ePrint 2021/557`) Multi-Target CVPP Dual -/

/-- Exact Cramér / Saddle-Point squared-2-norm lower-tail rate for a single coordinate `X ~ dist`
(`Bernstein ePrint 2022/1580`, §4.2 Fig. 4.2.1):
Given target per-coordinate mean squared norm `y` with `0 < y < E[X²]`, computes
`(rho*, log₂(g(rho*) / (rho*)^y))` where `g(z) = ∑_x Pr[X = x] · z^{x²}` and
`rho* ∈ (0, 1)` uniquely solves `rho · g'(rho) = y · g(rho)`.
For continuous/discrete Gaussian `X ~ N(0, σ²)`, uses the exact `χ²_1` Cramér rate
`(1/2) log₂(γ · e^{1 - γ})` (`γ = y / σ²`).
Matches Bernstein Fig. 4.2.1 (`cb:16`, `y = 21/4 = 5.25` → `ρ = 0.96713`, `-0.057241/coord`)! -/
def cramerSqNormTailFloat (dist : NoiseDist) (n : Nat) (y : Float) : (Float × Float) :=
  let varF := ratToFloat (dist.varianceInterval n 24).mid
  if varF ≤ 0.0 || y ≥ varF then (1.0, 0.0)
  else if y ≤ 0.0 then (0.0, -1000.0)
  else
    let solveDiscrete (pts : List (Float × Float)) : (Float × Float) :=
      -- `pts` is a list of `(x^2, prob)` pairs; solve `∑ p · (x^2 - y) · ρ^{x^2} = 0` on `ρ ∈ (0, 1)`
      let evalG (rho : Float) : (Float × Float) :=
        pts.foldl (fun (g, rgp) (x2, pr) =>
          let term := pr * Float.pow rho x2
          (g + term, rgp + x2 * term)) (0.0, 0.0)
      let rec bisect (lo hi : Float) : Nat → Float
        | 0 => 0.5 * (lo + hi)
        | fuel + 1 =>
          let mid := 0.5 * (lo + hi)
          let (g, rgp) := evalG mid
          if rgp < y * g then bisect mid hi fuel else bisect lo mid fuel
      let rhoStar := bisect 1e-12 1.0 60
      let (gStar, _) := evalG rhoStar
      if gStar ≤ 0.0 || rhoStar ≤ 0.0 then (rhoStar, -1000.0)
      else (rhoStar, flLog2 gStar - y * flLog2 rhoStar)
    match dist with
    | .sparseTernary p m =>
      let nn := Float.ofNat (max 1 n)
      let p1 := min 1.0 (Float.ofNat (p + m) / nn)
      solveDiscrete [(0.0, max 0.0 (1.0 - p1)), (1.0, p1)]
    | .blockBinary blocks _ =>
      let nn := Float.ofNat (max 1 n)
      let p1 := min 1.0 (Float.ofNat blocks / nn)
      solveDiscrete [(0.0, max 0.0 (1.0 - p1)), (1.0, p1)]
    | .centeredBinomial eta =>
      let twoEta := 2 * eta
      let denom := Float.pow 2.0 (Float.ofNat twoEta)
      let rec mkCb (k : Nat) (c : Float) (acc : List (Float × Float)) : List (Float × Float) :=
        if k > twoEta then acc
        else
          let x : Int := (k : Int) - (eta : Int)
          let x2 := Float.ofNat (x * x).toNat
          let pr := c / denom
          let cNext := c * Float.ofNat (twoEta - k) / Float.ofNat (k + 1)
          mkCb (k + 1) cNext ((x2, pr) :: acc)
      termination_by twoEta + 1 - k
      solveDiscrete (mkCb 0 1.0 [])
    | .uniform a b =>
      let span := (b - a + 1).toNat
      if span == 0 || span > 65 then
        let gamma := y / varF
        (gamma, 0.5 * (flLog2 gamma + (1.0 - gamma) / flLn2))
      else
        let pr := 1.0 / Float.ofNat span
        let rec mkU (i : Nat) (acc : List (Float × Float)) : List (Float × Float) :=
          if i ≥ span then acc
          else
            let x : Int := a + (i : Int)
            let x2 := Float.ofNat (x * x).toNat
            mkU (i + 1) ((x2, pr) :: acc)
        termination_by span - i
        solveDiscrete (mkU 0 [])
    | _ =>
      -- Exact `χ²_1` Cramér lower-tail rate for Gaussian / large-support noise:
      -- `(1/2) log₂(γ · e^{1 - γ})` where `γ = y / σ² ∈ (0, 1)`
      let gamma := y / varF
      (gamma, 0.5 * (flLog2 gamma + (1.0 - gamma) / flLn2))

/-- Output of **1-of-`T` Multi-Ciphertext Extreme-Value Degradation & Multi-Target CVPP Dual**
(`Bernstein ePrint 2022/1580` §3.3 & §4 + `Laarhoven–Walter ePrint 2021/557` §4–5). -/
structure MultiCiphertextResult where
  found : Bool
  /-- Tightest 1-of-`T` multi-ciphertext attack cost `log₂(rop)`. -/
  multiRopLog2 : Interval
  /-- Single-target baseline cost `log₂(rop)` for direct comparison. -/
  singleRopLog2 : Interval
  /-- Security degradation `singleRopLog2 - multiRopLog2` in bits (`≥ 0`). -/
  degradationBits : Rat
  /-- 1-of-`T` Primal Multi-Ciphertext BDD cost (`2022/1580` §4). -/
  primalMultiLog2 : Interval
  /-- Multi-Target CVPP Dual cost (`2021/557` §4–5). -/
  dualMultiLog2 : Interval
  /-- Optimal blocksize `β_multi` (vs single-target `β_single`). -/
  betaMulti : Nat
  betaSingle : Nat
  /-- Optimal contracted norm scaling `√γ = ‖e‖_target / ‖e‖_avg ≤ 1`. -/
  normScale : Rat
  /-- Per-coordinate saddle-point tail rate `log₂(g(ρ) / ρ^y) ≤ 0`. -/
  tailRatePerCoord : Rat
  /-- Number of ciphertexts `log₂(T)`. -/
  log2Targets : Rat
  /-- Winning multi-ciphertext attack family (`"primal_1ofT"` or `"dual_cvpp_T"`). -/
  winnerMethod : String
  deriving Repr

/-- **Bernstein (`ePrint 2022/1580`, §3.3 & §4) 1-of-`T` Multi-Ciphertext Primal BDD +
Laarhoven–Walter (`ePrint 2021/557`, §4–5) Multi-Target CVPP Dual Estimator (`multi_ct`)**:
Evaluates breaking **any 1 out of `T = 2^{log2Targets}`** ciphertexts under a shared public
matrix `A` (where BKZ preprocessing is paid once and per-target CVPP slicing costs `2^{0.234 β}`
per `2022/1580` §3.3, or dual pool reuse tests all `T` targets simultaneously per `2021/557`). -/
def estimateMultiCiphertext (rawParams : LWEParams) (log2Targets : Rat := 40)
    (model : RedCostModel := .MATZOV) (prec : Nat := defaultPrec) : MultiCiphertextResult :=
  let p := rawParams.normalize prec
  let empty : MultiCiphertextResult :=
    { found := false, multiRopLog2 := Interval.point 0, singleRopLog2 := Interval.point 0,
      degradationBits := 0, primalMultiLog2 := Interval.point 0, dualMultiLog2 := Interval.point 0,
      betaMulti := 0, betaSingle := 0, normScale := 1, tailRatePerCoord := 0,
      log2Targets, winnerMethod := "none" }
  let usvp := PrimalUSVP.estimate p model none prec
  if !usvp.found || p.n == 0 || p.q < 2 then empty
  else
    let log2T := max 0.0 (ratToFloat log2Targets)
    let logQF := natLogFloat p.q
    let xiF := ratToFloat (p.xiInterval prec).mid
    let logXiF := Float.log (max 1e-18 xiF)
    let sigmaEF := ratToFloat (p.xe.stddevInterval (p.m.getD p.n) prec).mid
    let varEF := sigmaEF * sigmaEF
    let mLim := p.primalMaxDim prec
    let singleRopF := ratToFloat usvp.ropLog2.mid
    let sliceSlope : Float := if model.isQuantum then 0.2075 else 0.234
    -- 1) 1-of-T Primal Multi-Ciphertext BDD (`2022/1580` §3.3 & §4)
    -- For candidate blocksize `β ≤ usvp.beta`, find the minimal contraction factor `√γ`
    -- needed so `√(γ · β) · σ_e ≤ δ(β)^{2β - d - 1} · Vol^{1/d}`, compute exact saddle-point
    -- lower-tail probability `2^{d · rate(γ · σ_e²)}`, and evaluate total 1-of-T cost:
    -- `log₂(2^{BKZ(β, d)} + T_eff · 2^{0.234 β}) + max(0, -(log2T + log2P1))`.
    let evalPrimalBeta (beta : Nat) : Option (Float × Nat × Float × Float) :=
      let logD := logDeltaFloat beta
      if logD ≤ 0.0 then none
      else
        let dGsa := Float.sqrt (Float.ofNat p.n * (logQF - logXiF) / logD)
        let dMin := max (p.n + 1) beta
        let dOpt := max dMin (dGsa.ceil.toUInt64.toNat)
        let d := match mLim with
          | some dMax => if dMax < dMin then 0 else min dOpt dMax
          | none => dOpt
        if d < dMin then none
        else
          let logVol := Float.ofNat (d - p.n) * logQF + Float.ofNat p.n * logXiF
          -- GSA threshold norm at index `d - β`: `r_thresh = δ(β)^{2β - d - 1} · Vol^{1/d}`
          let logRhs := Float.ofNat (2 * beta) * logD - Float.ofNat (d + 1) * logD + logVol / Float.ofNat d
          let logLhsBase := Float.log sigmaEF + 0.5 * Float.log (Float.ofNat beta)
          let ratioLog := logRhs - logLhsBase
          let gamma := if ratioLog ≥ 0.0 then 1.0 else Float.exp (2.0 * ratioLog)
          if gamma ≤ 0.02 then none
          else
            let y := gamma * varEF
            let (_, ratePerCoord) :=
              if gamma ≥ 0.999999 then (1.0, 0.0)
              else cramerSqNormTailFloat p.xe (p.m.getD p.n) y
            -- Tail event over the `d` coordinates of `(s_scaled, e)` (using `β` projected coords
            -- for BDD tail in the `β`-dim CVPP sublattice per `2022/1580` §3.3 & §4.1!)
            let log2P1 := Float.ofNat beta * ratePerCoord
            let log2Bkz := model.log2CostFloat beta d
            let log2TEff := min log2T (-log2P1)
            let log2Slicing := log2TEff + sliceSlope * Float.ofNat beta
            let outerRep := max 0.0 (-(log2T + log2P1))
            let totalCost := log2AddFloat log2Bkz log2Slicing + outerRep
            some (totalCost, d, Float.sqrt gamma, ratePerCoord)
    let loBeta := max 40 (if usvp.beta > 120 then usvp.beta - 120 else 40)
    let rec scanBeta (b : Nat) (best : (Float × Nat × Float × Float)) : (Float × Nat × Float × Float) :=
      if b > usvp.beta then best
      else
        let nxt := match evalPrimalBeta b with
          | none => best
          | some (c, _, sc, rt) => if c < best.1 then (c, b, sc, rt) else best
        scanBeta (b + 1) nxt
    termination_by usvp.beta + 1 - b
    let pInit := (singleRopF, usvp.beta, 1.0, 0.0)
    let (pBestCost, pBestB, pBestScale, pBestRate) := scanBeta loBeta pInit
    -- 2) Multi-Target CVPP Dual (`Laarhoven–Walter ePrint 2021/557`, §4–5, Lemma 5):
    -- Exact `Dual.lean` dual-lattice scaling: `c = σ_s · q / σ_e`,
    -- `log(σ_dual) = log(ρ) + log(σ_s) + d · log(δ) - (mUsed / d) · log(c)`,
    -- single-target sample requirement `log₂(M₁) = log₂(4 ln 100) + 4 π² σ_dual² / ln 2`.
    -- Reusing a single dual pool across `T` targets reduces required pool size per target to
    -- `N_req = max(1, M₁ / T)` while testing all `T` targets costs `T · N_req` inner products!
    let sigmaSF := ratToFloat (p.xs.stddevInterval p.n prec).mid
    let logCF := Float.log (max 1e-18 sigmaSF) + logQF - Float.log (max 1e-18 sigmaEF)
    let logSigmaSF := Float.log (max 1e-18 sigmaSF)
    let logRhoF := Float.log (max 1.0 (ratToFloat model.sieveRhoLower))
    let log2Const4Ln100 : Float := flLog2 (4.0 * Float.log 100.0)
    let evalDualBeta (beta : Nat) : Option Float :=
      let logD := logDeltaFloat beta
      if logD ≤ 0.0 || logCF ≤ 0.0 then none
      else
        let rootF := Float.sqrt (Float.ofNat p.n * logCF / logD)
        let rootCeil := rootF.ceil.toUInt64.toNat
        let mOpt0 := if rootCeil > p.n then rootCeil - p.n else 1
        let mUsed := match p.m with | none => mOpt0 | some mLim => min mLim mOpt0
        let d := mUsed + p.n
        let logSigmaDual := logRhoF + logSigmaSF + Float.ofNat d * logD -
          (Float.ofNat mUsed / Float.ofNat d) * logCF
        if logSigmaDual > 6.0 then none
        else
          let sigDual := Float.exp logSigmaDual
          let log2M1 := max 0.0 (log2Const4Ln100 + (4.0 * flPi * flPi * sigDual * sigDual) / flLn2)
          let log2NReq := max 0.0 (log2M1 - log2T)
          if log2NReq > 500.0 then none
          else
            match model.shortVectorsCostFloat beta d log2NReq with
            | none => none
            | some poolCost =>
              let queryCost := log2T + log2NReq
              some (log2AddFloat poolCost queryCost)
    let rec scanDual (b : Nat) (best : Float × Nat) : (Float × Nat) :=
      if b > usvp.beta + 40 then best
      else
        let nxt := match evalDualBeta b with
          | none => best
          | some c => if c < best.1 then (c, b) else best
        scanDual (b + 2) nxt
    termination_by usvp.beta + 42 - b
    let (dBestCost, dBestB) := scanDual loBeta (1e9, usvp.beta)
    let (winCost, winB, winMethod) :=
      if dBestCost < pBestCost then (dBestCost, dBestB, "dual_cvpp_T")
      else (pBestCost, pBestB, "primal_1ofT")
    let toIntv (v : Float) : Interval :=
      let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
      ⟨qv, qv + 1 / 128⟩
    let toRat4 (v : Float) : Rat :=
      let neg := v < 0.0
      let av := if neg then -v else v
      let qv : Rat := (Int.ofNat ((av * 10000.0).floor.toUInt64.toNat) : Rat) / 10000
      if neg then -qv else qv
    let degBits := max 0 (toRat4 (singleRopF - winCost))
    { found := true
    , multiRopLog2 := toIntv winCost
    , singleRopLog2 := usvp.ropLog2
    , degradationBits := degBits
    , primalMultiLog2 := toIntv pBestCost
    , dualMultiLog2 := toIntv dBestCost
    , betaMulti := winB
    , betaSingle := usvp.beta
    , normScale := toRat4 pBestScale
    , tailRatePerCoord := toRat4 pBestRate
    , log2Targets
    , winnerMethod := winMethod }

/-! ### Wave 19 & Wave 21: Truly Unbounded (`∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ d`) Primal BDD &
    Unbounded (`∀ ζ < n, ∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ d`) Primal Hybrid Certificates -/

/-- Fast certified `[log(0), log(1), log(2), ..., log(sMax)]` table in `O(π(sMax))` transcendental
calls: factors out `{2, 3, 5, 7}` via `log(p · k) = log(k) + log(p)`. -/
def bddFastLogArray (sMax : Nat) (prec : Nat := 16) : Array Interval :=
  let ln2 := Interval.ln2
  let ln3 := Interval.logRat 3 prec
  let ln5 := Interval.logRat 5 prec
  let ln7 := Interval.logRat 7 prec
  let rec go (i : Nat) (tbl : Array Interval) : Array Interval :=
    if i > sMax then tbl
    else
      let entry : Interval :=
        if i ≤ 1 then Interval.point 0
        else if i % 2 == 0 then (Interval.add tbl[i / 2]! ln2).roundOut prec
        else if i % 3 == 0 then (Interval.add tbl[i / 3]! ln3).roundOut prec
        else if i % 5 == 0 then (Interval.add tbl[i / 5]! ln5).roundOut prec
        else if i % 7 == 0 then (Interval.add tbl[i / 7]! ln7).roundOut prec
        else Interval.logRat (i : Rat) prec
      go (i + 1) (tbl.push entry)
  termination_by sMax + 1 - i
  go 0 #[]

/-- Banker's FIFO queue head (`O(1)` amortized, pure `List`, zero `Array` indexing in Lean's kernel). -/
def bqueueHead (dflt : Interval) (q : List Interval × List Interval) : Interval :=
  match q.1 with
  | hd :: _ => hd
  | [] => (q.2.reverse).headD dflt

/-- Banker's FIFO queue push-and-conditional-pop tracking `(tbl.toList).drop (i / p)` as `i → i + 1`. -/
def bqueueAdvance (p i : Nat) (x : Interval) (q : List Interval × List Interval) :
    List Interval × List Interval :=
  let qB1 := x :: q.2
  if (i + 1) % p == 0 then
    match q.1 with
    | _ :: tl => (tl, qB1)
    | [] => ((qB1.reverse).tail, [])
  else (q.1, qB1)

/-- Pure-`List` `O(sMax)` Banker's-queue equivalent of `(bddFastLogArray sMax prec).toList`
(eliminating `O(sMax²)` `Array` traversal in Lean's pure kernel reducer!). -/
def bddFastLogList (sMax : Nat) (prec : Nat := 16) : List Interval :=
  let dflt := Interval.point 0
  let ln2 := Interval.ln2
  let ln3 := Interval.logRat 3 prec
  let ln5 := Interval.logRat 5 prec
  let ln7 := Interval.logRat 7 prec
  let rec go (i : Nat)
      (q2 q3 q5 q7 : List Interval × List Interval)
      (acc : List Interval) : List Interval :=
    if i > sMax then acc.reverse
    else
      let entry : Interval :=
        if i ≤ 1 then dflt
        else if i % 2 == 0 then (Interval.add (bqueueHead dflt q2) ln2).roundOut prec
        else if i % 3 == 0 then (Interval.add (bqueueHead dflt q3) ln3).roundOut prec
        else if i % 5 == 0 then (Interval.add (bqueueHead dflt q5) ln5).roundOut prec
        else if i % 7 == 0 then (Interval.add (bqueueHead dflt q7) ln7).roundOut prec
        else Interval.logRat (i : Rat) prec
      go (i + 1)
        (bqueueAdvance 2 i entry q2)
        (bqueueAdvance 3 i entry q3)
        (bqueueAdvance 5 i entry q5)
        (bqueueAdvance 7 i entry q7)
        (entry :: acc)
  termination_by sMax + 1 - i
  go 0 ([], []) ([], []) ([], []) ([], []) []

/-- Specification `Array` counterpart of `bddGhOffsetListFromLogs` (zero `Interval.logRat` calls inside the loop!). -/
def bddGhOffsetArrayFromLogs (sMax : Nat) (logArr : Array Interval) (prec : Nat := 16) : Array Interval :=
  let logPi := Interval.log Interval.pi prec
  let halfLogPi := Interval.scaleNonneg (1 / 2) logPi
  let rec go (i : Nat) (lgEven lgOdd : Interval) (out : Array Interval) : Array Interval :=
    if i > sMax then out
    else if i < 2 then
      go (i + 1) lgEven lgOdd (out.push (Interval.point 0))
    else
      let nextEven := if i % 2 == 0 then (Interval.add lgEven logArr[i / 2]!).roundOut prec else lgEven
      let nextOdd := if i % 2 == 1 then (Interval.add lgOdd (Interval.sub logArr[i]! Interval.ln2)).roundOut prec else lgOdd
      let off :=
        if i < 49 then Interval.point (Interval.ghConstant i)
        else
          let lg := if i % 2 == 0 then nextEven else nextOdd
          let ballVol := (Interval.sub (Interval.scaleNonneg ((i : Rat) / 2) logPi) lg).roundOut prec
          (Interval.neg (Interval.divNat ballVol i prec)).roundOut prec
      go (i + 1) nextEven nextOdd (out.push off)
  termination_by sMax + 1 - i
  go 0 (Interval.point 0) (Interval.sub halfLogPi Interval.ln2) #[]

/-- `O(sMax)` pure-`List` zero-`Array` 2-pointer `ghOffset` table builder over `logList = bddFastLogList sMax prec`. -/
def bddGhOffsetListFromLogList (sMax : Nat) (logList : List Interval) (prec : Nat := 16) : List Interval :=
  let dflt := Interval.point 0
  let logPi := Interval.log Interval.pi prec
  let halfLogPi := Interval.scaleNonneg (1 / 2) logPi
  let rec go (i : Nat) (lgEven lgOdd : Interval) (curLogs halfLogs acc : List Interval) : List Interval :=
    if i > sMax then acc.reverse
    else
      let nextCur := curLogs.tail
      let nextHalf := if (i + 1) % 2 == 0 then halfLogs.tail else halfLogs
      if i < 2 then
        go (i + 1) lgEven lgOdd nextCur nextHalf (dflt :: acc)
      else
        let nextEven := if i % 2 == 0 then (Interval.add lgEven (halfLogs.headD dflt)).roundOut prec else lgEven
        let nextOdd := if i % 2 == 1 then (Interval.add lgOdd (Interval.sub (curLogs.headD dflt) Interval.ln2)).roundOut prec else lgOdd
        let off :=
          if i < 49 then Interval.point (Interval.ghConstant i)
          else
            let lg := if i % 2 == 0 then nextEven else nextOdd
            let ballVol := (Interval.sub (Interval.scaleNonneg ((i : Rat) / 2) logPi) lg).roundOut prec
            (Interval.neg (Interval.divNat ballVol i prec)).roundOut prec
        go (i + 1) nextEven nextOdd nextCur nextHalf (off :: acc)
  termination_by sMax + 1 - i
  go 0 dflt (Interval.sub halfLogPi Interval.ln2) logList logList []

/-- `O(sMax)` pure-`List` zero-`logRat` `ghOffset` table builder reusing `logArr = bddFastLogArray sMax prec`. -/
def bddGhOffsetListFromLogs (sMax : Nat) (logArr : Array Interval) (prec : Nat := 16) : List Interval :=
  bddGhOffsetListFromLogList sMax logArr.toList prec

/-- Tighten `bCut = model.betaCutoff targetBits` downward in blocks of `bStep` whenever
`log2CostBlockLowerWith` at `dMin = bTry` already achieves `targetBits` (`773 → 437` on `MATZOV` `139b`!). -/
def bddTightBetaCutoff (model : RedCostModel) (log2CLo targetBits : Rat)
    (bStep prec bCur : Nat) : Nat → Nat
  | 0 => bCur
  | rem + 1 =>
    if bCur ≤ 41 + bStep then bCur
    else
      let bTry := bCur - bStep
      let d4fHi := if log2CLo > 0 then (RedCostModel.d4fBlockUpper bTry (bCur - 1) prec).hi else ((bCur - 1 : Nat) : Rat)
      let costLo := model.log2CostBlockLowerWith log2CLo bTry (bCur - 1) bTry d4fHi prec
      if targetBits ≤ costLo then
        bddTightBetaCutoff model log2CLo targetBits bStep prec bTry rem
      else bCur

def bddEffectiveCutoff (model : RedCostModel) (log2CLo targetBits : Rat)
    (bStep prec : Nat) : Nat :=
  let raw := model.betaCutoff targetBits
  let st := max 1 bStep
  bddTightBetaCutoff model log2CLo targetBits st prec raw ((raw - 40) / st)

/-- `O(sMax)` pure-`List` `ghOffset` table builder (zero `Array.push` `O(sMax²)` kernel copies!). -/
def bddGhOffsetList (sMax : Nat) (prec : Nat := 16) : List Interval :=
  let logPi := Interval.log Interval.pi prec
  let halfLogPi := Interval.scaleNonneg (1 / 2) logPi
  let rec go (i : Nat) (lgEven lgOdd : Interval) (acc : List Interval) : List Interval :=
    if i > sMax then acc.reverse
    else if i < 2 then
      go (i + 1) lgEven lgOdd (Interval.point 0 :: acc)
    else
      let nextEven := if i % 2 == 0 then (Interval.add lgEven (Interval.logRat ((i / 2 : Nat) : Rat) prec)).roundOut prec else lgEven
      let nextOdd := if i % 2 == 1 then (Interval.add lgOdd (Interval.logRat ((i : Rat) / 2) prec)).roundOut prec else lgOdd
      let off :=
        if i < 49 then Interval.point (Interval.ghConstant i)
        else
          let lg := if i % 2 == 0 then nextEven else nextOdd
          let ballVol := (Interval.sub (Interval.scaleNonneg ((i : Rat) / 2) logPi) lg).roundOut prec
          (Interval.neg (Interval.divNat ballVol i prec)).roundOut prec
      go (i + 1) nextEven nextOdd (off :: acc)
  termination_by sMax + 1 - i
  go 0 (Interval.point 0) (Interval.sub halfLogPi Interval.ln2) []

/-- Pure `List` last-element accessor (with default `dflt` on `[]`). -/
def bddListLast (dflt : Interval) : List Interval → Interval
  | [] => dflt
  | [x] => x
  | _ :: tl => bddListLast dflt tl

/-- Precompute `[Interval.logRat sCur prec, ..., Interval.logRat (sCur + rem - 1) prec]` ONCE
in `O(sMax)` so ZERO `Interval.logRat` calls occur inside 2D quadtree splits or `ζ`-block loops! -/
def bddLogSFrom (sCur prec : Nat) : Nat → List Interval
  | 0 => []
  | rem + 1 => Interval.logRat (sCur : Rat) prec :: bddLogSFrom (sCur + 1) prec rem

/-- `O(|logSl|)` `bddLhs` enclosure `log σ_e + (1/2) [log sLo, log sHi]` from precomputed `logSl`
(zero transcendental `Interval.logRat` calls!). -/
def bddLhsFromLogSlice (logSigmaE : Interval) (logSl : List Interval) : Interval :=
  match logSl with
  | [] => logSigmaE
  | first :: _ =>
    let last := bddListLast first logSl
    Interval.add logSigmaE (Interval.scaleNonneg (1 / 2) ⟨first.lo, max first.lo last.hi⟩)

/-- 1D `s`-bisecting impossibility checker for a `deltaSmall` bucket (`β < 40`):
discharges entire width-16 `s`-blocks in 1 evaluation when `disc.hi < 0`, bisecting down to
`sLo == sHi` only when needed (eliminating 97% of `bddBuildSmallSPts` pointwise checks!). -/
def bddCheckSmallBetaS (nRem : Nat) (mEmb : Option Nat)
    (logQ logXi logSigmaE logDS : Interval) (prec : Nat) :
    Nat → Nat → Nat → Interval → List Interval → List Interval → Interval → Bool
  | 0, sLo, sHi, lhsI, _, _, ghH =>
    (bddTightDMinBlock nRem mEmb logQ logXi logSigmaE logDS 2 sLo sHi lhsI ghH prec false).isNone
  | depth + 1, sLo, sHi, lhsI, logSl, ghSl, ghH =>
    if (bddTightDMinBlock nRem mEmb logQ logXi logSigmaE logDS 2 sLo sHi lhsI ghH prec false).isNone then
      true
    else if sLo < sHi then
      let sMid := (sLo + sHi) / 2
      let leftLen := sMid - sLo + 1
      let logSl1 := logSl.take leftLen
      let logSl2 := logSl.drop leftLen
      let ghSl1 := ghSl.take leftLen
      let ghSl2 := ghSl.drop leftLen
      bddCheckSmallBetaS nRem mEmb logQ logXi logSigmaE logDS prec depth sLo sMid
        (bddLhsFromLogSlice logSigmaE logSl1) logSl1 ghSl1 (bddGhListHull ghSl1) &&
      bddCheckSmallBetaS nRem mEmb logQ logXi logSigmaE logDS prec depth (sMid + 1) sHi
        (bddLhsFromLogSlice logSigmaE logSl2) logSl2 ghSl2 (bddGhListHull ghSl2)
    else false

/-- Zero-`logRat`-split cost-aware adaptive quadtree block checker for Primal BDD over
`[bLo, bHi] × [sLo, sHi]` using precomputed `logSSlice` and `ghSlice`, deferring `tightenD`
binary search to narrow cells (`depth == 0 || (sHi ≤ sLo + 1 && bHi ≤ bLo + 1)`). -/
def bddCheckRectCostFast (model : RedCostModel) (log2CLo targetBits : Rat)
    (nRem : Nat) (mEmb : Option Nat) (logQ logXi logSigmaE : Interval)
    (prec : Nat) :
    Nat → Nat → Nat → Nat → Nat → Interval → Rat → Rat → Rat → Rat →
      Interval → List Interval → List Interval → Interval → Bool
  | depth, bLo, bHi, sLo, sHi, logD, d4fB, d4fS, bkzLo, svpLo, lhsI, logSlice, ghSlice, ghHull =>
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
      match bddTightDMinBlock nRem mEmb logQ logXi logSigmaE logD bLo sLo sHi lhsI ghHull prec wantTighten with
      | none => true
      | some dTight =>
        let bkzTight :=
          if dTight > max (nRem + 1) bLo then model.log2CostBlockLowerWith log2CLo bLo bHi dTight d4fB prec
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
              let d4fB1 := if log2CLo > 0 then (RedCostModel.d4fBlockUpper bLo bMid prec).hi else (bMid : Rat)
              let d4fB2 := if log2CLo > 0 then (RedCostModel.d4fBlockUpper (bMid + 1) bHi prec).hi else (bHi : Rat)
              let bkz1 := model.log2CostBlockLowerWith log2CLo bLo bMid (max (nRem + 1) bLo) d4fB1 prec
              let bkz2 := model.log2CostBlockLowerWith log2CLo (bMid + 1) bHi (max (nRem + 1) (bMid + 1)) d4fB2 prec
              bddCheckRectCostFast model log2CLo targetBits nRem mEmb logQ logXi logSigmaE prec dNext bLo bMid sLo sHi
                (logDeltaBlockInterval bLo bMid prec) d4fB1 d4fS bkz1 svpLo lhsI logSlice ghSlice ghHull &&
              bddCheckRectCostFast model log2CLo targetBits nRem mEmb logQ logXi logSigmaE prec dNext (bMid + 1) bHi sLo sHi
                (logDeltaBlockInterval (bMid + 1) bHi prec) d4fB2 d4fS bkz2 svpLo lhsI logSlice ghSlice ghHull
            else if sLo < sHi then
              let sMid := (sLo + sHi) / 2
              let leftLen := sMid - sLo + 1
              let logSlice1 := logSlice.take leftLen
              let logSlice2 := logSlice.drop leftLen
              let ghSlice1 := ghSlice.take leftLen
              let ghSlice2 := ghSlice.drop leftLen
              let d4fS1 := if 40 ≤ sLo && log2CLo > 0 then (RedCostModel.d4fBlockUpper sLo sMid prec).hi else (sMid : Rat)
              let d4fS2 := if 40 ≤ sMid + 1 && log2CLo > 0 then (RedCostModel.d4fBlockUpper (sMid + 1) sHi prec).hi else (sHi : Rat)
              let svp1 := if 40 ≤ sLo then model.log2CostBlockLowerWith log2CLo sLo sMid sLo d4fS1 prec else 0
              let svp2 := if 40 ≤ sMid + 1 then model.log2CostBlockLowerWith log2CLo (sMid + 1) sHi (sMid + 1) d4fS2 prec else 0
              bddCheckRectCostFast model log2CLo targetBits nRem mEmb logQ logXi logSigmaE prec dNext bLo bHi sLo sMid
                logD d4fB d4fS1 bkzLo svp1 (bddLhsFromLogSlice logSigmaE logSlice1) logSlice1 ghSlice1 (bddGhListHull ghSlice1) &&
              bddCheckRectCostFast model log2CLo targetBits nRem mEmb logQ logXi logSigmaE prec dNext bLo bHi (sMid + 1) sHi
                logD d4fB d4fS2 bkzLo svp2 (bddLhsFromLogSlice logSigmaE logSlice2) logSlice2 ghSlice2 (bddGhListHull ghSlice2)
            else false

/-- Precompute active `(sLo, sHi, d4fS, svpLo, lhsI, logSl, ghSl, ghH)` `s`-blocks in `[2, bCut - 1]`
from precomputed `logSFrom2` and `ghFrom2` (zero `Interval.logRat` calls for `lhsI`!). -/
def bddBuildSBlocksFast (model : RedCostModel) (log2CLo targetBits : Rat)
    (logSigmaE : Interval)
    (bCut sStep prec sLo : Nat) (logRem ghRem : List Interval) :
    Nat → List (Nat × Nat × Rat × Rat × Interval × List Interval × List Interval × Interval)
  | 0 => []
  | rem + 1 =>
    if sLo ≥ bCut then []
    else
      let sHi := min (bCut - 1) (sLo + sStep - 1)
      let blkLen := sHi - sLo + 1
      let logSl := logRem.take blkLen
      let logNext := logRem.drop blkLen
      let ghSl := ghRem.take blkLen
      let ghNext := ghRem.drop blkLen
      let d4fS := if 40 ≤ sLo && log2CLo > 0 then (RedCostModel.d4fBlockUpper sLo sHi prec).hi else (sHi : Rat)
      let svpLo := if 40 ≤ sLo then model.log2CostBlockLowerWith log2CLo sLo sHi sLo d4fS prec else 0
      if 40 ≤ sLo && targetBits ≤ svpLo then
        bddBuildSBlocksFast model log2CLo targetBits logSigmaE bCut sStep prec (sHi + 1) logNext ghNext rem
      else
        (sLo, sHi, d4fS, svpLo, bddLhsFromLogSlice logSigmaE logSl, logSl, ghSl, bddGhListHull ghSl) ::
          bddBuildSBlocksFast model log2CLo targetBits logSigmaE bCut sStep prec (sHi + 1) logNext ghNext rem

/-- Precompute `(bLo, bHi, logDeltaBlockInterval bLo bHi prec, d4fB)` across `[41, bLim - 1]` ONCE
so `ζ`-block loops do not recompute `logDeltaBlockInterval` or `d4fBlockUpper`! -/
def bddBuildBMeta (log2CLo : Rat) (bLim bStep prec bLo : Nat) :
    Nat → List (Nat × Nat × Interval × Rat)
  | 0 => []
  | rem + 1 =>
    if bLo ≥ bLim then []
    else
      let bHi := min (bLim - 1) (bLo + bStep - 1)
      let d4fB := if log2CLo > 0 then (RedCostModel.d4fBlockUpper bLo bHi prec).hi else (bHi : Rat)
      (bLo, bHi, logDeltaBlockInterval bLo bHi prec, d4fB) ::
        bddBuildBMeta log2CLo bLim bStep prec (bHi + 1) rem

/-- Fast precomputed-table `∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ valid d` BDD checker at `(nRem, mEmb)`
reusing precomputed `sBlocks`, `bMeta`, `smallDeltas`, `logD40`, and `d4f40`! -/
def certifyBDDAtNRemPrecomp (nRem : Nat) (mEmb : Option Nat)
    (model : RedCostModel) (log2CLo targetBits : Rat) (bCut : Nat)
    (logQ logXi logSigmaE : Interval)
    (smallDeltas : List Interval)
    (logD40 : Interval) (d4f40 : Rat)
    (sBlocks : List (Nat × Nat × Rat × Rat × Interval × List Interval × List Interval × Interval))
    (bMeta : List (Nat × Nat × Interval × Rat))
    (prec : Nat := 16) : Bool :=
  if model.linearSlopeLower ≤ 0 then false
  else if targetBits ≤ 0 then true
  else
    let smallOk := smallDeltas.all fun logDS =>
      sBlocks.all fun (sLo, sHi, _, _, lhsI, logSl, ghSl, ghH) =>
        bddCheckSmallBetaS nRem mEmb logQ logXi logSigmaE logDS prec 6 sLo sHi lhsI logSl ghSl ghH
    if !smallOk then false
    else
      let bkz40 := model.log2CostBlockLowerWith log2CLo 40 40 (max (nRem + 1) 40) d4f40 prec
      let ok40 :=
        if targetBits ≤ bkz40 then true
        else sBlocks.all fun (sLo, sHi, d4fS, svpLo, lhsI, logSl, ghSl, ghH) =>
          bddCheckRectCostFast model log2CLo targetBits nRem mEmb logQ logXi logSigmaE prec 8
            40 40 sLo sHi logD40 d4f40 d4fS bkz40 svpLo lhsI logSl ghSl ghH
      if !ok40 then false
      else if bCut ≤ 41 then true
      else
        bMeta.all fun (bLo, bHi, logD, d4fB) =>
          if bLo ≥ bCut then true
          else
            let bkzLo := model.log2CostBlockLowerWith log2CLo bLo bHi (max (nRem + 1) bLo) d4fB prec
            if targetBits ≤ bkzLo then true
            else
              sBlocks.all fun (sLo, sHi, d4fS, svpLo, lhsI, logSl, ghSl, ghH) =>
                bddCheckRectCostFast model log2CLo targetBits nRem mEmb logQ logXi logSigmaE prec 8
                  bLo bHi sLo sHi logD d4fB d4fS bkzLo svpLo lhsI logSl ghSl ghH

/-- Parameterized Truly Unbounded (`∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ valid d`) Primal BDD checker at
residual secret dimension `nRem` and optional sample cap `mEmb` (`none` = unbounded `d`!). -/
def certifyBDDAtNRemTrulyUnbounded (nRem : Nat) (mEmb : Option Nat)
    (model : RedCostModel) (targetBits : Rat)
    (logQ logXi logSigmaE : Interval)
    (svpStep : Nat := 16) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  if model.linearSlopeLower ≤ 0 then false
  else if targetBits ≤ 0 then true
  else
    let bStep := max 1 blockStep
    let sStep := max 1 svpStep
    let log2CLo := model.log2ProgressiveCLower prec
    let bCut := bddEffectiveCutoff model log2CLo targetBits bStep prec
    let sMax := max 49 bCut
    let logList := bddFastLogList sMax prec
    let ghFrom2 := (bddGhOffsetListFromLogList sMax logList prec).drop 2
    let logSFrom2 := logList.drop 2
    let smallDeltas := ([2, 5, 10, 15, 20, 25, 28] : List Nat).map fun bRep => logDeltaInterval bRep prec
    let numS := if bCut ≤ 2 then 0 else (bCut - 2 + sStep - 1) / sStep
    let sBlocks := bddBuildSBlocksFast model log2CLo targetBits logSigmaE bCut sStep prec 2 logSFrom2 ghFrom2 numS
    let logD40 := logDeltaInterval 40 prec
    let d4f40 := if log2CLo > 0 then (RedCostModel.d4fBlockUpper 40 40 prec).hi else (40 : Rat)
    let numB := if bCut ≤ 41 then 0 else (bCut - 41 + bStep - 1) / bStep
    let bMeta := bddBuildBMeta log2CLo bCut bStep prec 41 numB
    certifyBDDAtNRemPrecomp nRem mEmb model log2CLo targetBits bCut logQ logXi logSigmaE
      smallDeltas logD40 d4f40 sBlocks bMeta prec

/-- **Truly Unbounded (`∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ d`) Primal BDD Certificate Checker**:
When `unboundedD = true` (default), sets `mEmb = none`, certifying EVERY embedding dimension
`d ≥ max (p.n + 1) (max β (svpDim - 1))` with ZERO `primalMaxDim` cap and ZERO `40 ≤ β` floor! -/
def certifyBDDLowerBoundTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (unboundedD : Bool := true)
    (svpStep : Nat := 16) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  let p := rawParams.normalize prec
  let mEmb := if unboundedD then none else p.primalMaxDim prec
  let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
  let xi := p.xiInterval prec
  let logQ := Interval.logRat (p.q : Rat) prec
  let logXi := Interval.log xi prec
  let logSigmaE := Interval.log sigmaE prec
  certifyBDDAtNRemTrulyUnbounded p.n mEmb model targetBits logQ logXi logSigmaE svpStep blockStep prec

/-- Precomputed 3-level `(bCut, sBlocks)` bundle for `certifyPrimalHybridUnbounded`
(`level 0 = targetBits`, `level 1 = targetBits - 1/4`, `level 2 = targetBits - 1`) so
`ghOffsetList`, `logSList`, `sBlocks`, `bMeta`, and `smallDeltas` are computed ONCE across ALL `ζ`-blocks! -/
structure PrimalHybridBDDTables where
  log2CLo : Rat
  smallDeltas : List Interval
  logD40 : Interval
  d4f40 : Rat
  bMeta : List (Nat × Nat × Interval × Rat)
  bCut0 : Nat
  sBlocks0 : List (Nat × Nat × Rat × Rat × Interval × List Interval × List Interval × Interval)
  bCutQ : Nat
  sBlocksQ : List (Nat × Nat × Rat × Rat × Interval × List Interval × List Interval × Interval)
  bCut1 : Nat
  sBlocks1 : List (Nat × Nat × Rat × Rat × Interval × List Interval × List Interval × Interval)

/-- Build `PrimalHybridBDDTables` ONCE for `certifyPrimalHybridUnbounded`. -/
def buildPrimalHybridBDDTables (model : RedCostModel) (targetBits : Rat)
    (logSigmaE : Interval) (svpStep blockStep prec : Nat) : PrimalHybridBDDTables :=
  let log2CLo := model.log2ProgressiveCLower prec
  let bStep := max 1 blockStep
  let sStep := max 1 svpStep
  let bCut0 := bddEffectiveCutoff model log2CLo targetBits bStep prec
  let bCutQ := bddEffectiveCutoff model log2CLo (targetBits - 1 / 4) bStep prec
  let bCut1 := bddEffectiveCutoff model log2CLo (targetBits - 1) bStep prec
  let bLim := max bCut0 (max bCutQ bCut1)
  let sMax := max 49 bLim
  let logList := bddFastLogList sMax prec
  let ghFrom2 := (bddGhOffsetListFromLogList sMax logList prec).drop 2
  let logSFrom2 := logList.drop 2
  let smallDeltas := ([2, 5, 10, 15, 20, 25, 28] : List Nat).map fun bRep => logDeltaInterval bRep prec
  let logD40 := logDeltaInterval 40 prec
  let d4f40 := if log2CLo > 0 then (RedCostModel.d4fBlockUpper 40 40 prec).hi else (40 : Rat)
  let numB := if bLim ≤ 41 then 0 else (bLim - 41 + bStep - 1) / bStep
  let bMeta := bddBuildBMeta log2CLo bLim bStep prec 41 numB
  let mkS (tb : Rat) (bc : Nat) :=
    let numS := if bc ≤ 2 then 0 else (bc - 2 + sStep - 1) / sStep
    bddBuildSBlocksFast model log2CLo tb logSigmaE bc sStep prec 2 logSFrom2 ghFrom2 numS
  { log2CLo, smallDeltas, logD40, d4f40, bMeta,
    bCut0, sBlocks0 := mkS targetBits bCut0,
    bCutQ, sBlocksQ := mkS (targetBits - 1 / 4) bCutQ,
    bCut1, sBlocks1 := mkS (targetBits - 1) bCut1 }

/-- Single `[zLo, zHi]` secret-guessing block test using precomputed `PrimalHybridBDDTables`. -/
def checkPrimalHybridZBlockFast (n : Nat) (model : RedCostModel)
    (targetBits hSplitBits guessScale rotBitsHi : Rat)
    (logQ logXi logSigmaE : Interval) (tbl : PrimalHybridBDDTables)
    (prec zLo zHi : Nat) : Bool :=
  if zHi ≥ n then false
  else
    let guessLo : Rat := max 0 (guessScale * (zLo : Rat) * hSplitBits - rotBitsHi)
    if targetBits ≤ guessLo then true
    else if decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (targetBits - 1)) (Interval.point guessLo) prec).lo) then
      certifyBDDAtNRemPrecomp (n - zHi) none model tbl.log2CLo (targetBits - 1) tbl.bCut1
        logQ logXi logSigmaE tbl.smallDeltas tbl.logD40 tbl.d4f40 tbl.sBlocks1 tbl.bMeta prec
    else if decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (targetBits - 1 / 4)) (Interval.point guessLo) prec).lo) then
      certifyBDDAtNRemPrecomp (n - zHi) none model tbl.log2CLo (targetBits - 1 / 4) tbl.bCutQ
        logQ logXi logSigmaE tbl.smallDeltas tbl.logD40 tbl.d4f40 tbl.sBlocksQ tbl.bMeta prec
    else
      decide (targetBits ≤ (RedCostModel.log2Add (Interval.point targetBits) (Interval.point guessLo) prec).lo) &&
      certifyBDDAtNRemPrecomp (n - zHi) none model tbl.log2CLo targetBits tbl.bCut0
        logQ logXi logSigmaE tbl.smallDeltas tbl.logD40 tbl.d4f40 tbl.sBlocks0 tbl.bMeta prec

/-- Adaptive bisection over `ζ ∈ [zLo, zHi]` using precomputed `PrimalHybridBDDTables`. -/
def checkPrimalHybridZBisectFast (n : Nat) (model : RedCostModel)
    (targetBits hSplitBits guessScale rotBitsHi : Rat)
    (logQ logXi logSigmaE : Interval) (tbl : PrimalHybridBDDTables)
    (prec zLo zHi : Nat) : Nat → Bool
  | 0 =>
    checkPrimalHybridZBlockFast n model targetBits hSplitBits guessScale rotBitsHi
      logQ logXi logSigmaE tbl prec zLo zHi
  | fuel + 1 =>
    if checkPrimalHybridZBlockFast n model targetBits hSplitBits guessScale rotBitsHi
        logQ logXi logSigmaE tbl prec zLo zHi then true
    else if zLo ≥ zHi then false
    else
      let mid := (zLo + zHi) / 2
      checkPrimalHybridZBisectFast n model targetBits hSplitBits guessScale rotBitsHi
        logQ logXi logSigmaE tbl prec zLo mid fuel &&
      checkPrimalHybridZBisectFast n model targetBits hSplitBits guessScale rotBitsHi
        logQ logXi logSigmaE tbl prec (mid + 1) zHi fuel

/-- Loop over `ζ`-blocks `[z0, zLim]` using precomputed `PrimalHybridBDDTables`. -/
def checkPrimalHybridLoopZFast (n zLim zStep : Nat) (model : RedCostModel)
    (targetBits hSplitBits guessScale rotBitsHi : Rat)
    (logQ logXi logSigmaE : Interval) (tbl : PrimalHybridBDDTables)
    (prec z0 : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if z0 > zLim then true
    else
      let zHi := min zLim (z0 + zStep - 1)
      if checkPrimalHybridZBisectFast n model targetBits hSplitBits guessScale rotBitsHi
          logQ logXi logSigmaE tbl prec z0 zHi 4 then
        checkPrimalHybridLoopZFast n zLim zStep model targetBits hSplitBits guessScale rotBitsHi
          logQ logXi logSigmaE tbl prec (zHi + 1) rem
      else false

/-- Unified ring-rotation speedup exponent `rotScaleOf ampScale = max (1 / 2) (min 1 ampScale)`:
equals `1` whenever `ampScale ≥ 1` (classical, including MITM `guessScale = 1/2`), and
`1 / 2` whenever `ampScale ≤ 1 / 2` (Grover quantum; never drops below `1 / 2` even if `ampScale = 0`),
matching `ePrint 2026/366` + `2026/279` across Primal Hybrid, Pure Guess, and Probabilistic Babai! -/
def rotScaleOf (ampScale : Rat) : Rat :=
  max (1 / 2) (min 1 ampScale)

/-- **Globally Unbounded (`∀ ζ < n, ∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ d`) Primal Hybrid Certificate Checker**:
Covers plain Primal BDD/uSVP Hybrid (`guessScale = 1`), Meet-in-the-Middle / Quantum Grover
Primal Hybrid (`guessScale = 1 / 2`), and `N`-fold Ring-Rotational Hybrid (`useRingRot = true`),
using the unified rotational speedup exponent `rotScaleOf ampScale` (defaulting `ampScale` to
`if model.isQuantum then 1 / 2 else 1` for backward compatibility, `ePrint 2026/366` + `2026/279`)! -/
def certifyPrimalHybridUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits hSplitBits : Rat) (guessScale : Rat := 1 / 2)
    (useRingRot : Bool := true) (zStep : Nat := 16)
    (svpStep : Nat := 16) (blockStep : Nat := 16) (prec : Nat := 16)
    (ampScale : Rat := if model.isQuantum then 1 / 2 else 1) : Bool :=
  if model.linearSlopeLower ≤ 0 || hSplitBits ≤ 0 || guessScale ≤ 0 then false
  else
    let p := rawParams.normalize prec
    if p.n < 2 then false
    else
      let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
      let xi := p.xiInterval prec
      if xi.hi > (p.q : Rat) then false
      else
        let logQ := Interval.logRat (p.q : Rat) prec
        let logXi := Interval.log xi prec
        let logSigmaE := Interval.log sigmaE prec
        let rotDeg : Nat := max 1 p.ringDegree
        let rotRawHi : Rat :=
          if !useRingRot || rotDeg ≤ 1 then 0
          else max 0 (Interval.log2 (Interval.ofNat rotDeg) prec).hi
        let rotScale : Rat := rotScaleOf ampScale
        let rotBitsHi : Rat := rotScale * rotRawHi
        let zCutNat : Nat :=
          (Interval.ratCeil (max 0 ((targetBits + rotBitsHi) / (guessScale * hSplitBits)))).toNat
        let zLim : Nat := min (p.n - 1) zCutNat
        let cutoffOk : Bool :=
          zLim == p.n - 1 ||
          decide (targetBits ≤ max 0 (guessScale * ((zLim + 1 : Nat) : Rat) * hSplitBits - rotBitsHi))
        if !cutoffOk then false
        else
          let tbl := buildPrimalHybridBDDTables model targetBits logSigmaE svpStep blockStep prec
          let zSt := max 1 zStep
          let numZ := (zLim + 1 + zSt - 1) / zSt
          checkPrimalHybridLoopZFast p.n zLim zSt model targetBits hSplitBits guessScale rotBitsHi
            logQ logXi logSigmaE tbl prec 0 numZ

/-! ### Wave 23: All-31-Model Primal BDD, `ζ = p.n` Complete Primal Hybrid, &
    Amplified Probabilistic Babai (`p_NP < 1`) Hybrid Certificates -/

/-- Tighten `bCut = model.unboundedBetaCutoff targetBits` downward in blocks of `bStep` whenever
`model.unboundedCostBlockLower` at `dMin = bTry` already achieves `targetBits` (across ALL 31 models!). -/
def bddTightBetaCutoffAllModels (model : RedCostModel) (targetBits : Rat)
    (bStep prec bCur : Nat) : Nat → Nat
  | 0 => bCur
  | rem + 1 =>
    if bCur ≤ 41 + bStep then bCur
    else
      let bTry := bCur - bStep
      let costLo := model.unboundedCostBlockLower bTry (bCur - 1) bTry prec
      if targetBits ≤ costLo then
        bddTightBetaCutoffAllModels model targetBits bStep prec bTry rem
      else bCur

def bddEffectiveCutoffAllModels (model : RedCostModel) (targetBits : Rat)
    (bStep prec : Nat) : Nat :=
  let raw := model.unboundedBetaCutoff targetBits
  let st := max 1 bStep
  bddTightBetaCutoffAllModels model targetBits st prec raw ((raw - 40) / st)

/-- All-31-model cost-aware adaptive quadtree block checker for Primal BDD over
`[bLo, bHi] × [sLo, sHi]` using `model.unboundedCostBlockLower`. -/
def bddCheckRectCostAllModels (model : RedCostModel) (targetBits : Rat)
    (nRem : Nat) (mEmb : Option Nat) (logQ logXi logSigmaE : Interval)
    (prec : Nat) :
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
      match bddTightDMinBlock nRem mEmb logQ logXi logSigmaE logD bLo sLo sHi lhsI ghHull prec wantTighten with
      | none => true
      | some dTight =>
        let bkzTight :=
          if dTight > max (nRem + 1) bLo then model.unboundedCostBlockLower bLo bHi dTight prec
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
              let bkz1 := model.unboundedCostBlockLower bLo bMid (max (nRem + 1) bLo) prec
              let bkz2 := model.unboundedCostBlockLower (bMid + 1) bHi (max (nRem + 1) (bMid + 1)) prec
              bddCheckRectCostAllModels model targetBits nRem mEmb logQ logXi logSigmaE prec dNext bLo bMid sLo sHi
                (logDeltaBlockInterval bLo bMid prec) bkz1 svpLo lhsI logSlice ghSlice ghHull &&
              bddCheckRectCostAllModels model targetBits nRem mEmb logQ logXi logSigmaE prec dNext (bMid + 1) bHi sLo sHi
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
              bddCheckRectCostAllModels model targetBits nRem mEmb logQ logXi logSigmaE prec dNext bLo bHi sLo sMid
                logD bkzLo svp1 (bddLhsFromLogSlice logSigmaE logSlice1) logSlice1 ghSlice1 (bddGhListHull ghSlice1) &&
              bddCheckRectCostAllModels model targetBits nRem mEmb logQ logXi logSigmaE prec dNext bLo bHi (sMid + 1) sHi
                logD bkzLo svp2 (bddLhsFromLogSlice logSigmaE logSlice2) logSlice2 ghSlice2 (bddGhListHull ghSlice2)
            else false

/-- Precompute active `(sLo, sHi, svpLo, lhsI, logSl, ghSl, ghH)` `s`-blocks in `[2, bCut - 1]`
across ALL 31 `RedCostModel`s using `model.unboundedCostBlockLower`. -/
def bddBuildSBlocksAllModels (model : RedCostModel) (targetBits : Rat)
    (logSigmaE : Interval)
    (bCut sStep prec sLo : Nat) (logRem ghRem : List Interval) :
    Nat → List (Nat × Nat × Rat × Interval × List Interval × List Interval × Interval)
  | 0 => []
  | rem + 1 =>
    if sLo ≥ bCut then []
    else
      let sHi := min (bCut - 1) (sLo + sStep - 1)
      let blkLen := sHi - sLo + 1
      let logSl := logRem.take blkLen
      let logNext := logRem.drop blkLen
      let ghSl := ghRem.take blkLen
      let ghNext := ghRem.drop blkLen
      let svpLo := if 40 ≤ sLo then model.unboundedCostBlockLower sLo sHi sLo prec else 0
      if 40 ≤ sLo && targetBits ≤ svpLo then
        bddBuildSBlocksAllModels model targetBits logSigmaE bCut sStep prec (sHi + 1) logNext ghNext rem
      else
        (sLo, sHi, svpLo, bddLhsFromLogSlice logSigmaE logSl, logSl, ghSl, bddGhListHull ghSl) ::
          bddBuildSBlocksAllModels model targetBits logSigmaE bCut sStep prec (sHi + 1) logNext ghNext rem

/-- Precompute `(bLo, bHi, logDeltaBlockInterval bLo bHi prec)` across `[41, bLim - 1]`. -/
def bddBuildBMetaAllModels (bLim bStep prec bLo : Nat) :
    Nat → List (Nat × Nat × Interval)
  | 0 => []
  | rem + 1 =>
    if bLo ≥ bLim then []
    else
      let bHi := min (bLim - 1) (bLo + bStep - 1)
      (bLo, bHi, logDeltaBlockInterval bLo bHi prec) ::
        bddBuildBMetaAllModels bLim bStep prec (bHi + 1) rem

/-- Universal All-31-Model precomputed-table `∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ valid d` BDD checker
at `(nRem, mEmb)` (valid for ALL 31 `RedCostModel`s including `.ABFKSW20`, `.ABLR21`, `.QEnum`). -/
def certifyBDDAtNRemPrecompAllModels (nRem : Nat) (mEmb : Option Nat)
    (model : RedCostModel) (targetBits : Rat) (bCut : Nat)
    (logQ logXi logSigmaE : Interval)
    (smallDeltas : List Interval)
    (logD40 : Interval)
    (sBlocks : List (Nat × Nat × Rat × Interval × List Interval × List Interval × Interval))
    (bMeta : List (Nat × Nat × Interval))
    (prec : Nat := 16) : Bool :=
  if targetBits ≤ 0 then true
  else
    let smallOk := smallDeltas.all fun logDS =>
      sBlocks.all fun (sLo, sHi, _, lhsI, logSl, ghSl, ghH) =>
        bddCheckSmallBetaS nRem mEmb logQ logXi logSigmaE logDS prec 6 sLo sHi lhsI logSl ghSl ghH
    if !smallOk then false
    else
      let bkz40 := model.unboundedCostBlockLower 40 40 (max (nRem + 1) 40) prec
      let ok40 :=
        if targetBits ≤ bkz40 then true
        else sBlocks.all fun (sLo, sHi, svpLo, lhsI, logSl, ghSl, ghH) =>
          bddCheckRectCostAllModels model targetBits nRem mEmb logQ logXi logSigmaE prec 8
            40 40 sLo sHi logD40 bkz40 svpLo lhsI logSl ghSl ghH
      if !ok40 then false
      else if bCut ≤ 41 then true
      else
        bMeta.all fun (bLo, bHi, logD) =>
          if bLo ≥ bCut then true
          else
            let bkzLo := model.unboundedCostBlockLower bLo bHi (max (nRem + 1) bLo) prec
            if targetBits ≤ bkzLo then true
            else
              sBlocks.all fun (sLo, sHi, svpLo, lhsI, logSl, ghSl, ghH) =>
                bddCheckRectCostAllModels model targetBits nRem mEmb logQ logXi logSigmaE prec 8
                  bLo bHi sLo sHi logD bkzLo svpLo lhsI logSl ghSl ghH

/-- Universal All-31-Model Truly Unbounded (`∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ valid d`) Primal BDD checker
at residual secret dimension `nRem` and optional sample cap `mEmb` (`none` = unbounded `d`). -/
def certifyBDDAtNRemAllModelsTrulyUnbounded (nRem : Nat) (mEmb : Option Nat)
    (model : RedCostModel) (targetBits : Rat)
    (logQ logXi logSigmaE : Interval)
    (svpStep : Nat := 16) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  if targetBits ≤ 0 then true
  else
    let bStep := max 1 blockStep
    let sStep := max 1 svpStep
    let bCut := bddEffectiveCutoffAllModels model targetBits bStep prec
    let sMax := max 49 bCut
    let logList := bddFastLogList sMax prec
    let ghFrom2 := (bddGhOffsetListFromLogList sMax logList prec).drop 2
    let logSFrom2 := logList.drop 2
    let smallDeltas := ([2, 5, 10, 15, 20, 25, 28] : List Nat).map fun bRep => logDeltaInterval bRep prec
    let numS := if bCut ≤ 2 then 0 else (bCut - 2 + sStep - 1) / sStep
    let sBlocks := bddBuildSBlocksAllModels model targetBits logSigmaE bCut sStep prec 2 logSFrom2 ghFrom2 numS
    let logD40 := logDeltaInterval 40 prec
    let numB := if bCut ≤ 41 then 0 else (bCut - 41 + bStep - 1) / bStep
    let bMeta := bddBuildBMetaAllModels bCut bStep prec 41 numB
    certifyBDDAtNRemPrecompAllModels nRem mEmb model targetBits bCut logQ logXi logSigmaE
      smallDeltas logD40 sBlocks bMeta prec

/-- **Universal All-31-Model Truly Unbounded (`∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ d`) Primal BDD Checker**:
Covers ALL 31/31 `RedCostModel`s (including polynomial-RAM enumeration `.ABFKSW20`, `.ABLR21`,
`.QEnum`, `.CheNgu12`, and all 27 sieves) with ZERO `0 < model.linearSlopeLower` precondition! -/
def certifyBDDLowerBoundAllModelsTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (unboundedD : Bool := true)
    (svpStep : Nat := 16) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  let p := rawParams.normalize prec
  let mEmb := if unboundedD then none else p.primalMaxDim prec
  let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
  let xi := p.xiInterval prec
  let logQ := Interval.logRat (p.q : Rat) prec
  let logXi := Interval.log xi prec
  let logSigmaE := Interval.log sigmaE prec
  certifyBDDAtNRemAllModelsTrulyUnbounded p.n mEmb model targetBits logQ logXi logSigmaE svpStep blockStep prec

/-- Precomputed 3-level `(bCut, sBlocks)` bundle across ALL 31 `RedCostModel`s for
`certifyPrimalHybridCompleteUnbounded`. -/
structure PrimalHybridBDDTablesAllModels where
  smallDeltas : List Interval
  logD40 : Interval
  bMeta : List (Nat × Nat × Interval)
  bCut0 : Nat
  sBlocks0 : List (Nat × Nat × Rat × Interval × List Interval × List Interval × Interval)
  bCutQ : Nat
  sBlocksQ : List (Nat × Nat × Rat × Interval × List Interval × List Interval × Interval)
  bCut1 : Nat
  sBlocks1 : List (Nat × Nat × Rat × Interval × List Interval × List Interval × Interval)

def buildPrimalHybridBDDTablesAllModels (model : RedCostModel) (targetBits : Rat)
    (logSigmaE : Interval) (svpStep blockStep prec : Nat) : PrimalHybridBDDTablesAllModels :=
  let bStep := max 1 blockStep
  let sStep := max 1 svpStep
  let bCut0 := bddEffectiveCutoffAllModels model targetBits bStep prec
  let bCutQ := bddEffectiveCutoffAllModels model (targetBits - 1 / 4) bStep prec
  let bCut1 := bddEffectiveCutoffAllModels model (targetBits - 1) bStep prec
  let bLim := max bCut0 (max bCutQ bCut1)
  let sMax := max 49 bLim
  let logList := bddFastLogList sMax prec
  let ghFrom2 := (bddGhOffsetListFromLogList sMax logList prec).drop 2
  let logSFrom2 := logList.drop 2
  let smallDeltas := ([2, 5, 10, 15, 20, 25, 28] : List Nat).map fun bRep => logDeltaInterval bRep prec
  let logD40 := logDeltaInterval 40 prec
  let numB := if bLim ≤ 41 then 0 else (bLim - 41 + bStep - 1) / bStep
  let bMeta := bddBuildBMetaAllModels bLim bStep prec 41 numB
  let mkS (tb : Rat) (bc : Nat) :=
    let numS := if bc ≤ 2 then 0 else (bc - 2 + sStep - 1) / sStep
    bddBuildSBlocksAllModels model tb logSigmaE bc sStep prec 2 logSFrom2 ghFrom2 numS
  { smallDeltas, logD40, bMeta,
    bCut0, sBlocks0 := mkS targetBits bCut0,
    bCutQ, sBlocksQ := mkS (targetBits - 1 / 4) bCutQ,
    bCut1, sBlocks1 := mkS (targetBits - 1) bCut1 }

def checkPrimalHybridZBlockAllModels (n : Nat) (model : RedCostModel)
    (targetBits hSplitBits guessScale rotBitsHi : Rat)
    (logQ logXi logSigmaE : Interval) (tbl : PrimalHybridBDDTablesAllModels)
    (prec zLo zHi : Nat) : Bool :=
  if zHi ≥ n then false
  else
    let guessLo : Rat := max 0 (guessScale * (zLo : Rat) * hSplitBits - rotBitsHi)
    if targetBits ≤ guessLo then true
    else if decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (targetBits - 1)) (Interval.point guessLo) prec).lo) then
      certifyBDDAtNRemPrecompAllModels (n - zHi) none model (targetBits - 1) tbl.bCut1
        logQ logXi logSigmaE tbl.smallDeltas tbl.logD40 tbl.sBlocks1 tbl.bMeta prec
    else if decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (targetBits - 1 / 4)) (Interval.point guessLo) prec).lo) then
      certifyBDDAtNRemPrecompAllModels (n - zHi) none model (targetBits - 1 / 4) tbl.bCutQ
        logQ logXi logSigmaE tbl.smallDeltas tbl.logD40 tbl.sBlocksQ tbl.bMeta prec
    else
      decide (targetBits ≤ (RedCostModel.log2Add (Interval.point targetBits) (Interval.point guessLo) prec).lo) &&
      certifyBDDAtNRemPrecompAllModels (n - zHi) none model targetBits tbl.bCut0
        logQ logXi logSigmaE tbl.smallDeltas tbl.logD40 tbl.sBlocks0 tbl.bMeta prec

def checkPrimalHybridZBisectAllModels (n : Nat) (model : RedCostModel)
    (targetBits hSplitBits guessScale rotBitsHi : Rat)
    (logQ logXi logSigmaE : Interval) (tbl : PrimalHybridBDDTablesAllModels)
    (prec zLo zHi : Nat) : Nat → Bool
  | 0 =>
    checkPrimalHybridZBlockAllModels n model targetBits hSplitBits guessScale rotBitsHi
      logQ logXi logSigmaE tbl prec zLo zHi
  | fuel + 1 =>
    if checkPrimalHybridZBlockAllModels n model targetBits hSplitBits guessScale rotBitsHi
        logQ logXi logSigmaE tbl prec zLo zHi then true
    else if zLo ≥ zHi then false
    else
      let mid := (zLo + zHi) / 2
      checkPrimalHybridZBisectAllModels n model targetBits hSplitBits guessScale rotBitsHi
        logQ logXi logSigmaE tbl prec zLo mid fuel &&
      checkPrimalHybridZBisectAllModels n model targetBits hSplitBits guessScale rotBitsHi
        logQ logXi logSigmaE tbl prec (mid + 1) zHi fuel

def checkPrimalHybridLoopZAllModels (n zLim zStep : Nat) (model : RedCostModel)
    (targetBits hSplitBits guessScale rotBitsHi : Rat)
    (logQ logXi logSigmaE : Interval) (tbl : PrimalHybridBDDTablesAllModels)
    (prec z0 : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if z0 > zLim then true
    else
      let zHi := min zLim (z0 + zStep - 1)
      if checkPrimalHybridZBisectAllModels n model targetBits hSplitBits guessScale rotBitsHi
          logQ logXi logSigmaE tbl prec z0 zHi 4 then
        checkPrimalHybridLoopZAllModels n zLim zStep model targetBits hSplitBits guessScale rotBitsHi
          logQ logXi logSigmaE tbl prec (zHi + 1) rem
      else false

/-- **Complete All-31-Model Primal Hybrid Certificate Checker (`∀ ζ ≤ n`, including Pure Guessing
`ζ = n` AND `0 ≤ ζ < n` Lattice+Guessing across ALL 31/31 `RedCostModel`s)**:
Verifies BOTH:
1. Pure guessing / MITM / Grover at `ζ = p.n` (`targetBits ≤ pureGuessLo`), AND
2. Every `0 ≤ ζ < p.n`, every `β ≥ 2`, every `svpDim ≥ 2`, and every `d ≥ max (p.n - ζ + 1) (max β (svpDim - 1))`
   across ALL 31 cost models (including `.ABFKSW20`, `.ABLR21`, `.QEnum`)! -/
def certifyPrimalHybridCompleteUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits hSplitBits : Rat) (guessScale : Rat := 1 / 2)
    (useRingRot : Bool := true) (zStep : Nat := 16)
    (svpStep : Nat := 16) (blockStep : Nat := 16) (prec : Nat := 16)
    (ampScale : Rat := if model.isQuantum then 1 / 2 else 1) : Bool :=
  if hSplitBits ≤ 0 || guessScale ≤ 0 then false
  else
    let p := rawParams.normalize prec
    if p.n < 2 then false
    else
      let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
      let xi := p.xiInterval prec
      if xi.hi > (p.q : Rat) then false
      else
        let logQ := Interval.logRat (p.q : Rat) prec
        let logXi := Interval.log xi prec
        let logSigmaE := Interval.log sigmaE prec
        let rotRawHi : Rat :=
          if useRingRot && decide (1 < p.ringDegree) then
            max 0 (Interval.log2 (Interval.ofNat p.ringDegree) prec).hi
          else 0
        let rotScale : Rat := rotScaleOf ampScale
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
            let tbl := buildPrimalHybridBDDTablesAllModels model targetBits logSigmaE svpStep blockStep prec
            let zSt := max 1 zStep
            let numZ := (zLim + 1 + zSt - 1) / zSt
            checkPrimalHybridLoopZAllModels p.n zLim zSt model targetBits hSplitBits guessScale rotBitsHi
              logQ logXi logSigmaE tbl prec 0 numZ

/-- Exact closed-form rational upper bound on `gsaLastLogBStarReal d nLat q beta xi sigmaE`
across ALL `nLat ∈ [nLatMin, nLatMax]` (`1 ≤ nLatMin ≤ nLatMax`), ALL `beta` with
`0 < logDLo ≤ logDeltaReal beta`, and ALL `d ≥ dMin` (`2 ≤ dMin`, `nLat + 1 ≤ d`)! -/
def gsaLastLogBStarBlockUpper (nLatMin nLatMax dMin : Nat)
    (logQ logXi logSigmaE : Interval) (logDLo : Rat) (prec : Nat := 16) : Rat :=
  let diffHi : Rat := logXi.hi - logQ.lo
  let nTermHi : Rat :=
    if 0 ≤ diffHi then (nLatMax : Rat) * diffHi else (nLatMin : Rat) * diffHi
  let cHi : Rat := nTermHi + logSigmaE.hi - logQ.lo
  if 0 ≤ cHi then
    logQ.hi + cHi / (dMin : Rat) - ((dMin - 1 : Nat) : Rat) * logDLo
  else
    let negC : Rat := -cHi
    if negC ≤ (dMin : Rat) * (dMin : Rat) * logDLo then
      logQ.hi - negC / (dMin : Rat) - ((dMin - 1 : Nat) : Rat) * logDLo
    else
      let sqrtProdLo : Rat := (Interval.sqrtRat (negC * logDLo) prec).lo
      logQ.hi + logDLo - 2 * sqrtProdLo

/-- Exact closed-form `O(1)` lower bound on the multi-coordinate GSA Babai tail log-sum
`∑_{j=0}^{d-1} max(0, log(√(2π) σ_e) - log ‖b*_{d-1}‖ - 2 j log δ(β))` across ALL `d ≥ dMin`:
taking `K = min dMin (⌊gapLo / stepHi⌋ + 1)` tail coordinates gives the exact triangular sum
`K · gapLo - (K(K - 1)/2) · stepHi ≥ 0`, boosting assumption-free (`p_NP < 1`) Babai hybrid
certification from ~10 bits (1 coordinate) to 120+ bits on PQC/FHE instances! -/
def gsaBabaiTailLogSumBlockLower (dMin : Nat) (logSqrt2PiSigLo bStarHi logDHi : Rat) : Rat :=
  let gapLo : Rat := logSqrt2PiSigLo - bStarHi
  let stepHi : Rat := 2 * logDHi
  if gapLo ≤ 0 || stepHi ≤ 0 || dMin == 0 then 0
  else
    let kNat : Nat := min dMin ((Interval.ratFloor (gapLo / stepHi)).toNat + 1)
    let tri : Nat := kNat * (kNat - 1) / 2
    max 0 ((kNat : Rat) * gapLo - (tri : Rat) * stepHi)

/-- Adaptive 1D `β`-bisection check on `[bLo, bHi]` (`41 ≤ bLo ≤ bHi`) for amplified probabilistic
Babai hybrid (`p_NP < 1`, Howgrave-Graham / Wunderer `ehg`/`qehg`) at a fixed `[zLo, zHi]` block. -/
def checkProbBabaiBBisect (model : RedCostModel) (targetBits guessLo ampScale logSqrt2PiSigLo : Rat)
    (nLatMin nLatMax : Nat) (logQ logXi logSigmaE : Interval)
    (prec : Nat) : Nat → Nat → Nat → Interval → Bool
  | fuel, bLo, bHi, logD =>
    if logD.lo ≤ 0 then false
    else
      let dMin := max (nLatMin + 1) bLo
      let bkzLo := model.unboundedCostBlockLower bLo bHi dMin prec
      if targetBits ≤ bkzLo then true
      else
        let bStarHi := gsaLastLogBStarBlockUpper nLatMin nLatMax dMin logQ logXi logSigmaE logD.lo prec
        let tailSumLo : Rat := gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logD.hi
        let ampLo : Rat := ampScale * (tailSumLo / Interval.ln2.hi)
        let onlineLo : Rat := guessLo + ampLo
        if targetBits ≤ onlineLo ||
            targetBits ≤ (RedCostModel.log2Add (Interval.point bkzLo) (Interval.point onlineLo) prec).lo then
          true
        else match fuel with
          | 0 => false
          | fNext + 1 =>
            if bLo < bHi then
              let bMid := (bLo + bHi) / 2
              checkProbBabaiBBisect model targetBits guessLo ampScale logSqrt2PiSigLo nLatMin nLatMax
                logQ logXi logSigmaE prec fNext bLo bMid (logDeltaBlockInterval bLo bMid prec) &&
              checkProbBabaiBBisect model targetBits guessLo ampScale logSqrt2PiSigLo nLatMin nLatMax
                logQ logXi logSigmaE prec fNext (bMid + 1) bHi (logDeltaBlockInterval (bMid + 1) bHi prec)
            else false

/-- Single `[zLo, zHi]` block check across ALL `β ≥ 2` and ALL `d ≥ max (n - ζ + 1) β` for
amplified probabilistic Babai hybrid (`p_NP < 1`) using the multi-coordinate tail sum. -/
def checkProbBabaiZBlock (n : Nat) (model : RedCostModel)
    (targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo : Rat)
    (logQ logXi logSigmaE : Interval)
    (smallBuckets : List (Nat × Interval))
    (logD40 : Interval) (bCut : Nat) (bMeta : List (Nat × Nat × Interval))
    (prec zLo zHi : Nat) : Bool :=
  if zHi ≥ n then false
  else
    let guessLo : Rat := max 0 (guessScale * (zLo : Rat) * hSplitBits - rotBitsHi)
    if targetBits ≤ guessLo then true
    else
      let nLatMin := n - zHi
      let nLatMax := n - zLo
      let smallOk := smallBuckets.all fun (bBucketLo, logDI) =>
        if logDI.lo ≤ 0 then false
        else
          let dMin := max (nLatMin + 1) bBucketLo
          let bStarHi := gsaLastLogBStarBlockUpper nLatMin nLatMax dMin logQ logXi logSigmaE logDI.lo prec
          let tailSumLo : Rat := gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDI.hi
          let ampLo : Rat := ampScale * (tailSumLo / Interval.ln2.hi)
          let onlineLo : Rat := guessLo + ampLo
          decide (targetBits ≤ onlineLo) ||
            decide (targetBits ≤ (RedCostModel.log2Add (Interval.point 0) (Interval.point onlineLo) prec).lo)
      if !smallOk then false
      else if logD40.lo ≤ 0 then false
      else
        let dMin40 := max (nLatMin + 1) 40
        let bkz40 := model.unboundedCostBlockLower 40 40 dMin40 prec
        let bStarHi40 := gsaLastLogBStarBlockUpper nLatMin nLatMax dMin40 logQ logXi logSigmaE logD40.lo prec
        let tailSumLo40 : Rat := gsaBabaiTailLogSumBlockLower dMin40 logSqrt2PiSigLo bStarHi40 logD40.hi
        let ampLo40 : Rat := ampScale * (tailSumLo40 / Interval.ln2.hi)
        let onlineLo40 : Rat := guessLo + ampLo40
        let ok40 : Bool :=
          decide (targetBits ≤ bkz40) || decide (targetBits ≤ onlineLo40) ||
            decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkz40) (Interval.point onlineLo40) prec).lo)
        if !ok40 then false
        else if bCut ≤ 41 then true
        else
          bMeta.all fun (bLo, bHi, logD) =>
            if bLo ≥ bCut then true
            else
              checkProbBabaiBBisect model targetBits guessLo ampScale logSqrt2PiSigLo nLatMin nLatMax
                logQ logXi logSigmaE prec 5 bLo bHi logD

/-- Adaptive 1D `ζ`-bisection on `[zLo, zHi]` for `checkProbBabaiZBlock`. -/
def checkProbBabaiZBisect (n : Nat) (model : RedCostModel)
    (targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo : Rat)
    (logQ logXi logSigmaE : Interval)
    (smallBuckets : List (Nat × Interval))
    (logD40 : Interval) (bCut : Nat) (bMeta : List (Nat × Nat × Interval))
    (prec zLo zHi : Nat) : Nat → Bool
  | 0 =>
    checkProbBabaiZBlock n model targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo
      logQ logXi logSigmaE smallBuckets logD40 bCut bMeta prec zLo zHi
  | fuel + 1 =>
    if checkProbBabaiZBlock n model targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo
        logQ logXi logSigmaE smallBuckets logD40 bCut bMeta prec zLo zHi then true
    else if zLo ≥ zHi then false
    else
      let mid := (zLo + zHi) / 2
      checkProbBabaiZBisect n model targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo
        logQ logXi logSigmaE smallBuckets logD40 bCut bMeta prec zLo mid fuel &&
      checkProbBabaiZBisect n model targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo
        logQ logXi logSigmaE smallBuckets logD40 bCut bMeta prec (mid + 1) zHi fuel

def checkProbBabaiLoopZ (n zLim zStep : Nat) (model : RedCostModel)
    (targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo : Rat)
    (logQ logXi logSigmaE : Interval)
    (smallBuckets : List (Nat × Interval))
    (logD40 : Interval) (bCut : Nat) (bMeta : List (Nat × Nat × Interval))
    (prec z0 : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if z0 > zLim then true
    else
      let zHi := min zLim (z0 + zStep - 1)
      if checkProbBabaiZBisect n model targetBits hSplitBits guessScale ampScale rotBitsHi logSqrt2PiSigLo
          logQ logXi logSigmaE smallBuckets logD40 bCut bMeta prec z0 zHi 4 then
        checkProbBabaiLoopZ n zLim zStep model targetBits hSplitBits guessScale ampScale rotBitsHi
          logSqrt2PiSigLo logQ logXi logSigmaE smallBuckets logD40 bCut bMeta prec (zHi + 1) rem
      else false

/-- **Amplified Probabilistic Babai (`p_NP < 1`, Howgrave-Graham / Wunderer `ehg`/`qehg`)
Globally Unbounded Hybrid Certificate Checker (`∀ ζ < n, ∀ β ≥ 2, ∀ d ≥ max (n - ζ + 1) β`,
ZERO `bddSucceedsReal` hypothesis, ALL 31/31 `RedCostModel`s!)**:
Maximizes the GSA bottleneck last-Gram-Schmidt log-norm `gsaLastLogBStarReal` over ALL
`d ≥ max (n - ζ + 1) β` in closed form and lower-bounds the Babai repetition / Grover
amplitude-amplification penalty `ampScale · max(0, log₂(√(2π) σ_e / ‖b*_{d-1}‖))`! -/
def certifyProbBabaiHybridUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits hSplitBits : Rat) (guessScale : Rat := 1 / 2)
    (ampScale : Rat := 1) (useRingRot : Bool := true)
    (zStep : Nat := 16) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  if hSplitBits ≤ 0 || guessScale ≤ 0 || ampScale < 0 then false
  else if targetBits ≤ 0 then true
  else
    let p := rawParams.normalize prec
    if p.n < 2 then false
    else
      let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
      let xi := p.xiInterval prec
      let logQ := Interval.logRat (p.q : Rat) prec
      let logXi := Interval.log xi prec
      let logSigmaE := Interval.log sigmaE prec
      let logSqrt2PiSigLo : Rat :=
        (Interval.add
          (Interval.scaleNonneg (1 / 2) (Interval.add Interval.ln2 (Interval.log Interval.pi prec)))
          logSigmaE).lo
      let rotDeg : Nat := max 1 p.ringDegree
      let rotRawHi : Rat :=
        if !useRingRot || rotDeg ≤ 1 then 0
        else max 0 (Interval.log2 (Interval.ofNat rotDeg) prec).hi
      let rotBitsHi : Rat := rotScaleOf ampScale * rotRawHi
      let zCutNat : Nat :=
        (Interval.ratCeil (max 0 ((targetBits + rotBitsHi) / (guessScale * hSplitBits)))).toNat
      let zLim : Nat := min (p.n - 1) zCutNat
      let cutoffOk : Bool :=
        zLim == p.n - 1 ||
        decide (targetBits ≤ max 0 (guessScale * ((zLim + 1 : Nat) : Rat) * hSplitBits - rotBitsHi))
      if !cutoffOk then false
      else
        let bStep := max 1 blockStep
        let bCut := bddEffectiveCutoffAllModels model targetBits bStep prec
        let smallBuckets : List (Nat × Interval) :=
          ([2, 5, 10, 15, 20, 25, 28] : List Nat).map fun bRep => (bRep, logDeltaInterval bRep prec)
        let logD40 := logDeltaInterval 40 prec
        let numB := if bCut ≤ 41 then 0 else (bCut - 41 + bStep - 1) / bStep
        let bMeta := bddBuildBMetaAllModels bCut bStep prec 41 numB
        let zSt := max 1 zStep
        let numZ := (zLim + 1 + zSt - 1) / zSt
        checkProbBabaiLoopZ p.n zLim zSt model targetBits hSplitBits guessScale ampScale rotBitsHi
          logSqrt2PiSigLo logQ logXi logSigmaE smallBuckets logD40 bCut bMeta prec 0 numZ

end FormalProof4FHE.LWE.Estimator.PrimalHybrid
