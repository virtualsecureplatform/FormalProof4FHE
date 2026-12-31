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
public import FormalProof4FHE.LWE.Estimator.PrimalHybrid
public import FormalProof4FHE.LWE.Estimator.Simulator

@[expose] public section

/-!
# Two-Step Mode LWE Estimator & Conservative Lower Bound (`ePrint 2024/067`, PKC 2024)

Pure `Std`-only implementation of Xia, Wang, Wang, Gu, and Wang
(*"A Refined Hardness Estimation of LWE in Two-step Mode"*, PKC 2024 / `ePrint 2024/067`):
1. **Two-Step Expected-Cost Estimator (`estimateTwoStep`, Alg. 2, Table 1)**:
   Combines progressive BKZ-`β` reduction with a final progressive high-dimensional sieve
   of dimension `d_svp > β`, tracking the exact `χ²`-distributed projection length of the
   Kannan embedding target vector `v = (e, ξ s, τ)`. Tightens NIST PQC & FHE primal
   estimates by 2–4.5 bits over BKZ-only / `leaky-LWE-Estimator`.
2. **Conservative Two-Step Lower-Bound Estimator (`estimateTwoStepLowerBound`, Alg. 4 & 5,
   Theorem 2, Table 2)**:
   Relies on strictly weaker assumptions than Core-SVP (Heuristics 5 & 6) and outputs:
   - Without `d4f`: +4.17 to +8.11 bits tighter (higher) lower bound than Core-SVP.
   - With `d4f`: exposes the -3.4 to -14.8 bit `d4f` gap overlooked by Core-SVP.

All formal proofs (Theorems 1 & 2, Eq. 4 telescoping, RHF monotonicity) live in
`FormalProof4FHE.LWE.Estimator.TwoStepTheory`.
-/

namespace FormalProof4FHE.LWE.Estimator.TwoStep

/-- Fast `Float` CDF of the chi-squared distribution `Pr[X ~ χ²_k : X ≤ x]` (`k ≥ 1, x ≥ 0`).
Uses exact Wilson–Hilferty cube-root normal transform `Z = ((x/k)^{1/3} - (1 - 2/(9k))) / √(2/(9k))`
for `k ≥ 20` (accurate to `< 5e-4` for all `k ≥ 20`, `< 1e-4` for `k ≥ 100`!) and exact
regularized lower incomplete gamma series for small `k < 20`. -/
def chiSqCdfFloat (k : Nat) (x : Float) : Float :=
  if k == 0 then 1.0
  else if x ≤ 0.0 then 0.0
  else if k ≥ 20 then
    let kf := Float.ofNat k
    let h := 2.0 / (9.0 * kf)
    let r := x / kf
    let cbrtR := Float.pow r (1.0 / 3.0)
    let z := (cbrtR - (1.0 - h)) / Float.sqrt h
    -- `Φ(z) = (1 + erf(z / √2)) / 2`
    let az := if z ≥ 0.0 then z else -z
    let e := PrimalHybrid.erfFloat (az / 1.4142135623730951)
    let p := if z ≥ 0.0 then 0.5 * (1.0 + e) else 0.5 * (1.0 - e)
    if p < 0.0 then 0.0 else if p > 1.0 then 1.0 else p
  else
    -- Regularized lower incomplete gamma `P(a, y)` (`a = k/2, y = x/2`):
    -- `P(a, y) = exp(a ln y - y - ln Γ(a)) * ∑_{n=0}^{60} y^n / (a (a+1) ... (a+n))`
    let a := Float.ofNat k / 2.0
    let y := x / 2.0
    if y > a + 30.0 * Float.sqrt a + 40.0 then 1.0
    else
      -- `ln Γ(k/2)` exact for `k < 20`
      let logGammaHalf : Float :=
        let rec go (j : Nat) (acc : Float) : Float :=
          if j ≥ k / 2 then acc
          else
            let arg := if k % 2 == 0 then Float.ofNat (j + 1) else Float.ofNat j + 0.5
            go (j + 1) (acc + Float.log arg)
        termination_by k / 2 - j
        if k % 2 == 0 then
          if k ≤ 2 then 0.0 else go 0 0.0 - Float.log (Float.ofNat (k / 2))
        else
          0.5 * Float.log flPi + go 0 0.0
      let rec series (n : Nat) (term sum : Float) : Float :=
        if n ≥ 80 then sum
        else if term ≤ sum * 1e-12 then sum
        else
          let nextTerm := term * y / (a + Float.ofNat (n + 1))
          series (n + 1) nextTerm (sum + nextTerm)
      termination_by 80 - n
      let s := series 0 (1.0 / a) (1.0 / a)
      let p := Float.exp (a * Float.log y - y - logGammaHalf) * s
      if p < 0.0 then 0.0 else if p > 1.0 then 1.0 else p

/-- Output of the `2024/067` Conservative Two-Step Lower Bound Estimator (`Alg. 4 & 5`, Theorem 2). -/
structure TwoStepLBResult where
  found : Bool
  ropLog2 : Interval
  betaOpt : Nat
  dSvp : Nat
  dOpt : Nat
  mOpt : Nat
  useD4f : Bool
  coreSvpSlope : Rat
  deriving Repr

/-- Single-tour RHF update `log(rhf(δ, β'))` in `Float` (`2024/067` §6.1 p. 23):
for `logDelta > logDelta(β')`, `log(rhf) = ((d - β') / (d - 1)) * logDelta + (1 / (2d)) * log(β' / (2πe))`;
otherwise `logDelta`. -/
def logRhfTourFloat (d : Nat) (logDelta : Float) (betaPrime : Nat) : Float :=
  let logDB := logDeltaFloat betaPrime
  if logDelta ≤ logDB || d ≤ 1 || betaPrime ≥ d then logDelta
  else
    let df := Float.ofNat d
    let dm1 := Float.ofNat (d - 1)
    let term1 := (Float.ofNat (d - betaPrime) / dm1) * logDelta
    let term2 :=
      if betaPrime < 49 then ratToFloat (Interval.ghConstant betaPrime) / df
      else 0.5 * Float.log (Float.ofNat betaPrime / flTwoPiE) / df
    let cand := term1 + term2
    if cand < logDB then logDB else if cand > logDelta then logDelta else cand

/-- Minimum final sieving dimension `md(δ, M)` in `Float` (`2024/067` §6.1 p. 23):
minimal `d_svp ∈ [2, d]` satisfying
`log M + (1/2) log(d_svp / d) ≤ logV / d + (1/2) log(d_svp / (2πe)) - (d (d - d_svp) / (d - 1)) log δ`.
Note `(1/2) log(d_svp)` cancels on both sides, giving an **exact O(1) closed form** for `d_svp`! -/
def minSieveDimFloat (d : Nat) (logDelta logVolPerD logM : Float) : Nat :=
  if d ≤ 2 || logDelta ≤ 0.0 then d
  else
    let df := Float.ofNat d
    let dm1 := Float.ofNat (d - 1)
    -- `log M - (1/2) log d ≤ logV / d - (1/2) log(2πe) - (d (d - d_svp) / (d - 1)) log δ`
    -- `⇔ d - d_svp ≤ ((logV / d - (1/2) log(2πe) - log M + (1/2) log d) * (d - 1)) / (d * log δ)`
    let rhs := logVolPerD - 0.5 * Float.log flTwoPiE - logM + 0.5 * Float.log df
    if rhs ≤ 0.0 then d
    else
      let maxDrop := (rhs * dm1) / (df * logDelta)
      let dropNat := if maxDrop ≤ 0.0 then 0 else maxDrop.floor.toUInt64.toNat
      let dSvp := if dropNat ≥ d - 2 then 2 else d - dropNat
      max 2 (min d dSvp)

/-- Exact Core-SVP slope `c` for a given `RedCostModel` across all 31 models (`0` for
superlinear polynomial-space enumeration models). -/
def coreSvpSlopeOf (model : RedCostModel) : Rat :=
  match model with
  | .ADPS16 .classical | .BDGL16 | .Kyber | .GJ21 | .MATZOV => 292 / 1000
  | .ADPS16 .quantum | .LaaMosPol14 => 265 / 1000
  | .ADPS16 .paranoid => 2075 / 10000
  | .ChaLoy21 | .ChaLoy21_d4f => 257 / 1000
  | .BCSS23 | .BCSS23_d4f => 2563 / 10000
  | .AGPS20_G => 2652 / 10000
  | .AGPS20_GE19 => 284 / 1000
  | .HK3Sieve => 3588 / 10000
  | .HK4Sieve => 3962 / 10000
  | .CL23_C3 => 3240 / 10000
  | .CL23_C4 => 3520 / 10000
  | .Q3Sieve => 2846 / 10000
  | .CL23_Q4_opt => 3120 / 10000
  | .CL23_Q4 => 3276 / 10000
  | .GDD26 => 4130 / 10000
  | .BGJ15_Stream | .Jaq24_3D => 2925 / 10000
  | .G6K | .SubSieve => 2920 / 10000
  | .Jaq24_2D => 3113 / 10000
  | .Duc22 => 2961 / 10000
  | .CheNgu12 | .ABFKSW20 | .ABLR21 | .QEnum _ => model.unboundedSlopeLower

/-- Whether a `RedCostModel` incorporates Ducas's dimension-for-free `d4f(β)` in its sieve cost. -/
def modelUsesD4f : RedCostModel → Bool
  | .Kyber | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .SubSieve
  | .Jaq24_3D | .Jaq24_2D | .Duc22 | .ChaLoy21_d4f | .BCSS23_d4f
  | .AGPS20_G | .AGPS20_GE19 => true
  | _ => false

/-- Certified `Rat` `Interval` enclosure of the Two-Step final sieve `log₂` cost at dimension `dim`:
- `useD4f = false`: `c · dim`
- `useD4f = true, model ≠ .SubSieve`: `c · max(0, dim - d4f(dim))`
- `useD4f = true, model == .SubSieve`: `c · max(0, dim - d4f(dim) - 12)` (upper-bounding
  `subSieveExtraLift dim = min 12 (dim / 16) ≤ 12` while preserving monotonicity for `dim ≥ 24`). -/
def twoStepSieveCostInterval (model : RedCostModel) (useD4f : Bool) (dim : Nat)
    (prec : Nat := 16) : Interval :=
  let slopeQ := coreSvpSlopeOf model
  let eff :=
    if useD4f then
      if dim < 24 then ⟨0, (dim : Rat)⟩
      else
        let extraQ : Rat := if model == .SubSieve then 12 else 0
        let sub := Interval.sub (Interval.ofNat dim)
          (Interval.add (RedCostModel.d4fInterval dim prec) (Interval.point extraQ))
        ⟨max 0 sub.lo, max 0 sub.hi⟩
    else Interval.ofNat dim
  Interval.scaleNonneg slopeQ eff

/-- **Conservative Two-Step Lower-Bound Estimator (`ePrint 2024/067`, Alg. 4 & 5, Theorem 2)**:
Computes the tightest conservative lower bound over optimal sample count `m ∈ [1, m_max]`:
- `useD4f = false`: beats Core-SVP by +4.17 to +8.11 bits on NIST PQC standards (Table 2 `LBE`).
- `useD4f = true`: accounts for Ducas' dimension-for-free `d4f(β)` (Table 2 `LBE (d4f)`).
Uses fast `Float` search over `(m, β, β')` and certifies the final `T_sieve(d_svp)` in exact
`Rat` `Interval` arithmetic at full `prec`! -/
def estimateTwoStepLowerBound (rawParams : LWEParams) (useD4f : Bool := false)
    (model : RedCostModel := .ADPS16 .classical) (prec : Nat := defaultPrec) : TwoStepLBResult :=
  let p := rawParams.normalize prec
  let slopeQ : Rat := coreSvpSlopeOf model
  let empty : TwoStepLBResult :=
    { found := false, ropLog2 := Interval.point 0, betaOpt := 0, dSvp := 0, dOpt := 0, mOpt := 0,
      useD4f, coreSvpSlope := slopeQ }
  let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
  let xi := p.xiInterval prec
  if sigmaE.lo ≤ 0 || xi.lo ≤ 0 || p.q < 2 || slopeQ ≤ 0 then empty
  else
    let cF := ratToFloat slopeQ
    let logQF := natLogFloat p.q
    let logXiF := Float.log (ratToFloat xi.mid)
    let logSigmaEF := Float.log (ratToFloat sigmaE.mid)
    let sieveCostF (dim : Nat) : Float :=
      let eff := if useD4f then Float.ofNat dim - d4fFloat dim else Float.ofNat dim
      cF * (if eff < 0.0 then 0.0 else eff)
    let bkzCostF (d b : Nat) : Float :=
      flLog2 (Float.ofNat (max 1 (d - b + 1))) + sieveCostF b
    -- Evaluate Alg. 4 for a fixed sample count `m` (`d = m + n + 1`)
    let evalAtM (m : Nat) : Option (Nat × Nat × Nat × Float) :=
      let d := m + p.n + 1
      let logV := Float.ofNat m * logQF + Float.ofNat p.n * logXiF + logSigmaEF
      let logVolPerD := logV / Float.ofNat d
      -- Target norm `M = σ_e * √d` (Bai-Galbraith balanced Kannan embedding `(e, ξ s, σ_e)`)
      let logM := logSigmaEF + 0.5 * Float.log (Float.ofNat d)
      let maxB := min (d - 1) maxBetaGlobal
      -- Check if `β` satisfies the Alg. 4 stopping condition
      let checkBeta (beta : Nat) : Option (Nat × Float) :=
        let logDB := logDeltaFloat beta
        let dSvp := minSieveDimFloat d logDB logVolPerD logM
        if dSvp ≥ d then none
        else
          let tSvp := sieveCostF dSvp
          -- Check `∀ β' ∈ [β + 1, min(dSvp, maxB)]`, `tSvp ≤ T_BKZ(β') + T_sieve(md(rhf(δ(β), β')))`
          let hiBp := min dSvp maxB
          let rec scanBp (bp : Nat) : Bool :=
            if bp > hiBp then true
            else
              let logD' := logRhfTourFloat d logDB bp
              let dSvp' := minSieveDimFloat d logD' logVolPerD logM
              let rhs := log2AddFloat (bkzCostF d bp) (sieveCostF dSvp')
              if tSvp > rhs + 1e-9 then false
              else scanBp (bp + 1)
          termination_by hiBp + 1 - bp
          if scanBp (beta + 1) then some (dSvp, tSvp) else none
      -- Binary search for minimal `β ∈ [40, maxB]` satisfying `checkBeta`!
      let rec bsearch (lo hi : Nat) (best : Option (Nat × Nat × Float)) : Option (Nat × Nat × Float) :=
        if lo > hi then best
        else
          let mid := (lo + hi) / 2
          match checkBeta mid with
          | some (dSvp, cost) =>
            if mid ≤ lo then some (mid, dSvp, cost)
            else bsearch lo (mid - 1) (some (mid, dSvp, cost))
          | none => bsearch (mid + 1) hi best
      termination_by hi + 1 - lo
      (bsearch 40 maxB none).map fun (b, ds, cost) => (b, ds, d, cost)
    -- Search optimal `m ∈ [1, mMax]`
    let mMax := match p.m with
      | some mLim => mLim
      | none =>
        let usvp := PrimalUSVP.estimate p (.ADPS16 .classical) none prec
        if usvp.found then max (2 * p.n) (usvp.d - p.n + 256) else 3 * p.n
    let stepM := max 1 (mMax / 32)
    let rec coarseM (m : Nat) (best : Option (Nat × Nat × Nat × Nat × Float)) :
        Option (Nat × Nat × Nat × Nat × Float) :=
      if m > mMax then best
      else
        let nextBest := match evalAtM m with
          | none => best
          | some (b, ds, d, cost) =>
            match best with
            | none => some (m, b, ds, d, cost)
            | some (_, _, _, _, bc) => if cost < bc then some (m, b, ds, d, cost) else best
        coarseM (m + max 1 stepM) nextBest
    termination_by mMax + 1 - m
    match coarseM (max 1 stepM) none with
    | none => empty
    | some cBest@(cM, _, _, _, _) =>
      let loM := if cM > stepM then cM - stepM else 1
      let hiM := min mMax (cM + stepM)
      let fineStep := max 1 (stepM / 8)
      let rec fineM (m : Nat) (best : (Nat × Nat × Nat × Nat × Float)) :
          (Nat × Nat × Nat × Nat × Float) :=
        if m > hiM then best
        else
          let nextBest := match evalAtM m with
            | none => best
            | some (b, ds, d, cost) => if cost < best.2.2.2.2 then (m, b, ds, d, cost) else best
          fineM (m + max 1 fineStep) nextBest
      termination_by hiM + 1 - m
      let (wM, wB, wDs, wD, _) := fineM loM cBest
      -- Certify final `T_sieve(wDs)` in exact `Rat` `Interval` arithmetic at full `prec`!
      let effDim : Interval :=
        if useD4f then
          let d4fI := RedCostModel.d4fInterval wDs prec
          let sub := Interval.sub (Interval.ofNat wDs) d4fI
          ⟨max 0 sub.lo, max 0 sub.hi⟩
        else Interval.ofNat wDs
      let ropLog2 := Interval.scaleNonneg slopeQ effDim
      { found := true, ropLog2, betaOpt := wB, dSvp := wDs, dOpt := wD, mOpt := wM,
        useD4f, coreSvpSlope := slopeQ }

/-- Output of the `2024/067` + `2022/1343` Two-Step Mode Concrete Estimator (`Alg. 2` / `Alg. 6`). -/
structure TwoStepResult where
  found : Bool
  ropLog2 : Interval
  redLog2 : Interval
  sieveLog2 : Interval
  memLog2 : Interval
  betaStop : Nat
  dSvpExp : Nat
  dOpt : Nat
  mOpt : Nat
  successProb : Interval
  jumpOpt : Nat := 1
  deriving Repr

/-- Suffix sum `∑_{j=pf.size - k}^{pf.size - 1} pf[j]` of a simulated log-norm profile. -/
def suffixSumFloat (pf : Array Float) (k : Nat) : Float :=
  let start := if k ≤ pf.size then pf.size - k else 0
  let rec go (j : Nat) (acc : Float) : Float :=
    if j ≥ pf.size then acc else go (j + 1) (acc + pf[j]!)
  termination_by pf.size - j
  go start 0.0

/-- Scan final progressive sieve dimensions `k ∈ [b, maxSvp]` on a simulated log-GS profile `pf`
(`ePrint 2022/1343`, Algorithm 6 Eq. 17). Lifted to top level to keep equation compilation shallow. -/
def scanPnjSvpFloat (model : RedCostModel) (pf : Array Float) (logSigmaEF gCum nextPTot remProb : Float)
    (b maxSvp : Nat) : (Float × Bool × Nat × Float) :=
  let rec go (k : Nat) (pPrev g2Log2 : Float) (hasG2 : Bool) (kLast : Nat) (pFinal : Float) :
      (Float × Bool × Nat × Float) :=
    if k > maxSvp then (g2Log2, hasG2, kLast, pFinal)
    else
      let lpv := suffixSumFloat pf k
      let logGHk := PrimalHybrid.logGHFloat k lpv
      let xSvp := Float.exp (2.0 * (logGHk - logSigmaEF))
      let pCur := chiSqCdfFloat k xSvp
      let dp := if pCur > pPrev then pCur - pPrev else 0.0
      let totHere := nextPTot + remProb * pCur
      let (nG2, nHasG2) :=
        if dp * remProb ≤ 1e-30 then (g2Log2, hasG2)
        else
          let costK := log2AddFloat gCum (model.log2SingleProgSieveFloat k)
          let term := flLog2 (dp * remProb) + costK
          if !hasG2 then (term, true) else (log2AddFloat g2Log2 term, true)
      if totHere ≥ 0.999 then (nG2, nHasG2, k, totHere)
      else go (k + 1) (if pCur > pPrev then pCur else pPrev) nG2 nHasG2 k totHere
  termination_by maxSvp + 1 - k
  go b 0.0 0.0 false b nextPTot

/-- Evaluate progressive PnJBKZ-`(β, J)` two-step sweep for a fixed jump `jump ≥ 1` and
progressive blocksize stride `stepB ≥ 1` (`ePrint 2022/1343`, Alg. 5 & 6 + PSSearch stride).
Returns `some (betaStop, jump, dSvp, normCostLog2, gCumLog2, sieveLog2, pFinal)`. -/
def evalPnjBkzJumpSweep (model : RedCostModel) (preProf blocksF tailsF : Array Float)
    (d loBeta hiBeta jump stepB : Nat) (logSigmaEF : Float) :
    Option (Nat × Nat × Nat × Float × Float × Float × Float) :=
  let rec sweep (b : Nat) (curProf : Array Float) (pTot gCum g1Log2 : Float) (hasGCum hasG1 : Bool)
      (best : Option (Nat × Nat × Nat × Float × Float × Float × Float)) :
      Option (Nat × Nat × Nat × Float × Float × Float × Float) :=
    if b > hiBeta then best
    else if pTot ≥ 0.999 then best
    else
      -- Heuristic 2 (`2022/1343` §5.2) + Strategies 5 & 6 (`WWW23` ASIA CCS '23 §3.2):
      -- clamp active jump to `d4f_slope(s)` and compute effective simulation blocksize `simBeta ≤ b`
      let effJ := min jump (Simulator.d4fSlopeMaxJumpFloat curProf b)
      let simBeta := Simulator.www23EffectiveBlocksizeFloat curProf b effJ
      let nextProf := Simulator.pnjBkzTourFloat curProf simBeta effJ blocksF tailsF
      let tourCost := model.log2PnjTourFloat b d effJ
      let nextGCum := if !hasGCum then tourCost else log2AddFloat gCum tourCost
      -- Evaluate recovery probability on the ACTUAL effective Pump block `B_{π[d - simBeta : d)}`!
      let logBStar := if d - simBeta < nextProf.size then nextProf[d - simBeta]! else 0.0
      let xBkz := Float.exp (2.0 * (logBStar - logSigmaEF))
      let pBkz := chiSqCdfFloat simBeta xBkz
      let w1 := (1.0 - pTot) * pBkz
      let (nextG1, nextHasG1) :=
        if w1 ≤ 1e-30 then (g1Log2, hasG1)
        else
          let term := flLog2 w1 + nextGCum
          if !hasG1 then (term, true) else (log2AddFloat g1Log2 term, true)
      let nextPTot := pTot + w1
      let remProb := 1.0 - nextPTot
      let maxSvp := min d (simBeta + 120)
      let (g2Log2, hasG2, kUsed, pFinal) :=
        scanPnjSvpFloat model nextProf logSigmaEF nextGCum nextPTot remProb simBeta maxSvp
      let nextBest :=
        if pFinal < 0.90 || (!nextHasG1 && !hasG2) then best
        else
          let totLog2 :=
            if nextHasG1 && hasG2 then log2AddFloat nextG1 g2Log2
            else if nextHasG1 then nextG1 else g2Log2
          let normCost := totLog2 - flLog2 pFinal
          let sievePart := model.log2SingleProgSieveFloat kUsed
          match best with
          | none => some (b, effJ, kUsed, normCost, nextGCum, sievePart, pFinal)
          | some (_, _, _, bc, _, _, _) =>
            if normCost < bc then some (b, effJ, kUsed, normCost, nextGCum, sievePart, pFinal) else best
      sweep (b + max 1 stepB) nextProf nextPTot nextGCum nextG1 true nextHasG1 nextBest
  termination_by hiBeta + 1 - b
  sweep loBeta preProf 0.0 0.0 0.0 false false none

/-- Pareto frontier state for `2022/1343` Algorithm 3 (`PSSearch` / `PRSSearch`) over
variable `(β_i, J_i)` progressive PnJBKZ reduction strategies. -/
structure PnjFrontierState where
  prof : Array Float
  slope : Float
  pTot : Float
  gCum : Float
  g1Log2 : Float
  hasGCum : Bool
  hasG1 : Bool
  lastJ : Nat
  deriving Inhabited

/-- Insert a candidate state into a Pareto frontier (`2022/1343`, Rule 1):
1. Discard `cand` if an existing state `s` has `s.gCum ≤ cand.gCum` and `s.slope ≥ cand.slope`
   (lower/equal reduction cost AND better/flatter basis quality).
2. Otherwise remove all existing states dominated by `cand` and insert `cand` (keeping at most
   `maxStates` states evenly spanning the Pareto frontier). -/
def paretoInsertState (frontier : Array PnjFrontierState) (cand : PnjFrontierState)
    (maxStates : Nat := 4) : Array PnjFrontierState :=
  let dominated := frontier.any fun s =>
    s.hasGCum && cand.hasGCum && s.gCum ≤ cand.gCum + 1e-6 && s.slope ≥ cand.slope - 1e-7
  if dominated then frontier
  else
    let kept := frontier.filter fun s =>
      !(cand.hasGCum && s.hasGCum && cand.gCum ≤ s.gCum + 1e-6 && cand.slope ≥ s.slope - 1e-7)
    let added := kept.push cand
    if added.size ≤ maxStates then added
    else
      -- Keep the highest-quality (largest slope), lowest-cost (smallest gCum), and best middle states
      let sorted := added.qsort fun a b => a.gCum < b.gCum
      let n := sorted.size
      if maxStates ≤ 2 then #[sorted[0]!, sorted[n - 1]!]
      else
        let mid1 := sorted[n / 3]!
        let mid2 := sorted[(2 * n) / 3]!
        #[sorted[0]!, mid1, mid2, sorted[n - 1]!]

/-- Single-step PnJBKZ transition from frontier state `st` at blocksize `b` with jump `jump`,
returning the updated state plus the optimal terminal SVP cost evaluation `(normCost, kUsed, pFinal, sievePart)`. -/
def stepPnjFrontierState (model : RedCostModel) (blocksF tailsF : Array Float)
    (d b jump : Nat) (logSigmaEF : Float) (st : PnjFrontierState) :
    (PnjFrontierState × Option (Float × Nat × Float × Float)) :=
  let effJ := min jump (Simulator.d4fSlopeMaxJumpFloat st.prof b)
  let simBeta := Simulator.www23EffectiveBlocksizeFloat st.prof b effJ
  let nextProf := Simulator.pnjBkzTourFloat st.prof simBeta effJ blocksF tailsF
  let nextSlope := Simulator.profileSlopeFloat nextProf
  let tourCost := model.log2PnjTourFloat b d effJ
  let nextGCum := if !st.hasGCum then tourCost else log2AddFloat st.gCum tourCost
  let logBStar := if d - simBeta < nextProf.size then nextProf[d - simBeta]! else 0.0
  let xBkz := Float.exp (2.0 * (logBStar - logSigmaEF))
  let pBkz := chiSqCdfFloat simBeta xBkz
  let w1 := (1.0 - st.pTot) * pBkz
  let (nextG1, nextHasG1) :=
    if w1 ≤ 1e-30 then (st.g1Log2, st.hasG1)
    else
      let term := flLog2 w1 + nextGCum
      if !st.hasG1 then (term, true) else (log2AddFloat st.g1Log2 term, true)
  let nextPTot := st.pTot + w1
  let remProb := 1.0 - nextPTot
  let maxSvp := min d (simBeta + 120)
  let (g2Log2, hasG2, kUsed, pFinal) :=
    scanPnjSvpFloat model nextProf logSigmaEF nextGCum nextPTot remProb simBeta maxSvp
  let nextSt : PnjFrontierState :=
    { prof := nextProf, slope := nextSlope, pTot := nextPTot, gCum := nextGCum,
      g1Log2 := nextG1, hasGCum := true, hasG1 := nextHasG1, lastJ := effJ }
  let evalOpt :=
    if pFinal < 0.90 || (!nextHasG1 && !hasG2) then none
    else
      let totLog2 :=
        if nextHasG1 && hasG2 then log2AddFloat nextG1 g2Log2
        else if nextHasG1 then nextG1 else g2Log2
      let normCost := totLog2 - flLog2 pFinal
      let sievePart := model.log2SingleProgSieveFloat kUsed
      some (normCost, kUsed, pFinal, sievePart)
  (nextSt, evalOpt)

/-- **DP Pareto-Pruned `PSSearch` (`ePrint 2022/1343`, Algorithm 3 & Rule 1)** for a fixed
embedding dimension `d = m + n + 1`: maintains a Pareto frontier over variable `(β_i, J_i)`
progressive schedules (`β_i` skipping allowed, `J_i` allowed to vary across tours!) and returns
the minimum-cost `(betaStop, lastJump, dSvp, normCostLog2, gCumLog2, sieveLog2, pFinal)`. -/
def runPnjPSSearchDP (model : RedCostModel) (preProf blocksF tailsF : Array Float)
    (d loBeta hiBeta jumpReq : Nat) (logSigmaEF : Float) :
    Option (Nat × Nat × Nat × Float × Float × Float × Float) :=
  let initSt : PnjFrontierState :=
    { prof := preProf, slope := Simulator.profileSlopeFloat preProf, pTot := 0.0,
      gCum := 0.0, g1Log2 := 0.0, hasGCum := false, hasG1 := false, lastJ := 1 }
  let candJumps : List Nat :=
    if jumpReq > 0 then [jumpReq]
    else [1, 4, 8, 9]
  let bStep : Nat := if jumpReq == 1 then 1 else 2
  let rec loopB (b : Nat) (frontier : Array PnjFrontierState)
      (best : Option (Nat × Nat × Nat × Float × Float × Float × Float)) :
      Option (Nat × Nat × Nat × Float × Float × Float × Float) :=
    if b > hiBeta then best
    else if frontier.isEmpty then best
    else
      -- Carry existing frontier states forward (allowing arbitrary blocksize skips `Δβ = 2, 4, 6, ...`)
      let (nextFrontier, nextBest) := frontier.foldl (fun (accF, accB) st =>
        if st.pTot ≥ 0.999 then (accF, accB)
        else
          -- Retain skip state when `jumpReq == 0` so DP natively explores variable blocksize strides!
          let accF0 := if jumpReq == 0 then paretoInsertState accF st 4 else accF
          candJumps.foldl (fun (fCur, bCur) j =>
            let (nSt, evalOpt) := stepPnjFrontierState model blocksF tailsF d b j logSigmaEF st
            -- Budget pruning (`2022/1343` Thm. 1): drop branches whose reduction cost alone exceeds current best
            let overBudget := match bCur with
              | none => false
              | some (_, _, _, bestCost, _, _, _) => nSt.gCum > bestCost + 0.5
            let fNext := if overBudget then fCur else paretoInsertState fCur nSt 4
            let bNext := match evalOpt with
              | none => bCur
              | some (normCost, kUsed, pFinal, sievePart) =>
                match bCur with
                | none => some (b, nSt.lastJ, kUsed, normCost, nSt.gCum, sievePart, pFinal)
                | some (_, _, _, bc, _, _, _) =>
                  if normCost < bc then some (b, nSt.lastJ, kUsed, normCost, nSt.gCum, sievePart, pFinal) else bCur
            (fNext, bNext)
          ) (accF0, accB)
      ) (#[], best)
      loopB (b + max 1 bStep) nextFrontier nextBest
  termination_by hiBeta + 1 - b
  loopB loBeta #[initSt] none

/-- **Progressive PnJBKZ Two-Step Mode LWE Estimator (`ePrint 2022/1343`, Alg. 3, 5 & 6, Table 2)**:
Combines joint sample-count `m` optimization with Pareto-pruned DP `PSSearch` over variable
`(β_i, J_i)` progressive PnJBKZ schedules (subject to Heuristic 2 `J ≤ d4f_slope(s)` and
`WWW23` Strategies 5–6), plus exact single-progressive-sieve cost `pgate(d_svp - d4f(d_svp))`.
When `jumpReq > 0`, pins jump to `jumpReq`. -/
def estimateTwoStepPnjBkz (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (jumpReq : Nat := 0) (prec : Nat := defaultPrec) : TwoStepResult :=
  let p := rawParams.normalize prec
  let empty : TwoStepResult :=
    { found := false, ropLog2 := Interval.point 0, redLog2 := Interval.point 0,
      sieveLog2 := Interval.point 0, memLog2 := Interval.point 0, betaStop := 0,
      dSvpExp := 0, dOpt := 0, mOpt := 0, successProb := Interval.point 0, jumpOpt := 1 }
  let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
  let xi := p.xiInterval prec
  if sigmaE.lo ≤ 0 || xi.lo ≤ 0 || p.q < 2 then empty
  else
    let usvp := PrimalUSVP.estimate p model none prec
    let sigmaEF := ratToFloat sigmaE.mid
    let logSigmaEF := Float.log sigmaEF
    let dBase : Nat :=
      if usvp.found then usvp.d
      else match p.m with | some mLim => mLim + p.n + 1 | none => 2 * p.n + 1
    let mBase := if dBase > p.n + 1 then dBase - p.n - 1 else 1
    let mMax := match p.m with | some mLim => mLim | none => mBase + 96
    let mMin := max 1 (min mBase (p.n / 4))
    -- Joint `m` candidates around `mBase` (when `jumpReq == 0`, optimize `m` jointly with `(β_i, J_i)`)
    let rawMCands : List Nat :=
      if jumpReq == 1 then [min mMax mBase]
      else
        let c1 := if mBase > 64 then max mMin (mBase - 64) else mMin
        let c2 := if mBase > 32 then max mMin (mBase - 32) else mMin
        let c3 := min mMax mBase
        let c4 := min mMax (mBase + 32)
        [c1, c2, c3, c4].eraseDups
    let maxD := rawMCands.foldl (fun acc mU => max acc (mU + p.n + 1)) (mBase + p.n + 1)
    let simPrec := min prec 16
    let hiBetaMax := min (if usvp.found then usvp.beta + 40 else min maxD maxBetaGlobal) (min (maxD - 1) maxBetaGlobal)
    let loBeta := if usvp.found && usvp.beta > 80 then usvp.beta - 60 else 40
    let blocksF := (Simulator.cn11BlockOffsetsTable hiBetaMax simPrec).map fun x => ratToFloat x.mid
    let tailsF := (Simulator.cn11TailOffsets (min 45 hiBetaMax) simPrec).map fun x => ratToFloat x.mid
    let preBeta := max 40 (loBeta - 1)
    let bestOpt := rawMCands.foldl (fun accM mU =>
      let d := mU + p.n + 1
      let hiBeta := min hiBetaMax (d - 1)
      if loBeta ≥ hiBeta then accM
      else
        let initProfF := (Simulator.qaryInitialLogProfile d p.n p.q xi (some sigmaE) simPrec).map fun x => ratToFloat x.mid
        let rec preReduce (cur : Array Float) : Nat → Array Float
          | 0 => cur
          | rem + 1 => preReduce (Simulator.pnjBkzTourFloat cur preBeta 1 blocksF tailsF) rem
        let preProf := preReduce initProfF 8
        -- Compare DP `PSSearch` (variable `(β_i, J_i)`) AND uniform-stride sweeps (guaranteed ≤ either!)
        let dpRes := runPnjPSSearchDP model preProf blocksF tailsF d loBeta hiBeta jumpReq logSigmaEF
        let candJumps : List Nat :=
          if jumpReq > 0 then [jumpReq]
          else [1, 4, 8, 9]
        let candStrides : List Nat :=
          if jumpReq == 1 then [1]
          else [1, 2, 4, 6]
        let sweepRes := candStrides.foldl (fun acc0 st =>
          candJumps.foldl (fun acc j =>
            match evalPnjBkzJumpSweep model preProf blocksF tailsF d loBeta hiBeta j st logSigmaEF with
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
      -- Certify winning `(wB, wJ, wK, wD)` costs in exact `Rat` `Interval` arithmetic!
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

/-- Run `tours` CN11 (`jump = 1`) tours in `Float` starting from profile `cur`. -/
def runCn11ToursFloat (blocksF tailsF : Array Float) (b : Nat) (cur : Array Float) : Nat → Array Float
  | 0 => cur
  | rem + 1 => runCn11ToursFloat blocksF tailsF b (Simulator.pnjBkzTourFloat cur b 1 blocksF tailsF) rem

/-- **Two-Step Mode LWE Estimator (`ePrint 2024/067`, Alg. 2 & `ePrint 2022/1343`, Alg. 5–6)**:
Combines progressive BKZ / PnJBKZ up to stopping blocksize `β_stop` with a final progressive sieve
over dimensions `d_svp ∈ [β_stop, d]`, evaluating exact `χ²`-tail probabilities
`P(β) = Pr[χ²_β ≤ (‖b_{d-β}*‖ / σ_e)²]` and `P(d_svp) = Pr[χ²_{d_svp} ≤ (GH(B_{π[d-d_svp:d]}) / σ_e)²]`.
Supports selectable basis-profile simulator (`GSA`, `CN11`, `ZGSA`, `PnJBKZ`)! -/
def estimateTwoStep (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (sim : SimulatorKind := .gsa) (prec : Nat := defaultPrec) : TwoStepResult :=
  match sim with
  | .pnjBkz jumpReq => estimateTwoStepPnjBkz rawParams model jumpReq prec
  | _ =>
  let p := rawParams.normalize prec
  let empty : TwoStepResult :=
    { found := false, ropLog2 := Interval.point 0, redLog2 := Interval.point 0,
      sieveLog2 := Interval.point 0, memLog2 := Interval.point 0, betaStop := 0,
      dSvpExp := 0, dOpt := 0, mOpt := 0, successProb := Interval.point 0 }
  let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
  let xi := p.xiInterval prec
  if sigmaE.lo ≤ 0 || xi.lo ≤ 0 || p.q < 2 then empty
  else
    let usvp := PrimalUSVP.estimate p model none prec
    let sigmaEF := ratToFloat sigmaE.mid
    let logSigmaEF := Float.log sigmaEF
    let logQF := natLogFloat p.q
    let logXiF := Float.log (ratToFloat xi.mid)
    -- Choose embedding dimension `d = m + n + 1` near uSVP's optimal `d`
    let dBase : Nat :=
      if usvp.found then usvp.d
      else match p.m with | some mLim => mLim + p.n + 1 | none => 2 * p.n + 1
    let mBase := if dBase > p.n + 1 then dBase - p.n - 1 else 1
    let d := mBase + p.n + 1
    let logV := Float.ofNat mBase * logQF + Float.ofNat p.n * logXiF + logSigmaEF
    let logVolPerD := logV / Float.ofNat d
    let df := Float.ofNat d
    let simPrec := min prec 16
    let sieveGateF (k : Nat) : Float := model.log2CostFloat k k
    let bkzTourF (b : Nat) : Float := model.log2CostFloat b d
    let hiBeta := min (if usvp.found then usvp.beta + 40 else min d maxBetaGlobal) (min (d - 1) maxBetaGlobal)
    let loBeta := if usvp.found && usvp.beta > 80 then usvp.beta - 60 else 40
    -- Precompute CN11 tables once in `Float` if `sim == .cn11` (Search-Then-Certify: ~100× faster!)
    let cn11BlocksF := if sim == .cn11 then (Simulator.cn11BlockOffsetsTable hiBeta simPrec).map fun x => ratToFloat x.mid else #[]
    let cn11TailsF := if sim == .cn11 then (Simulator.cn11TailOffsets (min 45 hiBeta) simPrec).map fun x => ratToFloat x.mid else #[]
    let cn11InitF := if sim == .cn11 then (Simulator.qaryInitialLogProfile d p.n p.q xi (some sigmaE) simPrec).map fun x => ratToFloat x.mid else #[]
    -- Compute progressive BKZ survival and cumulative cost across `b = loBeta .. hiBeta`
    -- For each stopping `beta`, evaluate the final progressive sieve `d_svp ∈ [beta, min d (beta + 100)]`!
    let rec sweepBeta (b : Nat) (pTot : Float) (g1Log2 : Float) (hasG1 : Bool)
        (best : Option (Nat × Nat × Float × Float × Float × Float)) :
        Option (Nat × Nat × Float × Float × Float × Float) :=
      if b > hiBeta then best
      else if pTot ≥ 0.999 then best
      else
        let logD := logDeltaFloat b
        -- Extract simulated profile suffix sums if `sim ≠ .gsa`
        let profOpt : Option (Array Float) :=
          match sim with
          | .gsa => none
          | .cn11 =>
            some (runCn11ToursFloat cn11BlocksF cn11TailsF b cn11InitF 8)
          | .cn11Nq =>
            let pr := Simulator.cn11NqProfile d p.n p.q b xi (some sigmaE) simPrec 8 false
            some (pr.map fun x => ratToFloat x.mid)
          | .zgsa =>
            let pr := Simulator.zgsaProfile d p.n p.q b xi (some sigmaE) simPrec
            some (pr.map fun x => ratToFloat x.mid)
          | .lgsa =>
            let pr := Simulator.lgsaProfile d p.n p.q b xi (some sigmaE) simPrec
            some (pr.map fun x => ratToFloat x.mid)
          | .liNguyen =>
            let pr := Simulator.liNguyenProfile d p.n p.q b xi (some sigmaE) simPrec
            some (pr.map fun x => ratToFloat x.mid)
          | .sdbkz =>
            let pr := Simulator.sdbkzProfile d p.n p.q b xi (some sigmaE) simPrec
            some (pr.map fun x => ratToFloat x.mid)
          | .bsw18 =>
            let pr := Simulator.bsw18Profile d p.n p.q b xi (some sigmaE) 16 4 false simPrec
            some (pr.map fun x => ratToFloat x.mid)
          | .pnjBkz _ => none
        let logBStar : Float :=
          match profOpt with
          | none => (2.0 * Float.ofNat b - df - 1.0) * logD + logVolPerD
          | some pf => if d - b < pf.size then pf[d - b]! else (2.0 * Float.ofNat b - df - 1.0) * logD + logVolPerD
        let xBkz := Float.exp (2.0 * (logBStar - logSigmaEF))
        let pBkz := chiSqCdfFloat b xBkz
        let gCum := bkzTourF b
        let w1 := (1.0 - pTot) * pBkz
        let (nextG1, nextHasG1) :=
          if w1 ≤ 1e-30 then (g1Log2, hasG1)
          else
            let term := flLog2 w1 + gCum
            if !hasG1 then (term, true) else (log2AddFloat g1Log2 term, true)
        let nextPTot := pTot + w1
        let remProb := 1.0 - nextPTot
        -- Suffix log-volume sum for `profOpt` when `sim ≠ .gsa`
        let sufVol (k : Nat) : Float :=
          match profOpt with
          | none => Float.ofNat k * logVolPerD - Float.ofNat k * Float.ofNat (d - k) * logD
          | some pf => suffixSumFloat pf k
        -- Final progressive sieve starting from `b` up to `min d (b + 100)`
        let maxSvp := min d (b + 100)
        let rec scanSvp (k : Nat) (pPrev : Float) (g2Log2 : Float) (hasG2 : Bool)
            (kLast : Nat) (pFinal : Float) : (Float × Bool × Nat × Float) :=
          if k > maxSvp then (g2Log2, hasG2, kLast, pFinal)
          else
            let lpv := sufVol k
            let logGHk := PrimalHybrid.logGHFloat k lpv
            let xSvp := Float.exp (2.0 * (logGHk - logSigmaEF))
            let pCur := chiSqCdfFloat k xSvp
            let dp := if pCur > pPrev then pCur - pPrev else 0.0
            let totHere := nextPTot + remProb * pCur
            let (nG2, nHasG2) :=
              if dp * remProb ≤ 1e-30 then (g2Log2, hasG2)
              else
                let costK := log2AddFloat gCum (sieveGateF k)
                let term := flLog2 (dp * remProb) + costK
                if !hasG2 then (term, true) else (log2AddFloat g2Log2 term, true)
            if totHere ≥ 0.999 then (nG2, nHasG2, k, totHere)
            else scanSvp (k + 1) (if pCur > pPrev then pCur else pPrev) nG2 nHasG2 k totHere
        termination_by maxSvp + 1 - k
        let (g2Log2, hasG2, kUsed, pFinal) := scanSvp b 0.0 0.0 false b nextPTot
        let nextBest :=
          if pFinal < 0.90 || (!nextHasG1 && !hasG2) then best
          else
            let totLog2 :=
              if nextHasG1 && hasG2 then log2AddFloat nextG1 g2Log2
              else if nextHasG1 then nextG1 else g2Log2
            -- Normalize by `pFinal` (`E[cost] / pFinal`)
            let normCost := totLog2 - flLog2 pFinal
            let sievePart := sieveGateF kUsed
            match best with
            | none => some (b, kUsed, normCost, gCum, sievePart, pFinal)
            | some (_, _, bc, _, _, _) =>
              if normCost < bc then some (b, kUsed, normCost, gCum, sievePart, pFinal) else best
        sweepBeta (b + 1) nextPTot nextG1 nextHasG1 nextBest
    termination_by hiBeta + 1 - b
    match sweepBeta loBeta 0.0 0.0 false none with
    | none => empty
    | some (wB, wK, wTot, _, _, wProb) =>
      -- Certify the winning `(wB, wK)` BKZ & sieve costs in exact `Rat` `Interval` arithmetic!
      let bkzI := model.log2Cost wB d prec
      let svpI := model.log2Cost wK wK prec
      let memI := Interval.point ((2075 / 10000 : Rat) * ((max wB wK : Nat) : Rat))
      -- `wTot` is the `χ²`-weighted expected cost across `b ≤ wB` and `k ≤ wK`, bounded above by `log2Add bkzI svpI`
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
      , successProb := Interval.point pRat }

/-! ### Kernel-Checkable Two-Step Lower-Bound Certificate (`decide +kernel` compatible) -/

/-- Certified `Rat` `Interval` minimum sieve dimension `md(δ)` lower bound for `2024/067`
Algorithm 4, completely `Float`-free and reducible inside Lean's kernel via `decide +kernel`. -/
def minSieveDimCertLower (d : Nat) (logDelta logVolPerD logM : Interval) (prec : Nat := 16) : Nat :=
  if d ≤ 2 || logDelta.lo ≤ 0 then 2
  else
    let log2PiE := Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec) (Interval.point 1)
    let rhs := Interval.add
      (Interval.sub (Interval.sub logVolPerD (Interval.scaleNonneg (1 / 2) log2PiE)) logM)
      (Interval.scaleNonneg (1 / 2) (Interval.logRat (d : Rat) prec))
    if rhs.hi ≤ 0 then d
    else
      -- Upper bound on `drop = (rhs * (d - 1)) / (d * logDelta)` gives a certified LOWER bound on `d_svp = d - drop`!
      let num := Interval.scaleNonneg ((d - 1 : Nat) : Rat) rhs
      let den := Interval.scaleNonneg (d : Rat) logDelta
      let dropI := Interval.divPos num den prec
      let maxDropNat := (Interval.ratCeil (max 0 dropI.hi)).toNat
      if maxDropNat ≥ d - 2 then 2 else d - maxDropNat

/-- Certified `Rat` `Interval` single-tour RHF update `log(rhf(δ, β'))` (`2024/067` §6.1),
reducible inside Lean's kernel via `decide +kernel`. -/
def logRhfTourInterval (d : Nat) (logDelta : Interval) (bp : Nat) (prec : Nat := 16) : Interval :=
  let logDB := logDeltaInterval bp prec
  if d ≤ 1 || bp ≥ d then logDelta
  else
    let coeff : Rat := ((d - bp : Nat) : Rat) / ((d - 1 : Nat) : Rat)
    let term1 := Interval.scaleNonneg coeff logDelta
    let term2 :=
      if bp < 49 then Interval.point (Interval.ghConstant bp / (d : Rat))
      else
        let log2PiE := Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec) (Interval.point 1)
        Interval.divPos
          (Interval.scaleNonneg (1 / 2) (Interval.sub (Interval.logRat (bp : Rat) prec) log2PiE))
          (Interval.ofNat d) prec
    let cand := Interval.add term1 term2
    ⟨max logDB.lo cand.lo, max logDB.hi cand.hi⟩

/-- Structurally recursive `decide +kernel`-compatible verifier for Xia et al. (`ePrint 2024/067`)
Algorithm 4 Conservative Two-Step Lower Bound at witness `(m, betaStop, dSvp)`:
1. Certifies `targetBits ≤ sieveCost(dSvp)` in exact `Rat` `Interval` arithmetic.
2. Certifies `dSvp ≤ minSieveDimCertLower(d, log δ(betaStop))`.
3. Exhaustively verifies across ALL `bp ∈ [betaStop + 1, dSvp]` that
   `sieveCost(dSvp).hi ≤ log2Add(bkzCost(d, bp), sieveCost(md_lower(rhf(δ(betaStop), bp)))).lo`! -/
def certifyTwoStepLowerBound (rawParams : LWEParams) (m betaStop dSvp : Nat)
    (targetBits : Rat) (useD4f : Bool := false)
    (model : RedCostModel := .ADPS16 .classical) (prec : Nat := 16) : Bool :=
  let p := rawParams.normalize prec
  let d := m + p.n + 1
  if betaStop < 40 || dSvp < 2 || dSvp > d || betaStop ≥ dSvp || p.q < 2 then false
  else
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    let xi := p.xiInterval prec
    if sigmaE.lo ≤ 0 || xi.lo ≤ 0 then false
    else
      let slopeQ := coreSvpSlopeOf model
      if slopeQ ≤ 0 then false
      else
      let sieveCostI (dim : Nat) : Interval :=
        twoStepSieveCostInterval model useD4f dim prec
      let tSvpI := sieveCostI dSvp
      if !(targetBits ≤ tSvpI.lo) then false
      else
        let logQ := Interval.logRat (p.q : Rat) prec
        let logXi := Interval.log xi prec
        let logSigmaE := Interval.log sigmaE prec
        let logV := Interval.add
          (Interval.add (Interval.scaleNonneg (m : Rat) logQ) (Interval.scaleNonneg (p.n : Rat) logXi))
          logSigmaE
        let logVolPerD := Interval.divPos logV (Interval.ofNat d) prec
        let logM := Interval.add logSigmaE (Interval.scaleNonneg (1 / 2) (Interval.logRat (d : Rat) prec))
        let logDB := logDeltaInterval betaStop prec
        let dSvpLow := minSieveDimCertLower d logDB logVolPerD logM prec
        if dSvpLow < dSvp then false
        else
          let rec checkBp (bp : Nat) : Nat → Bool
            | 0 => true
            | rem + 1 =>
              let logD' := logRhfTourInterval d logDB bp prec
              let dSvp' := minSieveDimCertLower d logD' logVolPerD logM prec
              let bkzI := Interval.add (Interval.log2 (Interval.ofNat (max 1 (d - bp + 1))) prec) (sieveCostI bp)
              let rhsI := RedCostModel.log2Add bkzI (sieveCostI dSvp') prec
              if tSvpI.hi ≤ rhsI.lo then checkBp (bp + 1) rem else false
          checkBp (betaStop + 1) (dSvp - betaStop)

/-! ### Two-Step `PnJBKZ` Inside Ring-Enhanced Hybrid Decoding (`two_step_egv`) -/

/-- Output of **Two-Step Ring-Enhanced Hybrid Decoding (`two_step_egv`)**:
Combines `ePrint 2026/366` + `2026/279` isometric ring-rotation guessing (`X^j · s`) with
`ePrint 2022/1343` / `2024/067` **Two-Step `PnJBKZ` + progressive `χ²` sieve** for the inner
`(n - ζ)`-dimensional lattice solve (tightening medium-sparsity RLWE/MLWE whenever the final
SVP dimension `d_svp > 2`)! -/
structure TwoStepEnhancedHybridResult where
  found : Bool
  ropLog2 : Interval
  redLog2 : Interval
  sieveLog2 : Interval
  betaStop : Nat
  dSvp : Nat
  zeta : Nat
  hw : Nat
  dOpt : Nat
  jumpOpt : Nat
  ringBound : Nat
  log2SearchSpace : Interval
  deriving Repr

/-- Find minimal final SVP dimension `d_svp ≥ 2` achieving `Pr[χ²_{d_svp} ≤ (GH(B_{π[d-d_svp:d]}) / σ_e)²] ≥ 0.99`
on a simulated `PnJBKZ` profile `prof` (`ePrint 2022/1343` / `2024/067`), with `O(d)` suffix-sum scan. -/
def minChiSqSvpDimOnProfile (prof : Array Float) (logSigmaEF : Float) (maxK : Nat) : Nat :=
  let lim := min maxK prof.size
  let rec go (k : Nat) (suf : Float) : Nat :=
    if k > lim then maxK + 1
    else
      let idx := prof.size - k
      let nextSuf := suf + prof[idx]!
      if k < 2 then go (k + 1) nextSuf
      else
        let logGHk := PrimalHybrid.logGHFloat k nextSuf
        let xSvp := Float.exp (2.0 * (logGHk - logSigmaEF))
        if chiSqCdfFloat k xSvp ≥ 0.99 then k
        else go (k + 1) nextSuf
  termination_by lim + 1 - k
  go 1 0.0

/-- Evaluate **Two-Step Ring-Enhanced Hybrid Decoding (`two_step_egv`)** on an RLWE/MLWE
instance (`p.isRingStructured`, bounded secret with `h < n`):
Sweeps `(ζ, β_stop)` around the `egv` optimum, simulates the `PnJBKZ` (`J = auto`) basis
profile of the `(n - ζ)`-dimensional lattice, determines the exact `χ²` final SVP dimension
`d_svp` on that `PnJBKZ` tail profile, and balances jump-amortized offline `PnJBKZ` cost
`T_BKZ(β_stop, d, J)` against online rotated guesses `|S| · B_rot · T_svp(d_svp)`! -/
def estimateTwoStepEnhancedHybrid (rawParams : LWEParams)
    (model : RedCostModel := .MATZOV) (prec : Nat := defaultPrec)
    (grover : Bool := false) :
    TwoStepEnhancedHybridResult :=
  let p := rawParams.normalize prec
  let empty : TwoStepEnhancedHybridResult :=
    { found := false, ropLog2 := Interval.point 0, redLog2 := Interval.point 0,
      sieveLog2 := Interval.point 0, betaStop := 0, dSvp := 0, zeta := 0, hw := 0,
      dOpt := 0, jumpOpt := 1, ringBound := 1, log2SearchSpace := Interval.point 0 }
  let h := p.xs.hammingWeight p.n
  let base := match p.xs.bounds with | some (a, b) => (b - a).toNat | none => 0
  if !p.xs.isBounded || base == 0 || h < 2 || h ≥ p.n || p.q < 2 then empty
  else
    let dRing : Nat := if p.isRingStructured then max 1 p.ringDegree else 1
    let egvBase := PrimalHybrid.estimateEnhancedHybrid p false false p.isRingStructured grover model prec none
    if !egvBase.found || egvBase.zeta == 0 || egvBase.beta < 40 then empty
    else
      let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
      let xi := p.xiInterval prec
      if sigmaE.lo ≤ 0 || xi.lo ≤ 0 then empty
      else
        let logSigmaEF := Float.log (ratToFloat sigmaE.mid)
        let logQF := natLogFloat p.q
        let logXiF := Float.log (ratToFloat xi.mid)
        let zeta := egvBase.zeta
        let nRem := p.n - zeta
        let dOpt := max (nRem + 1) egvBase.d
        let mBase := dOpt - nRem
        let hwTbl := PrimalHybrid.precomputeHwTable p.n h base zeta (min prec 20)
        if hwTbl.size == 0 then empty
        else
          let bLo := max 40 (if egvBase.beta > 16 then egvBase.beta - 16 else 40)
          let bHi := min (min (dOpt - 1) maxBetaGlobal) (egvBase.beta + 20)
          let simPrec := min prec 16
          let blocksF := (Simulator.cn11BlockOffsetsTable bHi simPrec).map fun x => ratToFloat x.mid
          let tailsF := (Simulator.cn11TailOffsets (min 45 bHi) simPrec).map fun x => ratToFloat x.mid
          let logV := Float.ofNat mBase * logQF + Float.ofNat nRem * logXiF
          let logVolPerD := logV / Float.ofNat dOpt
          let dOptF := Float.ofNat dOpt
          let sigmaEF := ratToFloat sigmaE.mid
          let evalAtBeta (b : Nat) : Option TwoStepEnhancedHybridResult :=
            let jOpt := max 1 (min 8 (b / 30))
            let logDB := logDeltaFloat b
            let gsaInitF := Array.ofFn (n := dOpt) fun i =>
              (dOptF - 1.0 - 2.0 * Float.ofNat i.val) * logDB + logVolPerD
            let pf1 := Simulator.pnjBkzTourFloat gsaInitF b jOpt blocksF tailsF
            let pfJ := Simulator.pnjBkzTourFloat pf1 b jOpt blocksF tailsF
            let maxSvp := min dOpt (b + 100)
            let dSvp := minChiSqSvpDimOnProfile pfJ logSigmaEF maxSvp
            if dSvp > maxSvp then none
            else
              -- Exact Babai lifting log2 probability on the first `dOpt - dSvp` coordinates
              -- (matching `PrimalHybrid.betaParams` / `babaiProbLog2` apples-to-apples!).
              let liftDim := dOpt - dSvp
              let log2BabaiF : Float :=
                if dSvp > 20 || liftDim == 0 then 0.0
                else
                  let rec goBab (i : Nat) (acc : Float) : Float :=
                    if i ≥ liftDim then acc
                    else
                      let arg := Float.exp pfJ[i]! / (2.8284271247461903 * sigmaEF)
                      let e := PrimalHybrid.erfFloat arg
                      if e ≤ 1e-300 then -1e9
                      else goBab (i + 1) (acc + flLog2 e)
                  termination_by liftDim - i
                  goBab 0 0.0
              if log2BabaiF < -1e8 then none
              else
                let bkzI := model.log2CostWithJump b dOpt jOpt prec
                let cLift := PrimalHybrid.babaiLog2Cost (max 1 liftDim) prec
                let perGuessI : Interval :=
                  if dSvp ≤ 2 then cLift
                  else RedCostModel.log2Add (model.log2Cost dSvp dSvp prec) cLift prec
                let diffF := ratToFloat bkzI.mid - ratToFloat perGuessI.mid
                let effDiffF := if grover then 2.0 * diffF else diffF
                let maxB : Nat :=
                  if effDiffF ≤ 0.0 then 1
                  else if effDiffF ≥ 20.0 then dRing
                  else min dRing (max 1 (Float.pow 2.0 effDiffF).floor.toUInt64.toNat)
                let log2B := Interval.log2 (Interval.ofNat maxB) prec
                let c99I : Interval := Interval.log2 (Interval.neg (Interval.logRat (1 / 100) prec)) prec
                let babNegMag : Nat := (Float.abs log2BabaiF * 1048576.0).ceil.toUInt64.toNat
                let log2BabaiI : Interval :=
                  if log2BabaiF ≥ 0.0 then Interval.point 0
                  else
                    let hiQ : Rat := -(((Int.ofNat (max 0 (babNegMag - 2))) : Rat) / 1048576)
                    let loQ : Rat := -(((Int.ofNat (babNegMag + 2)) : Rat) / 1048576)
                    ⟨loQ, min 0 (max loQ hiQ)⟩
                let rec scanHw (idx : Nat) (best : Option TwoStepEnhancedHybridResult) :
                    Option TwoStepEnhancedHybridResult :=
                  if idx ≥ hwTbl.size then best
                  else
                    let (log2S, log2POpt) := hwTbl[idx]!
                    let nextBest := match log2POpt with
                      | none => best
                      | some log2P0 =>
                        let searchPart :=
                          if grover then Interval.scaleNonneg (1 / 2) (Interval.add log2S log2B)
                          else Interval.add log2S log2B
                        let onlineI := Interval.add perGuessI searchPart
                        -- Outward-rounded `Rat` `Interval` enclosure for `log₂(1 - (1 - 2^{log2P0})^maxB)`
                        let log2PRotI : Interval :=
                          if maxB ≤ 1 then log2P0
                          else if log2P0.hi ≤ -24 && log2B.hi + log2P0.hi ≤ -12 then
                            let sumI := Interval.add log2P0 log2B
                            ⟨sumI.lo - 1 / 512, min 0 sumI.hi⟩
                          else
                            let p0I := Interval.pow2 log2P0 prec
                            let pRotI := PrimalHybrid.ringAmplifyProb ⟨max 0 p0I.lo, min 1 p0I.hi⟩ maxB prec
                            if pRotI.lo > 0 then Interval.log2 pRotI prec else log2P0
                        let totProbLog2I := Interval.add log2PRotI log2BabaiI
                        let repI : Interval :=
                          if totProbLog2I.hi ≤ -10 then
                            let est := Interval.sub c99I totProbLog2I
                            ⟨max 0 est.lo, max 0 (est.hi + 1 / 1000)⟩
                          else
                            let pTotI := Interval.pow2 totProbLog2I prec
                            let pClamped : Interval := ⟨max 0 pTotI.lo, min 1 pTotI.hi⟩
                            (amplifyLog2 (99 / 100) pClamped false prec).getD (Interval.point 0)
                        let oneIterI := RedCostModel.log2Add bkzI onlineI prec
                        let totI := Interval.add oneIterI repI
                        let cand : TwoStepEnhancedHybridResult :=
                          { found := true, ropLog2 := totI,
                            redLog2 := Interval.add bkzI repI,
                            sieveLog2 := Interval.add onlineI repI,
                            betaStop := b, dSvp, zeta, hw := idx,
                            dOpt, jumpOpt := jOpt, ringBound := maxB,
                            log2SearchSpace := log2S }
                        match best with
                        | none => some cand
                        | some cur => if cand.ropLog2.mid < cur.ropLog2.mid then some cand else some cur
                    scanHw (idx + 1) nextBest
                termination_by hwTbl.size - idx
                scanHw 0 none
          let rec scanB (b : Nat) (best : Option TwoStepEnhancedHybridResult) :
              Option TwoStepEnhancedHybridResult :=
            if b > bHi then best
            else
              let nextBest := match evalAtBeta b with
                | none => best
                | some cand =>
                  match best with
                  | none => some cand
                  | some cur => if cand.ropLog2.mid < cur.ropLog2.mid then some cand else some cur
              scanB (b + 4) nextBest
          termination_by bHi + 1 - b
          (scanB bLo none).getD empty

/-- **GLOBALLY UNBOUNDED Two-Step Lower-Bound Kernel Checker (`∀ bp ≥ betaStop + 1`,
`decide +kernel` compatible)**:
1. Runs `certifyTwoStepLowerBound rawParams m betaStop dSvp targetBits useD4f model prec`
   (certifying `targetBits ≤ sieveCost(dSvp)` AND all `bp ∈ [betaStop + 1, dSvp]`).
2. Certifies ALL `bp > dSvp` (UNBOUNDED!) by checking `0 < model.linearSlopeLower` and
   verifying `targetBits ≤ model.log2CostBlockLower (dSvp + 1) (bCut - 1) (max (p.n + 1) (dSvp + 1)) prec`
   in O(1), while all `bp ≥ bCut` hold analytically via `log2CostReal_ge_of_ge_betaCutoff`! -/
def certifyTwoStepLowerBoundUnbounded (rawParams : LWEParams) (m betaStop dSvp : Nat)
    (targetBits : Rat) (useD4f : Bool := false)
    (model : RedCostModel := .ADPS16 .classical) (prec : Nat := 16) : Bool :=
  if model.unboundedSlopeLower ≤ 0 then false
  else if !certifyTwoStepLowerBound rawParams m betaStop dSvp targetBits useD4f model prec then false
  else
    let p := rawParams.normalize prec
    let bCut := model.unboundedBetaCutoff targetBits
    let bLo := dSvp + 1
    if bCut ≤ bLo then true
    else
      let dMin := max (p.n + 1) bLo
      let bHi := bCut - 1
      if targetBits ≤ model.unboundedCostBlockLower bLo bHi dMin prec then true
      else
        let rec checkTail (bp : Nat) : Nat → Bool
          | 0 => true
          | rem + 1 =>
            if targetBits ≤ model.boundedCostLower bp (max (p.n + 1) bp) prec then
              checkTail (bp + 1) rem
            else false
        checkTail bLo (bCut - bLo)

/-- Block check over `bp ∈ [b0, betaStop]` (`41 ≤ b0`) verifying
`dSvp ≤ minSieveDimCertLower d (logDeltaBlockInterval b0 bHi prec) logVolPerD logM prec`! -/
def checkTwoStepSubStopBlocks (d betaStop dSvp prec : Nat) (logVolPerD logM : Interval)
    (b0 : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if b0 > betaStop then true
    else
      let bHi := min betaStop (b0 + 15)
      let logDBlk := logDeltaBlockInterval b0 bHi prec
      if dSvp ≤ minSieveDimCertLower d logDBlk logVolPerD logM prec then
        checkTwoStepSubStopBlocks d betaStop dSvp prec logVolPerD logM (bHi + 1) rem
      else
        let rec checkPts (bp : Nat) : Nat → Bool
          | 0 => true
          | k + 1 =>
            if dSvp ≤ minSieveDimCertLower d (logDeltaInterval bp prec) logVolPerD logM prec then
              checkPts (bp + 1) k
            else false
        if checkPts b0 (bHi + 1 - b0) then
          checkTwoStepSubStopBlocks d betaStop dSvp prec logVolPerD logM (bHi + 1) rem
        else false

/-- **Unified `∀ bp ≥ 2` Two-Step Lower-Bound Kernel Checker (`decide +kernel` compatible)**:
Upgrades `certifyTwoStepLowerBoundUnbounded` to a single unified `∀ bp ≥ 2` certificate covering:
1. **`2 ≤ bp ≤ betaStop`**: verifies `dSvp ≤ md(δ(bp))` across all `2 ≤ bp ≤ 40` in `O(1)` via the
   hull `⟨(logDeltaInterval 40 prec).lo, max _ (logDeltaInterval 2 prec).hi⟩` and across `41 ≤ bp ≤ betaStop`
   in width-16 blocks via `logDeltaBlockInterval`, so ANY final sieve dimension `k ≥ md(δ(bp))`
   costs `twoStepSieveCostReal model useD4f k ≥ twoStepSieveCostReal model useD4f dSvp ≥ targetBits`!
2. **`betaStop + 1 ≤ bp ≤ dSvp`**: Algorithm 4 single-tour stopping (`2024/067` Theorem 2).
3. **`dSvp < bp`** (to `∞`): BKZ cost `log2CostReal model bp d' ≥ targetBits` for all `d' ≥ max (n + 1) bp`! -/
def certifyTwoStepAllBpUnbounded (rawParams : LWEParams) (m betaStop dSvp : Nat)
    (targetBits : Rat) (useD4f : Bool := false)
    (model : RedCostModel := .ADPS16 .classical) (prec : Nat := 16) : Bool :=
  if !certifyTwoStepLowerBoundUnbounded rawParams m betaStop dSvp targetBits useD4f model prec then false
  else
    let p := rawParams.normalize prec
    let d := m + p.n + 1
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    let xi := p.xiInterval prec
    let logQ := Interval.logRat (p.q : Rat) prec
    let logXi := Interval.log xi prec
    let logSigmaE := Interval.log sigmaE prec
    let logV := Interval.add
      (Interval.add (Interval.scaleNonneg (m : Rat) logQ) (Interval.scaleNonneg (p.n : Rat) logXi))
      logSigmaE
    let logVolPerD := Interval.divPos logV (Interval.ofNat d) prec
    let logM := Interval.add logSigmaE (Interval.scaleNonneg (1 / 2) (Interval.logRat (d : Rat) prec))
    let logDSmallHull : Interval :=
      ⟨(logDeltaInterval 40 prec).lo,
       max (logDeltaInterval 40 prec).lo (logDeltaInterval 2 prec).hi⟩
    if !(dSvp ≤ minSieveDimCertLower d logDSmallHull logVolPerD logM prec) then false
    else if betaStop ≤ 40 then true
    else
      checkTwoStepSubStopBlocks d betaStop dSvp prec logVolPerD logM 41
        ((betaStop - 41 + 16) / 16)

/-- Multi-`m` range verifier for `certifyTwoStepAllBpUnbounded` across `[mLo, mHi]`:
checks `(m, betaStop, dSvp)` for every sample count `m ∈ [mLo, mLo + count - 1]` (or via a list of
`((mLo, mHi), betaStop, dSvp)` witnesses). -/
def certifyTwoStepSampleRange (rawParams : LWEParams) (mStart count betaStop dSvp : Nat)
    (targetBits : Rat) (useD4f : Bool := false)
    (model : RedCostModel := .ADPS16 .classical) (prec : Nat := 16) : Bool :=
  match count with
  | 0 => true
  | rem + 1 =>
    if certifyTwoStepAllBpUnbounded rawParams mStart betaStop dSvp targetBits useD4f model prec then
      certifyTwoStepSampleRange rawParams (mStart + 1) rem betaStop dSvp targetBits useD4f model prec
    else false

/-! ### Wave 21: Sample-Unbounded (`∀ m ≥ 1, ∀ bp ≥ 2`) Two-Step Block + Analytic-Tail Verifier -/

/-- Certified lower bound on `minSieveDimReal d logDeltaR logVolPerDR logMR` uniformly across ALL
`d ∈ [dLo, dHi]` (`2 < dLo ≤ d ≤ dHi`), given `rhsBlk` enclosing
`logVolPerDR - (1/2)(log(2π) + 1) - logMR + (1/2) log d = logVolPerDR - (1/2)(log(2π) + 1) - log σ_e`. -/
def minSieveDimBlockCertLower (dLo dHi : Nat) (logDelta rhsBlk : Interval)
    (prec : Nat := 16) : Nat :=
  if dLo ≤ 2 || dHi < dLo || logDelta.lo ≤ 0 then 2
  else if rhsBlk.hi ≤ 0 then dLo
  else
    let rhsPosI : Interval := ⟨max 0 rhsBlk.lo, max 0 rhsBlk.hi⟩
    let num := Interval.scaleNonneg ((dHi - 1 : Nat) : Rat) rhsPosI
    let den := Interval.scaleNonneg (dLo : Rat) logDelta
    let dropI := Interval.divPos num den prec
    let maxDropNat := (Interval.ratCeil (max 0 dropI.hi)).toNat
    if maxDropNat ≥ dLo - 2 then 2 else dLo - maxDropNat

/-- Certified `Rat` `Interval` single-tour RHF update `log(rhf(δ, bp))` uniformly enclosing
`logRhfTourReal d logDeltaR bp` across ALL `d ∈ [dLo, dHi]` (`2 ≤ dLo ≤ d ≤ dHi`, `1 ≤ bp < dLo`). -/
def logRhfTourBlockInterval (dLo dHi : Nat) (logDelta : Interval) (bp : Nat)
    (prec : Nat := 16) : Interval :=
  let logDB := logDeltaInterval bp prec
  if dLo ≤ 1 || dHi < dLo || bp ≥ dLo || logDelta.lo < 0 then logDelta
  else
    let coeffLo : Rat := ((dLo - bp : Nat) : Rat) / ((dLo - 1 : Nat) : Rat)
    let coeffHi : Rat := ((dHi - bp : Nat) : Rat) / ((dHi - 1 : Nat) : Rat)
    let coeffI : Interval := ⟨coeffLo, max coeffLo coeffHi⟩
    let term1 := Interval.mulRound coeffI logDelta prec
    let dBlkI : Interval := ⟨(dLo : Rat), (dHi : Rat)⟩
    let term2 :=
      if bp < 49 then Interval.divPos (Interval.point (Interval.ghConstant bp)) dBlkI prec
      else
        let log2PiE := Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec) (Interval.point 1)
        Interval.divPos
          (Interval.scaleNonneg (1 / 2) (Interval.sub (Interval.logRat (bp : Rat) prec) log2PiE))
          dBlkI prec
    let cand := Interval.add term1 term2
    ⟨max logDB.lo cand.lo, max logDB.hi cand.hi⟩

/-- Block check over `bp ∈ [b0, betaStop]` (`41 ≤ b0`) uniformly across `d ∈ [dLo, dHi]`. -/
def checkTwoStepBlockSubStop (dLo dHi betaStop dSvp prec : Nat) (rhsBlk : Interval)
    (b0 : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if b0 > betaStop then true
    else
      let bHi := min betaStop (b0 + 15)
      let logDBlk := logDeltaBlockInterval b0 bHi prec
      if dSvp ≤ minSieveDimBlockCertLower dLo dHi logDBlk rhsBlk prec then
        checkTwoStepBlockSubStop dLo dHi betaStop dSvp prec rhsBlk (bHi + 1) rem
      else
        let rec checkPts (bp : Nat) : Nat → Bool
          | 0 => true
          | k + 1 =>
            if dSvp ≤ minSieveDimBlockCertLower dLo dHi (logDeltaInterval bp prec) rhsBlk prec then
              checkPts (bp + 1) k
            else false
        if checkPts b0 (bHi + 1 - b0) then
          checkTwoStepBlockSubStop dLo dHi betaStop dSvp prec rhsBlk (bHi + 1) rem
        else false

/-- Unbounded `bp > dSvp` (`41 ≤ dSvp`) BKZ cost tail checker (`∀ bp > dSvp, ∀ d' ≥ max (n + 1) bp`). -/
def certifyTwoStepBpTail (n dSvp : Nat) (targetBits : Rat)
    (model : RedCostModel := .ADPS16 .classical) (prec : Nat := 16) : Bool :=
  if model.unboundedSlopeLower ≤ 0 || dSvp < 41 then false
  else
    let bCut := model.unboundedBetaCutoff targetBits
    let bLo := dSvp + 1
    if bCut ≤ bLo then true
    else
      let dMin := max (n + 1) bLo
      let bHi := bCut - 1
      if targetBits ≤ model.unboundedCostBlockLower bLo bHi dMin prec then true
      else
        let rec checkTail (bp : Nat) : Nat → Bool
          | 0 => true
          | rem + 1 =>
            if targetBits ≤ model.boundedCostLower bp (max (n + 1) bp) prec then
              checkTail (bp + 1) rem
            else false
        checkTail bLo (bCut - bLo)

/-- Single sample-block `[mLo, mHi]` (`1 ≤ mLo ≤ mHi`) verifier certifying `∀ m ∈ [mLo, mHi], ∀ bp ≥ 2`. -/
def certifyTwoStepMBlock (rawParams : LWEParams) (mLo mHi betaStop dSvp : Nat)
    (targetBits : Rat) (useD4f : Bool := false)
    (model : RedCostModel := .ADPS16 .classical) (prec : Nat := 16) : Bool :=
  let p := rawParams.normalize prec
  let dLo := mLo + p.n + 1
  let dHi := mHi + p.n + 1
  if mLo < 1 || mHi < mLo || betaStop < 40 || betaStop ≥ dSvp || dSvp ≥ dLo || p.q < 2 then false
  else
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    let xi := p.xiInterval prec
    if sigmaE.lo ≤ 0 || xi.lo ≤ 0 then false
    else
      let slopeQ := coreSvpSlopeOf model
      if slopeQ ≤ 0 then false
      else if !certifyTwoStepBpTail p.n dSvp targetBits model prec then false
      else
        let sieveCostI (dim : Nat) : Interval :=
          twoStepSieveCostInterval model useD4f dim prec
        let tSvpI := sieveCostI dSvp
        if !(targetBits ≤ tSvpI.lo) then false
        else
          let logQ := Interval.logRat (p.q : Rat) prec
          let logXi := Interval.log xi prec
          let logSigmaE := Interval.log sigmaE prec
          let cShiftI := Interval.sub
            (Interval.add (Interval.scaleNonneg (p.n : Rat) logXi) logSigmaE)
            (Interval.scaleNonneg ((p.n + 1 : Nat) : Rat) logQ)
          let dBlkI : Interval := ⟨(dLo : Rat), (dHi : Rat)⟩
          let logVolBlk := Interval.add logQ (Interval.divPos cShiftI dBlkI prec)
          let log2PiE := Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec) (Interval.point 1)
          let rhsBlk := Interval.sub (Interval.sub logVolBlk (Interval.scaleNonneg (1 / 2) log2PiE)) logSigmaE
          let logDB := logDeltaInterval betaStop prec
          if logDB.lo ≤ 0 then false
          else if minSieveDimBlockCertLower dLo dHi logDB rhsBlk prec < dSvp then false
          else
            let rec checkBp (bp : Nat) : Nat → Bool
              | 0 => true
              | rem + 1 =>
                let logD' := logRhfTourBlockInterval dLo dHi logDB bp prec
                let dSvp' := minSieveDimBlockCertLower dLo dHi logD' rhsBlk prec
                let bkzI := Interval.add (Interval.log2 (Interval.ofNat (max 1 (dLo - bp + 1))) prec) (sieveCostI bp)
                let rhsI := RedCostModel.log2Add bkzI (sieveCostI dSvp') prec
                if tSvpI.hi ≤ rhsI.lo then checkBp (bp + 1) rem else false
            if !checkBp (betaStop + 1) (dSvp - betaStop) then false
            else
              let logDSmallHull : Interval :=
                ⟨(logDeltaInterval 40 prec).lo,
                 max (logDeltaInterval 40 prec).lo (logDeltaInterval 2 prec).hi⟩
              if !(dSvp ≤ minSieveDimBlockCertLower dLo dHi logDSmallHull rhsBlk prec) then false
              else if betaStop ≤ 40 then true
              else
                checkTwoStepBlockSubStop dLo dHi betaStop dSvp prec rhsBlk 41
                  ((betaStop - 41 + 16) / 16)

/-- Adaptive bisection wrapper over sample block `[mLo, mHi]`: discharges wide blocks in `O(1)` via
`certifyTwoStepMBlock` and falls back to exact `certifyTwoStepAllBpUnbounded` at leaf `mLo == mHi`. -/
def certifyTwoStepMBlockBisect (rawParams : LWEParams) (mLo mHi betaStop dSvp : Nat)
    (targetBits : Rat) (useD4f : Bool := false)
    (model : RedCostModel := .ADPS16 .classical) (prec : Nat := 16) : Nat → Bool
  | 0 =>
    if mLo == mHi then
      certifyTwoStepAllBpUnbounded rawParams mLo betaStop dSvp targetBits useD4f model prec
    else
      certifyTwoStepMBlock rawParams mLo mHi betaStop dSvp targetBits useD4f model prec
  | fuel + 1 =>
    if mLo == mHi then
      certifyTwoStepAllBpUnbounded rawParams mLo betaStop dSvp targetBits useD4f model prec
    else if certifyTwoStepMBlock rawParams mLo mHi betaStop dSvp targetBits useD4f model prec then
      true
    else if mHi < mLo then false
    else
      let mid := (mLo + mHi) / 2
      certifyTwoStepMBlockBisect rawParams mLo mid betaStop dSvp targetBits useD4f model prec fuel &&
      certifyTwoStepMBlockBisect rawParams (mid + 1) mHi betaStop dSvp targetBits useD4f model prec fuel

/-- Verifies a contiguous partition `segments` of `[curM, mEnd]` into `(mLo, mHi, betaStop, dSvp)` blocks. -/
def certifyTwoStepSegments (rawParams : LWEParams) (curM mEnd : Nat)
    (segments : List (Nat × Nat × Nat × Nat)) (targetBits : Rat)
    (useD4f : Bool := false) (model : RedCostModel := .ADPS16 .classical)
    (prec : Nat := 16) : Bool :=
  match segments with
  | [] => decide (curM > mEnd)
  | (mLo, mHi, betaStop, dSvp) :: rest =>
    if mLo != curM || mHi < mLo || mHi > mEnd then false
    else if !certifyTwoStepMBlockBisect rawParams mLo mHi betaStop dSvp targetBits useD4f model prec 4 then false
    else certifyTwoStepSegments rawParams (mHi + 1) mEnd rest targetBits useD4f model prec

/-- Analytic large-sample tail verifier (`∀ m ≥ mCut, ∀ bp ≥ 2`) for unbounded-sample (`p.m = none`)
LWE instances: once `dCut = mCut + n + 1 ≥ tailDSvp + ceil(max(0, rhsTailHi) / logDMin)`, EVERY
`m ≥ mCut` and EVERY `2 ≤ bp ≤ tailDSvp` forces `minSieveDimReal ≥ tailDSvp` (under both
`logDeltaReal bp` and `logRhfTourReal d (logDeltaReal tailBetaStop) bp`)! -/
def certifyTwoStepLargeMTail (rawParams : LWEParams) (mCut tailBetaStop tailDSvp : Nat)
    (targetBits : Rat) (useD4f : Bool := false)
    (model : RedCostModel := .ADPS16 .classical) (prec : Nat := 16) : Bool :=
  let p := rawParams.normalize prec
  let dCut := mCut + p.n + 1
  if mCut < 1 || tailBetaStop < 40 || tailBetaStop ≥ tailDSvp || tailDSvp ≥ dCut ||
      dCut < 3 || p.q < 2 then false
  else
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    let xi := p.xiInterval prec
    if sigmaE.lo ≤ 0 || xi.lo ≤ 0 then false
    else
      let slopeQ := coreSvpSlopeOf model
      if slopeQ ≤ 0 then false
      else if !certifyTwoStepBpTail p.n tailDSvp targetBits model prec then false
      else
        let sieveCostI (dim : Nat) : Interval :=
          twoStepSieveCostInterval model useD4f dim prec
        if !(targetBits ≤ (sieveCostI tailDSvp).lo) then false
        else
          let logQ := Interval.logRat (p.q : Rat) prec
          let logXi := Interval.log xi prec
          let logSigmaE := Interval.log sigmaE prec
          let cShiftI := Interval.sub
            (Interval.add (Interval.scaleNonneg (p.n : Rat) logXi) logSigmaE)
            (Interval.scaleNonneg ((p.n + 1 : Nat) : Rat) logQ)
          let logVolTailHi : Rat := logQ.hi + (max 0 cShiftI.hi) / (dCut : Rat)
          let log2PiE := Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec) (Interval.point 1)
          let rhsTailHi : Rat := logVolTailHi - (1 / 2) * log2PiE.lo - logSigmaE.lo
          let logDMin : Rat :=
            min (logDeltaInterval 40 prec).lo (logDeltaBlockInterval 41 tailDSvp prec).lo
          if logDMin ≤ 0 then false
          else
            let maxDropTailNat := (Interval.ratCeil ((max 0 rhsTailHi) / logDMin)).toNat
            decide (tailDSvp + maxDropTailNat ≤ dCut)

/-- **Sample-Unbounded (`∀ m ≥ 1, ∀ bp ≥ 2`) Two-Step Lower-Bound Kernel Checker (`decide +kernel`)**:
Certifies EVERY sample count `m ≥ 1` (respecting `p.m = some mLim`, or **UNBOUNDED to `∞`** via
`certifyTwoStepLargeMTail` when `p.m = none`!) AND EVERY blocksize `bp ≥ 2`! -/
def certifyTwoStepTrulyUnbounded (rawParams : LWEParams) (mCut : Nat)
    (segments : List (Nat × Nat × Nat × Nat)) (tailBetaStop tailDSvp : Nat)
    (targetBits : Rat) (useD4f : Bool := false)
    (model : RedCostModel := .ADPS16 .classical) (prec : Nat := 16) : Bool :=
  let p := rawParams.normalize prec
  match p.m with
  | some mLim =>
    if mLim == 0 then false
    else certifyTwoStepSegments rawParams 1 mLim segments targetBits useD4f model prec
  | none =>
    if mCut == 0 then false
    else
      certifyTwoStepSegments rawParams 1 (mCut - 1) segments targetBits useD4f model prec &&
      certifyTwoStepLargeMTail rawParams mCut tailBetaStop tailDSvp targetBits useD4f model prec

/-- Fast witness builder producing `(mCut, segments, tailBetaStop, tailDSvp)` verified by
`certifyTwoStepTrulyUnbounded` (used by `Main.lean` and `Certificate.lean`). -/
def buildTwoStepUnboundedWitness (rawParams : LWEParams) (targetBits : Rat)
    (useD4f : Bool := false) (model : RedCostModel := .ADPS16 .classical)
    (prec : Nat := 16) : Option (Nat × List (Nat × Nat × Nat × Nat) × Nat × Nat) :=
  let p := rawParams.normalize prec
  let slopeQ := coreSvpSlopeOf model
  let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
  let xi := p.xiInterval prec
  if slopeQ ≤ 0 || model.linearSlopeLower ≤ 0 || sigmaE.lo ≤ 0 || xi.lo ≤ 0 || p.q < 2 then none
  else
    let sieveCostLo (dim : Nat) : Rat :=
      (twoStepSieveCostInterval model useD4f dim prec).lo
    let startDs := max 41 (Interval.ratCeil (max 0 (targetBits / slopeQ))).toNat
    let rec findMinDs (ds : Nat) : Nat → Option Nat
      | 0 => none
      | rem + 1 =>
        if targetBits ≤ sieveCostLo ds && certifyTwoStepBpTail p.n ds targetBits model prec then
          some ds
        else findMinDs (ds + 1) rem
    match findMinDs startDs 2048 with
    | none => none
    | some minDSvp =>
      let tailDSvp := minDSvp
      let tailBetaStop := minDSvp - 1
      let logQ := Interval.logRat (p.q : Rat) prec
      let logXi := Interval.log xi prec
      let logSigmaE := Interval.log sigmaE prec
      let cShiftI := Interval.sub
        (Interval.add (Interval.scaleNonneg (p.n : Rat) logXi) logSigmaE)
        (Interval.scaleNonneg ((p.n + 1 : Nat) : Rat) logQ)
      let log2PiE := Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec) (Interval.point 1)
      let logDMin : Rat :=
        min (logDeltaInterval 40 prec).lo (logDeltaBlockInterval 41 tailDSvp prec).lo
      if logDMin ≤ 0 then none
      else
        let (mCut, mEnd) : (Nat × Nat) := match p.m with
          | some mLim => (mLim + 1, mLim)
          | none =>
            let dCut0 := max (max (tailDSvp + 1) (p.n + 2)) 3
            let lv0 : Rat := logQ.hi + (max 0 cShiftI.hi) / (dCut0 : Rat)
            let rhs0 : Rat := lv0 - (1 / 2) * log2PiE.lo - logSigmaE.lo
            let drop0 := (Interval.ratCeil ((max 0 rhs0) / logDMin)).toNat
            let dCut := max dCut0 (tailDSvp + drop0 + 2)
            let mc := if dCut > p.n + 1 then dCut - (p.n + 1) else 1
            (mc, mc - 1)
        -- Float witness search at a given `m` targeting `dSvp = minDSvp` with block slack
        let logQF := natLogFloat p.q
        let logXiF := Float.log (ratToFloat xi.mid)
        let logSigmaEF := Float.log (ratToFloat sigmaE.mid)
        let alg4WitnessAt (m : Nat) : List (Nat × Nat) :=
          let d := m + p.n + 1
          if d ≤ minDSvp || d ≤ 42 then [(tailBetaStop, tailDSvp)]
          else
            let logV := Float.ofNat m * logQF + Float.ofNat p.n * logXiF + logSigmaEF
            let logVolPerD := logV / Float.ofNat d
            let logM := logSigmaEF + 0.5 * Float.log (Float.ofNat d)
            let hiB := min (d - 1) (minDSvp - 1)
            let rec bsearchMaxB (lo hi : Nat) (best : Option Nat) : Option Nat :=
              if lo > hi then best
              else
                let mid := (lo + hi) / 2
                if minSieveDimFloat d (logDeltaFloat mid) logVolPerD logM ≥ minDSvp + 1 then
                  bsearchMaxB (mid + 1) hi (some mid)
                else if mid ≤ lo then best
                else bsearchMaxB lo (mid - 1) best
            termination_by hi + 1 - lo
            match bsearchMaxB 40 hiB none with
            | none => [(tailBetaStop, tailDSvp)]
            | some bm =>
              let raw : List (Nat × Nat) :=
                [ (tailBetaStop, tailDSvp)
                , (if bm > 47 then bm - 8 else 40, minDSvp)
                , (if bm > 43 then bm - 4 else 40, minDSvp)
                , (if bm > 41 then bm - 2 else 40, minDSvp)
                , (if bm > 40 then bm - 1 else 40, minDSvp)
                , (bm, minDSvp)
                , (if bm > 55 then bm - 16 else 40, minDSvp) ]
              raw.eraseDups
        let rec coverBlock (mLo mHi : Nat) : Nat → Option (List (Nat × Nat × Nat × Nat))
          | 0 =>
            let cands := alg4WitnessAt ((mLo + mHi) / 2)
            match cands.find? fun (b, ds) =>
                certifyTwoStepMBlockBisect rawParams mLo mHi b ds targetBits useD4f model prec 4 with
            | some (b, ds) => some [(mLo, mHi, b, ds)]
            | none => none
          | fuel + 1 =>
            let cands := alg4WitnessAt ((mLo + mHi) / 2)
            match cands.find? fun (b, ds) =>
                certifyTwoStepMBlockBisect rawParams mLo mHi b ds targetBits useD4f model prec 2 with
            | some (b, ds) => some [(mLo, mHi, b, ds)]
            | none =>
              if mLo ≥ mHi then none
              else
                let mid := (mLo + mHi) / 2
                match coverBlock mLo mid fuel, coverBlock (mid + 1) mHi fuel with
                | some L, some R => some (L ++ R)
                | _, _ => none
        let rec buildCoarse (cur : Nat) : Nat → Option (List (Nat × Nat × Nat × Nat))
          | 0 => if cur > mEnd then some [] else none
          | rem + 1 =>
            if cur > mEnd then some []
            else
              let hi := min mEnd (cur + 255)
              match coverBlock cur hi 8, buildCoarse (hi + 1) rem with
              | some seg, some rest => some (seg ++ rest)
              | _, _ => none
        let numCoarse := if mEnd == 0 then 0 else (mEnd + 255) / 256
        match buildCoarse 1 numCoarse with
        | none => none
        | some rawSegs =>
          -- Coalesce adjacent segments with identical `(b, ds)` when `certifyTwoStepMBlockBisect` passes
          let merged := rawSegs.foldr (fun cur acc =>
            match acc with
            | [] => [cur]
            | (nLo, nHi, nb, nds) :: tl =>
              let (cLo, cHi, cb, cds) := cur
              if cb == nb && cds == nds && cHi + 1 == nLo &&
                  certifyTwoStepMBlockBisect rawParams cLo nHi cb cds targetBits useD4f model prec 4 then
                (cLo, nHi, cb, cds) :: tl
              else cur :: acc) []
          if certifyTwoStepTrulyUnbounded rawParams mCut merged tailBetaStop tailDSvp
              targetBits useD4f model prec then
            some (mCut, merged, tailBetaStop, tailDSvp)
          else if certifyTwoStepTrulyUnbounded rawParams mCut rawSegs tailBetaStop tailDSvp
              targetBits useD4f model prec then
            some (mCut, rawSegs, tailBetaStop, tailDSvp)
          else none

/-! ### Wave 22: All-`β₁ ≥ 2` Multi-Tour Downward-Closed Two-Step Verifier (Zero Pinned `betaStop`) -/

/-- Block sweep over `beta1 ∈ [b0, dSvp]` (`41 ≤ b0`) uniformly across `d ∈ [dLo, dHi]`:
Certifies that for EVERY pre-sieve BKZ blocksize `beta1 ∈ [b0, dSvp]` (even with unlimited
tours converging to `logDeltaReal beta1`!), EITHER `dSvp ≤ md(logDeltaReal beta1)` (so final
sieving alone costs `≥ targetBits`) OR `targetBits ≤ log2Add(bkzCost(dLo, beta1), sieveCost(md(logDeltaReal beta1)))`! -/
def checkTwoStepAllBeta1Blocks (dLo dHi dSvp prec : Nat) (targetBits : Rat)
    (sieveCostI : Nat → Interval) (rhsBlk : Interval) (b0 : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if b0 > dSvp then true
    else
      let bHi := min dSvp (b0 + 15)
      let logDBlk := logDeltaBlockInterval b0 bHi prec
      let dSvpBlk := minSieveDimBlockCertLower dLo dHi logDBlk rhsBlk prec
      let bkzBlk := Interval.add (Interval.log2 (Interval.ofNat (max 1 (dLo - bHi + 1))) prec) (sieveCostI b0)
      let totBlk := RedCostModel.log2Add bkzBlk (sieveCostI dSvpBlk) prec
      if dSvp ≤ dSvpBlk || targetBits ≤ totBlk.lo then
        checkTwoStepAllBeta1Blocks dLo dHi dSvp prec targetBits sieveCostI rhsBlk (bHi + 1) rem
      else
        let rec checkPts (b1 : Nat) : Nat → Bool
          | 0 => true
          | k + 1 =>
            let logDPt := logDeltaInterval b1 prec
            let dSvpPt := minSieveDimBlockCertLower dLo dHi logDPt rhsBlk prec
            let bkzPt := Interval.add (Interval.log2 (Interval.ofNat (max 1 (dLo - b1 + 1))) prec) (sieveCostI b1)
            let totPt := RedCostModel.log2Add bkzPt (sieveCostI dSvpPt) prec
            if dSvp ≤ dSvpPt || targetBits ≤ totPt.lo then checkPts (b1 + 1) k else false
        if checkPts b0 (bHi + 1 - b0) then
          checkTwoStepAllBeta1Blocks dLo dHi dSvp prec targetBits sieveCostI rhsBlk (bHi + 1) rem
        else false

/-- Single sample-block `[mLo, mHi]` verifier certifying ALL pre-sieve blocksizes `∀ beta1 ≥ 2`
without pinning any heuristic `betaStop`! -/
def certifyTwoStepAllBeta1MBlock (rawParams : LWEParams) (mLo mHi dSvp : Nat)
    (targetBits : Rat) (useD4f : Bool := false)
    (model : RedCostModel := .ADPS16 .classical) (prec : Nat := 16) : Bool :=
  let p := rawParams.normalize prec
  let dLo := mLo + p.n + 1
  let dHi := mHi + p.n + 1
  if mLo < 1 || mHi < mLo || dSvp < 41 || dSvp ≥ dLo || p.q < 2 then false
  else
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    let xi := p.xiInterval prec
    if sigmaE.lo ≤ 0 || xi.lo ≤ 0 then false
    else
      let slopeQ := coreSvpSlopeOf model
      if slopeQ ≤ 0 then false
      else if !certifyTwoStepBpTail p.n dSvp targetBits model prec then false
      else
        let sieveCostI (dim : Nat) : Interval :=
          twoStepSieveCostInterval model useD4f dim prec
        if !(targetBits ≤ (sieveCostI dSvp).lo) then false
        else
          let logQ := Interval.logRat (p.q : Rat) prec
          let logXi := Interval.log xi prec
          let logSigmaE := Interval.log sigmaE prec
          let cShiftI := Interval.sub
            (Interval.add (Interval.scaleNonneg (p.n : Rat) logXi) logSigmaE)
            (Interval.scaleNonneg ((p.n + 1 : Nat) : Rat) logQ)
          let dBlkI : Interval := ⟨(dLo : Rat), (dHi : Rat)⟩
          let logVolBlk := Interval.add logQ (Interval.divPos cShiftI dBlkI prec)
          let log2PiE := Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec) (Interval.point 1)
          let rhsBlk := Interval.sub (Interval.sub logVolBlk (Interval.scaleNonneg (1 / 2) log2PiE)) logSigmaE
          let logDSmallHull : Interval :=
            ⟨(logDeltaInterval 40 prec).lo,
             max (logDeltaInterval 40 prec).lo (logDeltaInterval 2 prec).hi⟩
          if !(dSvp ≤ minSieveDimBlockCertLower dLo dHi logDSmallHull rhsBlk prec) then false
          else
            checkTwoStepAllBeta1Blocks dLo dHi dSvp prec targetBits sieveCostI rhsBlk 41
              ((dSvp - 41 + 16) / 16)

/-- Adaptive bisection over `[mLo, mHi]` for `certifyTwoStepAllBeta1MBlock`. -/
def certifyTwoStepAllBeta1Bisect (rawParams : LWEParams) (mLo mHi dSvp : Nat)
    (targetBits : Rat) (useD4f : Bool := false)
    (model : RedCostModel := .ADPS16 .classical) (prec : Nat := 16) : Nat → Bool
  | 0 =>
    certifyTwoStepAllBeta1MBlock rawParams mLo mHi dSvp targetBits useD4f model prec
  | fuel + 1 =>
    if certifyTwoStepAllBeta1MBlock rawParams mLo mHi dSvp targetBits useD4f model prec then true
    else if mHi ≤ mLo then false
    else
      let mid := (mLo + mHi) / 2
      certifyTwoStepAllBeta1Bisect rawParams mLo mid dSvp targetBits useD4f model prec fuel &&
      certifyTwoStepAllBeta1Bisect rawParams (mid + 1) mHi dSvp targetBits useD4f model prec fuel

/-- Verifies a contiguous partition `segments` of `[curM, mEnd]` into `(mLo, mHi, segDSvp)` blocks
for `certifyTwoStepAllBeta1Bisect` (zero pinned `betaStop`!). -/
def certifyTwoStepAllBeta1Segments (rawParams : LWEParams) (curM mEnd : Nat)
    (segments : List (Nat × Nat × Nat)) (targetBits : Rat)
    (useD4f : Bool := false) (model : RedCostModel := .ADPS16 .classical)
    (prec : Nat := 16) : Bool :=
  match segments with
  | [] => decide (curM > mEnd)
  | (mLo, mHi, segDSvp) :: rest =>
    if mLo != curM || mHi < mLo || mHi > mEnd then false
    else if !certifyTwoStepAllBeta1Bisect rawParams mLo mHi segDSvp targetBits useD4f model prec 8 then false
    else certifyTwoStepAllBeta1Segments rawParams (mHi + 1) mEnd rest targetBits useD4f model prec

/-- **All-`β₁ ≥ 2` Multi-Tour Sample-Unbounded (`∀ m ≥ 1, ∀ beta1 ≥ 2`) Two-Step Checker (`decide +kernel`)**:
Certifies across EVERY sample count `m ≥ 1` and EVERY pre-sieve BKZ blocksize `beta1 ≥ 2`
(with zero existential/pinned `betaStop`!) that:
- For `beta1 ≤ 40` (including LLL `beta1 = 2`), any final sieve `k ≥ md(δ(beta1))` costs `≥ targetBits`;
- For `beta1 ≥ 41`, either any final sieve `k ≥ md(δ(beta1))` alone costs `≥ targetBits`, OR running
  BKZ-`beta1` + final sieve `k ≥ md(δ(beta1))` (or BKZ-`beta1` alone when `beta1 ≥ m + n + 1`)
  costs `≥ targetBits`! -/
def certifyTwoStepAllBeta1 (rawParams : LWEParams) (mCut : Nat)
    (segments : List (Nat × Nat × Nat)) (tailDSvp : Nat)
    (targetBits : Rat) (useD4f : Bool := false)
    (model : RedCostModel := .ADPS16 .classical) (prec : Nat := 16) : Bool :=
  let p := rawParams.normalize prec
  match p.m with
  | some mLim =>
    if mLim == 0 then false
    else certifyTwoStepAllBeta1Segments rawParams 1 mLim segments targetBits useD4f model prec
  | none =>
    if mCut == 0 then false
    else
      certifyTwoStepAllBeta1Segments rawParams 1 (mCut - 1) segments targetBits useD4f model prec &&
      certifyTwoStepLargeMTail rawParams mCut (tailDSvp - 1) tailDSvp targetBits useD4f model prec

/-- Fast witness builder producing `(mCut, segments3, tailDSvp)` verified by
`certifyTwoStepAllBeta1` (projecting `(mLo, mHi, dSvp)` from `buildTwoStepUnboundedWitness`
and verifying via `certifyTwoStepAllBeta1`). -/
def buildTwoStepAllBeta1Witness (rawParams : LWEParams) (targetBits : Rat)
    (useD4f : Bool := false) (model : RedCostModel := .ADPS16 .classical)
    (prec : Nat := 24) : Option (Nat × List (Nat × Nat × Nat) × Nat) :=
  match buildTwoStepUnboundedWitness rawParams targetBits useD4f model prec with
  | none => none
  | some (mCut, segs, _, tailDSvp) =>
    let raw3 := segs.map fun (mLo, mHi, _, ds) => (mLo, mHi, ds)
    let merged3 := raw3.foldr (fun cur acc =>
      match acc with
      | [] => [cur]
      | (nLo, nHi, nds) :: tl =>
        let (cLo, cHi, cds) := cur
        if cds == nds && cHi + 1 == nLo &&
            certifyTwoStepAllBeta1Bisect rawParams cLo nHi cds targetBits useD4f model prec 8 then
          (cLo, nHi, cds) :: tl
        else cur :: acc) []
    if certifyTwoStepAllBeta1 rawParams mCut merged3 tailDSvp targetBits useD4f model prec then
      some (mCut, merged3, tailDSvp)
    else if certifyTwoStepAllBeta1 rawParams mCut raw3 tailDSvp targetBits useD4f model prec then
      some (mCut, raw3, tailDSvp)
    else none

end FormalProof4FHE.LWE.Estimator.TwoStep
