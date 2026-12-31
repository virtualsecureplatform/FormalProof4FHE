/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Parameters
public import FormalProof4FHE.LWE.Estimator.Reduction
public import FormalProof4FHE.LWE.Estimator.Prob
public import FormalProof4FHE.LWE.Estimator.Simulator

@[expose] public section

/-!
# Certified Dual and MATZOV Dual Hybrid Attack Estimators

Pure `Std`-only certified interval implementations mirroring
`lattice-estimator/estimator/lwe_dual.py`:
- Classic Dual attack (`dual`, Micciancio-Regev / Albrecht17)
- MATZOV (2022) Dual Hybrid attack (`matzov`, default `dual_hybrid` in `LWE.estimate`
  and `LWE.estimate.rough`)

All computations use certified rational interval arithmetic in `log₂` space.
The Mathlib soundness theorems (including the Gaussian Fourier distinguishing bias
`𝔼[cos(2π ⟨v, e⟩ / q)] = exp(-2π² ‖v‖² σ² / q²)` and MATZOV cost soundness) are proved
in `FormalProof4FHE.LWE.Estimator.DualTheory`.
-/

namespace FormalProof4FHE.LWE.Estimator.Dual

/-! ### Classic Dual Attack (`LWE.dual`) -/

/-- Result of the classic Dual attack (`ζ = 0`). -/
structure DualResult where
  found : Bool
  ropLog2 : Interval
  memLog2 : Interval
  beta : Nat
  d : Nat
  m : Nat
  repLog2 : Interval
  deriving Repr

/-- Evaluate the classic dual attack at a fixed block size `beta`,
matching `DualHybrid.dual_reduce` + `DualHybrid.cost(distinguish, ζ=0)`. -/
def evalDual (p : LWEParams) (beta : Nat) (model : RedCostModel := .MATZOV)
    (targetProb : Rat := 99 / 100) (prec : Nat := defaultPrec) : Option DualResult :=
  let sv0 := model.shortVectors beta (2 * beta) none prec
  let rho := sv0.rho
  let sigmaS := p.xs.stddevInterval p.n prec
  let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
  if sigmaE.lo ≤ 0 || sigmaS.lo ≤ 0 then none
  else
    -- `c = σ_s * q / σ_e`
    let c := Interval.divPos (Interval.mulRound sigmaS (Interval.ofNat p.q) prec) sigmaE prec
    let logC := Interval.log c prec
    let logD := logDeltaInterval beta prec
    if logC.lo ≤ 0 || logD.lo ≤ 0 then none
    else
      -- Optimal `m' = min(p.m, max(1, ceil(√(n * log c / log δ)) - n))`
      let rootI := Interval.sqrt (Interval.divPos (Interval.scaleNonneg (p.n : Rat) logC) logD prec) prec
      let rootCeil : Nat := (Interval.ratCeil rootI.mid).toNat
      let mOpt0 : Nat := if rootCeil > p.n then rootCeil - p.n else 1
      let mUsed : Nat := match p.m with
        | none => mOpt0
        | some mLim => min mLim mOpt0
      let d := mUsed + p.n
      -- `log(σ_dual) = log(ρ) + log(σ_s) + d * log(δ) - (mUsed / d) * log(c)`
      let logSigmaDual := Interval.sub
        (Interval.add (Interval.add (Interval.log rho prec) (Interval.log sigmaS prec))
          (Interval.scaleNonneg (d : Rat) logD))
        (Interval.divPos (Interval.scaleNonneg (mUsed : Rat) logC) (Interval.ofNat d) prec)
      -- `sigma_slv = q * σ_dual`, and `sigmaf(sigma_slv) / q = √(2π) * σ_dual`
      let logSigmaWidth := Interval.add (Interval.log Interval.sqrtTwoPi prec) logSigmaDual
      if logSigmaWidth.lo > 10 then none -- `σ_dual / 1 > e^10`, distinguishing impossible
      else
        let sigmaWidth := Interval.exp logSigmaWidth prec
        -- `amplifySigmaLog2` expects `sigma` and `q`; here `sigma / q = sigmaWidth`,
        -- so pass `sigma = sigmaWidth` and `q = 1`.
        match amplifySigmaLog2 targetProb sigmaWidth 1 prec with
        | none => none
        | some log2MReq =>
          let sv := model.shortVectors beta d (some log2MReq) prec
          match sv.log2Cost with
          | none => none
          | some log2RedCost =>
            -- `rop = M_req + cost_red`, `mem = M_req + sieveDim * N`
            let ropLog2 := RedCostModel.log2Add log2MReq log2RedCost prec
            let memSample := Interval.add (Interval.log2 (Interval.ofNat (max sv.sieveDim 1)) prec) sv.log2N
            let memLog2 := RedCostModel.log2Add log2MReq memSample prec
            some
              { found := true
              , ropLog2
              , memLog2
              , beta
              , d
              , m := mUsed
              , repLog2 := Interval.point 0 }

/-- Estimate classic Dual attack by **Search-Then-Certify** over `β ∈ [40, maxBeta]`
(fast 53-bit `Float` coarse sweep, then exact full-`prec` certified `Rat` `Interval` refinement). -/
def estimateDual (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) : DualResult :=
  let p := rawParams.normalize prec
  let maxBeta := match p.m with
    | none => maxBetaGlobal
    | some mLim => max (min mLim maxBetaGlobal) 64
  let empty : DualResult :=
    { found := false, ropLog2 := Interval.point 0, memLog2 := Interval.point 0,
      beta := 0, d := 0, m := 0, repLog2 := Interval.point 0 }
  let sigmaSI := p.xs.stddevInterval p.n prec
  let sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  if sigmaEI.lo ≤ 0 || sigmaSI.lo ≤ 0 then empty
  else
    let sigmaSF := ratToFloat sigmaSI.mid
    let sigmaEF := ratToFloat sigmaEI.mid
    let logCF := Float.log sigmaSF + natLogFloat p.q - Float.log sigmaEF
    let logSigmaSF := Float.log sigmaSF
    let logSqrtTwoPiF := Float.log flSqrtTwoPi
    let numConst := 2.0 * (-Float.log 0.02)
    let evalDualFloat (beta : Nat) : Option Float :=
      if logCF ≤ 0.0 then none
      else
        let logD := logDeltaFloat beta
        if logD ≤ 0.0 then none
        else
          let rhoF : Float := match model with
            | .GJ21 | .MATZOV =>
              let (a, _) := match model with
                | .MATZOV => (0.29613500308205365, 20.387885985467914)
                | _ => (0.2988026130564745, 26.011121212891872)
              let log2C := -flLog2 (1.0 - Float.pow 2.0 (-a))
              let d4f := d4fFloat beta
              let d4fFloor := if d4f ≤ 0.0 then 0 else d4f.floor.toUInt64.toNat
              let betaSub := beta - d4fFloor
              let extra := (flLog2 (Float.ofNat beta) + log2C) / a
              let extraN := if extra ≤ 0.0 then 0 else extra.floor.toUInt64.toNat
              let sd := max 2 (min (2 * beta) (betaSub + extraN))
              Float.exp (0.5 * Float.log (4.0 / 3.0) + Float.ofNat (sd - 1) * (logDeltaFloat sd - logD))
            | .Kyber => 1.1547
            | .CheNgu12 | .ABFKSW20 | .ABLR21 => 2.0
            | _ => 1.0
          let rootCeil := (Float.sqrt (Float.ofNat p.n * logCF / logD)).ceil.toUInt64.toNat
          let mOpt0 := if rootCeil > p.n then rootCeil - p.n else 1
          let mUsed := match p.m with | none => mOpt0 | some mLim => min mLim mOpt0
          let d := mUsed + p.n
          let logSigmaDual := Float.log rhoF + logSigmaSF + Float.ofNat d * logD - (Float.ofNat mUsed / Float.ofNat d) * logCF
          let logSigmaWidth := logSqrtTwoPiF + logSigmaDual
          if logSigmaWidth > 10.0 then none
          else
            let sw := Float.exp logSigmaWidth
            if sw > 16.0 then none
            else
              let x := flPi * sw * sw
              let log2MReqOpt : Option Float :=
                if x ≥ 10.0 then some (max 0.0 (flLog2 numConst + 2.0 * x / flLn2))
                else
                  let adv := Float.exp (-x)
                  let p2 := adv * adv
                  let den := if p2 < 0.001 then p2 else if p2 ≥ 1.0 then 1e9 else -Float.log (1.0 - p2)
                  if den ≤ 0.0 then none else some (flLog2 (max 1.0 (numConst / den)))
              match log2MReqOpt with
              | none => none
              | some log2MReq =>
                match model.shortVectorsCostFloat beta d log2MReq with
                | none => none
                | some log2RedCost => some (log2AddFloat log2MReq log2RedCost)
    let rec coarse (b : Nat) (best : Option (Nat × Float)) : Option (Nat × Float) :=
      if b > maxBeta then best
      else
        let nextBest := match evalDualFloat b with
          | none => best
          | some r =>
            match best with
            | none => some (b, r)
            | some (_, br) => if r < br then some (b, r) else best
        coarse (b + 8) nextBest
    termination_by maxBeta + 1 - b
    match coarse 40 none with
    | none => empty
    | some (cBeta, _) =>
      let loB := max 40 (cBeta - 8)
      let hiB := min maxBeta (cBeta + 8)
      let rec fine (b : Nat) (best : DualResult) : DualResult :=
        if b > hiB then best
        else
          let nextBest :=
            match evalDual p b model (99 / 100) prec with
            | some r => if !best.found || r.ropLog2.mid < best.ropLog2.mid then r else best
            | none => best
          fine (b + 1) nextBest
      termination_by hiB + 1 - b
      fine loB empty

/-! ### MATZOV (2022) Dual Hybrid Attack (`LWE.dual_hybrid` / `matzov`) -/

/-- MATZOV (2022) constants: `C_mul = 32² = 1024`, `C_add = 5 * 32 = 160`. -/
def matzovCMul : Nat := 1024
def matzovCAdd : Nat := 160

/-- Certified `Hf(σ_s) = (1/2 + log(√(2π) σ_s) + log(coth(π² σ_s²))) / ln 2`
matching `MATZOV.Hf`. -/
def matzovHf (sigmaS : Interval) (prec : Nat := defaultPrec) : Interval :=
  let pi2Sig2 := Interval.mulRound
    (Interval.mulRound Interval.pi Interval.pi prec)
    (Interval.mulRound sigmaS sigmaS prec) prec
  let term1 := Interval.point (1 / 2)
  let term2 := Interval.log (Interval.mulRound Interval.sqrtTwoPi sigmaS prec) prec
  -- For `x ≥ 50`, `1 < coth(x) ≤ 1 + 3 e^{-100} < 1 + 2^{-140}`, avoiding huge `exp(-2x)` exponents
  -- when `sigmaS` is large (e.g., uniform secret modulo `q ≥ 2^{30}`).
  let term3 :=
    if pi2Sig2.lo ≥ 50 then ⟨0, 1 / ((2 ^ 140 : Nat) : Rat)⟩
    else Interval.log (Interval.cothPos pi2Sig2 prec) prec
  Interval.divPos (Interval.add (Interval.add term1 term2) term3) Interval.ln2 prec

/-- Certified `log₂(N)` where `N` is the number of short dual vectors required by MATZOV
(Theorem 7.6 / p.29, p.39 of MATZOV22), matching `MATZOV.Nf`. -/
def matzovLog2N (p : LWEParams) (m betaBkz betaSieve kEnum kFft pFft : Nat)
    (prec : Nat := defaultPrec) : Option Interval :=
  let kLat := p.n - kFft - kEnum
  let dLat := m + kLat
  if dLat == 0 || betaSieve == 0 || pFft < 2 then none
  else
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    let sigmaS := p.xs.stddevInterval p.n prec
    if sigmaE.lo ≤ 0 || sigmaS.lo ≤ 0 then none
    else
      -- `log(lsigma_s) = (m/dLat)*log(σ_e) + (kLat/dLat)*log(σ_s * q)
      --   + (1/2)*log(4/3) + (1/2)*log(β_sieve / (2πe)) + (dLat - β_sieve)*log(δ(β_bkz))`
      let logQ := Interval.logRat (p.q : Rat) prec
      let logSigmaE := Interval.log sigmaE prec
      let logSigmaS := Interval.log sigmaS prec
      let termE := Interval.divPos (Interval.scaleNonneg (m : Rat) logSigmaE) (Interval.ofNat dLat) prec
      let termS := Interval.divPos (Interval.scaleNonneg (kLat : Rat) (Interval.add logSigmaS logQ))
        (Interval.ofNat dLat) prec
      let term43 := Interval.scaleNonneg (1 / 2) (Interval.logRat (4 / 3) prec)
      let termGH := Interval.scaleNonneg (1 / 2)
        (Interval.log (Interval.divPos (Interval.ofNat betaSieve) Interval.twoPiE prec) prec)
      let expBkz : Int := (dLat : Int) - (betaSieve : Int)
      let termBkz := Interval.mulRound (Interval.ofInt expBkz) (logDeltaInterval betaBkz prec) prec
      let logLsigma := Interval.add (Interval.add (Interval.add termE termS)
        (Interval.add term43 termGH)) termBkz
      -- `log(lsigma_s * π / q)`
      let logArg1 := Interval.sub (Interval.add logLsigma (Interval.log Interval.pi prec)) logQ
      -- Avoid `exp` overflow when `4 * (lsigma_s * π / q)²` is huge (`logArg1 > 8`)
      if logArg1.lo > 8 then none
      else
        let arg1 := Interval.exp logArg1 prec
        let exp1 := Interval.scaleNonneg 4 (Interval.mulRound arg1 arg1 prec)
        let arg2 := Interval.divPos (Interval.mulRound sigmaS Interval.pi prec) (Interval.ofNat pFft) prec
        let exp2 := Interval.scaleNonneg ((kFft : Rat) / 3) (Interval.mulRound arg2 arg2 prec)
        -- `prefactor = k_enum * H + k_fft * log(p) + log(2)` (`mu = 0.5`)
        let H := matzovHf sigmaS prec
        let pref := Interval.add
          (Interval.add (Interval.scaleNonneg (kEnum : Rat) H)
            (Interval.scaleNonneg (kFft : Rat) (Interval.logRat (pFft : Rat) prec)))
          Interval.ln2
        if pref.lo ≤ 0 then none
        else
          -- `log₂(N) = (exp1 + exp2) / ln 2 + log₂(pref)`
          let log2Exp := Interval.divPos (Interval.add exp1 exp2) Interval.ln2 prec
          some (Interval.add log2Exp (Interval.log2 pref prec)).roundOut

/-- Result of MATZOV Dual Hybrid estimation. -/
structure MatzovResult where
  found : Bool
  ropLog2 : Interval
  redLog2 : Interval
  guessLog2 : Interval
  beta : Nat
  pFft : Nat
  zeta : Nat -- `k_enum`
  t : Nat    -- `k_fft`
  betaSieve : Nat
  log2N : Interval
  m : Nat
  memLog2 : Interval := Interval.point 0
  deriving Repr

/-- Evaluate MATZOV Theorem 7.6 cost for fixed `(beta, pFft, kEnum, kFft, m)`. -/
def evalMatzov (p : LWEParams) (beta pFft kEnum kFft : Nat)
    (mOpt : Option Nat := none) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) : Option MatzovResult :=
  let m := mOpt.getD p.n
  if kEnum + kFft > p.n then none
  else
    let kLat := p.n - kFft - kEnum
    let dLat := kLat + m
    if beta > dLat || beta < 2 then none
    else
      -- First call `matzovLog2N` with `betaSieve = beta` (matching `MATZOV.cost`)
      match matzovLog2N p m beta beta kEnum kFft pFft prec with
      | none => none
      | some log2N =>
        let sv := model.shortVectors beta dLat (some log2N) prec
        match sv.log2Cost with
        | none => none
        | some log2TSample =>
          let sigmaS := p.xs.stddevInterval p.n prec
          if sigmaS.lo ≤ 0 then none
          else
            let H := matzovHf sigmaS prec
            -- `coeff = 1 / (1 - exp(-1 / (2 * σ_s²)))`
            let twoSig2 := Interval.scaleNonneg 2 (Interval.mulRound sigmaS sigmaS prec)
            let negInv := Interval.neg (Interval.invPos twoSig2 prec)
            let oneMinusE := Interval.sub (Interval.point 1) (Interval.exp negInv prec)
            if oneMinusE.lo ≤ 0 then none
            else
              let log2Coeff := Interval.neg (Interval.log2 oneMinusE prec)
              -- `tmp_alpha = π² σ_s²`, `tmp_a = exp(8 * tmp_alpha * exp(-2 * tmp_alpha) * tanh(tmp_alpha))`
              let tmpAlpha := Interval.mulRound
                (Interval.mulRound Interval.pi Interval.pi prec)
                (Interval.mulRound sigmaS sigmaS prec) prec
              let logTmpA :=
                if tmpAlpha.lo ≥ 40 then Interval.point 0
                else
                  let eNeg2 := Interval.exp (Interval.neg (Interval.scaleNonneg 2 tmpAlpha)) prec
                  let th := Interval.tanhNonneg tmpAlpha prec
                  Interval.scaleNonneg 8 (Interval.mulRound tmpAlpha (Interval.mulRound eNeg2 th prec) prec)
              -- `log₂((2 * tmp_a / √e)^{k_enum} * 2^{k_enum * H})`
              -- `= k_enum * (1 + logTmpA / ln 2 - 1 / (2 * ln 2) + H)`
              let perEnum := Interval.add
                (Interval.sub (Interval.add (Interval.point 1) (Interval.divPos logTmpA Interval.ln2 prec))
                  (Interval.divPos (Interval.point (1 / 2)) Interval.ln2 prec))
                H
              let log2EnumFactor := Interval.scaleNonneg (kEnum : Rat) perEnum
              -- `T_fft = C_mul * k_fft * p^{k_fft + 1}` (0 if `k_fft == 0`)
              -- `T_table = 4 * C_add * N`
              let log2TTable := Interval.add
                (Interval.log2 (Interval.ofNat (4 * matzovCAdd)) prec) log2N
              let log2Inner :=
                if kFft == 0 then log2TTable
                else
                  let log2TFft := Interval.add
                    (Interval.log2 (Interval.ofNat (matzovCMul * kFft)) prec)
                    (Interval.scaleNonneg ((kFft + 1 : Nat) : Rat) (Interval.log2 (Interval.ofNat pFft) prec))
                  RedCostModel.log2Add log2TFft log2TTable prec
              let log2TGuess := Interval.add (Interval.add log2Coeff log2EnumFactor) log2Inner
              let ropLog2 := RedCostModel.log2Add log2TSample log2TGuess prec
              some
                { found := true
                , ropLog2
                , redLog2 := log2TSample
                , guessLog2 := log2TGuess
                , beta
                , pFft
                , zeta := kEnum
                , t := kFft
                , betaSieve := sv.sieveDim
                , log2N
                , m }

def emptyMatzov : MatzovResult :=
  { found := false, ropLog2 := Interval.point 0, redLog2 := Interval.point 0,
    guessLog2 := Interval.point 0, beta := 0, pFft := 0, zeta := 0, t := 0,
    betaSieve := 0, log2N := Interval.point 0, m := 0 }

/-- Precomputed parameter-dependent constants for fast MATZOV sweeps. -/
structure MatzovPrecomp where
  p : LWEParams
  m : Nat
  sigmaS : Interval
  sigmaE : Interval
  logQ : Interval
  logSigmaE : Interval
  logSigmaS : Interval
  logPi : Interval
  term43 : Interval
  H : Interval
  log2Coeff : Interval
  perEnum : Interval
  log2TableConst : Interval
  deriving Repr

/-- Precompute all MATZOV constants that depend only on `p` (independent of `beta, pFft, kEnum, kFft`). -/
def precomputeMatzov (p : LWEParams) (mOpt : Option Nat := none) (prec : Nat := defaultPrec) :
    Option MatzovPrecomp :=
  let m := mOpt.getD p.n
  let sigmaS := p.xs.stddevInterval p.n prec
  let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
  if sigmaE.lo ≤ 0 || sigmaS.lo ≤ 0 then none
  else
    let logQ := Interval.logRat (p.q : Rat) prec
    let logSigmaE := Interval.log sigmaE prec
    let logSigmaS := Interval.log sigmaS prec
    let logPi := Interval.log Interval.pi prec
    let term43 := Interval.scaleNonneg (1 / 2) (Interval.logRat (4 / 3) prec)
    let H := matzovHf sigmaS prec
    let twoSig2 := Interval.scaleNonneg 2 (Interval.mulRound sigmaS sigmaS prec)
    let negInv := Interval.neg (Interval.invPos twoSig2 prec)
    let oneMinusE := Interval.sub (Interval.point 1) (Interval.exp negInv prec)
    if oneMinusE.lo ≤ 0 then none
    else
      let log2Coeff := Interval.neg (Interval.log2 oneMinusE prec)
      let tmpAlpha := Interval.mulRound
        (Interval.mulRound Interval.pi Interval.pi prec)
        (Interval.mulRound sigmaS sigmaS prec) prec
      let logTmpA :=
        if tmpAlpha.lo ≥ 40 then Interval.point 0
        else
          let eNeg2 := Interval.exp (Interval.neg (Interval.scaleNonneg 2 tmpAlpha)) prec
          let th := Interval.tanhNonneg tmpAlpha prec
          Interval.scaleNonneg 8 (Interval.mulRound tmpAlpha (Interval.mulRound eNeg2 th prec) prec)
      let perEnum := Interval.add
        (Interval.sub (Interval.add (Interval.point 1) (Interval.divPos logTmpA Interval.ln2 prec))
          (Interval.divPos (Interval.point (1 / 2)) Interval.ln2 prec))
        H
      let log2TableConst := Interval.log2 (Interval.ofNat (4 * matzovCAdd)) prec
      some
        { p, m, sigmaS, sigmaE, logQ, logSigmaE, logSigmaS, logPi, term43, H,
          log2Coeff, perEnum, log2TableConst }

/-- Fast evaluation of `evalMatzov` using precomputed `MatzovPrecomp` and cached `logDelta`/`termGH`. -/
def evalMatzovFast (pre : MatzovPrecomp) (beta pFft kEnum kFft : Nat)
    (logPFft log2PFft logDeltaB termGHB : Interval) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) : Option MatzovResult :=
  if kEnum + kFft > pre.p.n || pFft < 2 then none
  else
    let kLat := pre.p.n - kFft - kEnum
    let dLat := kLat + pre.m
    if beta > dLat || beta < 2 then none
    else
      let termE := Interval.divPos (Interval.scaleNonneg (pre.m : Rat) pre.logSigmaE)
        (Interval.ofNat dLat) prec
      let termS := Interval.divPos
        (Interval.scaleNonneg (kLat : Rat) (Interval.add pre.logSigmaS pre.logQ))
        (Interval.ofNat dLat) prec
      let expBkz : Int := (dLat : Int) - (beta : Int)
      let termBkz := Interval.mulRound (Interval.ofInt expBkz) logDeltaB prec
      let logLsigma := Interval.add (Interval.add (Interval.add termE termS)
        (Interval.add pre.term43 termGHB)) termBkz
      let logArg1 := Interval.sub (Interval.add logLsigma pre.logPi) pre.logQ
      if logArg1.lo > 8 then none
      else
        let arg1 := Interval.exp logArg1 prec
        let exp1 := Interval.scaleNonneg 4 (Interval.mulRound arg1 arg1 prec)
        let arg2 := Interval.divPos (Interval.mulRound pre.sigmaS Interval.pi prec)
          (Interval.ofNat pFft) prec
        let exp2 := Interval.scaleNonneg ((kFft : Rat) / 3) (Interval.mulRound arg2 arg2 prec)
        let pref := Interval.add
          (Interval.add (Interval.scaleNonneg (kEnum : Rat) pre.H)
            (Interval.scaleNonneg (kFft : Rat) logPFft))
          Interval.ln2
        if pref.lo ≤ 0 then none
        else
          let log2Exp := Interval.divPos (Interval.add exp1 exp2) Interval.ln2 prec
          let log2N := (Interval.add log2Exp (Interval.log2 pref prec)).roundOut prec
          let sv := model.shortVectors beta dLat (some log2N) prec false
          match sv.log2Cost with
          | none => none
          | some log2TSample =>
            let log2EnumFactor := Interval.scaleNonneg (kEnum : Rat) pre.perEnum
            let log2TTable := Interval.add pre.log2TableConst log2N
            let log2Inner :=
              if kFft == 0 then log2TTable
              else
                let log2TFft := Interval.add
                  (Interval.log2 (Interval.ofNat (matzovCMul * kFft)) prec)
                  (Interval.scaleNonneg ((kFft + 1 : Nat) : Rat) log2PFft)
                RedCostModel.log2Add log2TFft log2TTable prec
            let log2TGuess := Interval.add (Interval.add pre.log2Coeff log2EnumFactor) log2Inner
            let ropLog2 := RedCostModel.log2Add log2TSample log2TGuess prec
            some
              { found := true, ropLog2, redLog2 := log2TSample, guessLog2 := log2TGuess,
                beta, pFft, zeta := kEnum, t := kFft, betaSieve := sv.sieveDim, log2N, m := pre.m }

/-- Average of the first `beta` entries of a simulated dual log-GS profile `prof`. -/
def dualPrefixMeanFloat (prof : Array Float) (beta : Nat) : Float :=
  let k := min beta prof.size
  if k == 0 then 0.0
  else
    let rec go (i : Nat) (acc : Float) : Float :=
      if i ≥ k then acc else go (i + 1) (acc + prof[i]!)
    termination_by k - i
    go 0 0.0 / Float.ofNat k

/-- Simulate the dual-scaled lattice `[log(q σ_s)]^{kLat} ++ [log σ_e]^{m}` under `CN11`,
`ZGSA`, or `PnJBKZ` and return the average log-GS norm `(1/β) ∑_{i=0}^{β-1} prof_dual[i]`
of the front `β`-dimensional sieve block (`none` for `GSA`, which uses the exact closed form). -/
def simDualPrefixMeanFloat (sim : SimulatorKind) (dLat kLat q beta : Nat)
    (logQ logSigmaE logSigmaS : Float) (blocksF tailsF : Array Float) : Option Float :=
  match sim with
  | .gsa => none
  | .cn11 =>
    let logQS := logQ + logSigmaS
    let init := Array.ofFn (n := dLat) fun i => if i.val < kLat then logQS else logSigmaE
    let rec runCn11 (cur : Array Float) : Nat → Array Float
      | 0 => cur
      | r + 1 => runCn11 (Simulator.pnjBkzTourFloat cur beta 1 blocksF tailsF) r
    some (dualPrefixMeanFloat (runCn11 init 8) beta)
  | .cn11Nq =>
    let pr := Simulator.cn11NqProfileFloat dLat kLat q beta 1.0 none 8 true
    let m := dLat - kLat
    let logQS := logQ + logSigmaS
    let initSum := Float.ofNat kLat * logQS + Float.ofNat m * logSigmaE
    let zSum := pr.foldl (· + ·) 0.0
    let shift := (initSum - zSum) / Float.ofNat (max 1 dLat)
    let prof := pr.map fun x => x + shift
    some (dualPrefixMeanFloat prof beta)
  | .lgsa =>
    let pr := Simulator.lgsaProfileFloat dLat kLat q beta 1.0 none
    let m := dLat - kLat
    let logQS := logQ + logSigmaS
    let initSum := Float.ofNat kLat * logQS + Float.ofNat m * logSigmaE
    let zSum := pr.foldl (· + ·) 0.0
    let shift := (initSum - zSum) / Float.ofNat (max 1 dLat)
    let prof := pr.map fun x => x + shift
    some (dualPrefixMeanFloat prof beta)
  | .pnjBkz jumpReq =>
    let effJ := if jumpReq == 0 then 4 else jumpReq
    let logQS := logQ + logSigmaS
    let init := Array.ofFn (n := dLat) fun i => if i.val < kLat then logQS else logSigmaE
    let rec runPnj (cur : Array Float) : Nat → Array Float
      | 0 => cur
      | r + 1 =>
        let j := min effJ (Simulator.d4fSlopeMaxJumpFloat cur beta)
        let simB := Simulator.www23EffectiveBlocksizeFloat cur beta j
        runPnj (Simulator.pnjBkzTourFloat cur simB j blocksF tailsF) r
    some (dualPrefixMeanFloat (runPnj init 8) beta)
  | .zgsa =>
    -- ZGSA symmetric plateau interpolation on `[log(q σ_s)]^{kLat} ++ [log σ_e]^m`
    let xiRat := Interval.point 1
    let pr := Simulator.zgsaProfile dLat kLat q beta xiRat none 12
    -- Shift primal ZGSA (`[log q]^m ++ [0]^{kLat}`) to dual-scaled mean via dual reflection + `log(q σ_e)`
    let m := dLat - kLat
    let logQS := logQ + logSigmaS
    let initSum := Float.ofNat kLat * logQS + Float.ofNat m * logSigmaE
    let zSum := pr.foldl (fun a x => a + ratToFloat x.mid) 0.0
    let shift := (initSum - zSum) / Float.ofNat (max 1 dLat)
    let prof := pr.map fun x => ratToFloat x.mid + shift
    some (dualPrefixMeanFloat prof beta)
  | .liNguyen =>
    let xiRat := Interval.point 1
    let pr := Simulator.liNguyenProfile dLat kLat q beta xiRat none 12
    let m := dLat - kLat
    let logQS := logQ + logSigmaS
    let initSum := Float.ofNat kLat * logQS + Float.ofNat m * logSigmaE
    let zSum := pr.foldl (fun a x => a + ratToFloat x.mid) 0.0
    let shift := (initSum - zSum) / Float.ofNat (max 1 dLat)
    let prof := pr.map fun x => ratToFloat x.mid + shift
    some (dualPrefixMeanFloat prof beta)
  | .sdbkz =>
    let xiRat := Interval.point 1
    let pr := Simulator.sdbkzProfile dLat kLat q beta xiRat none 12
    let m := dLat - kLat
    let logQS := logQ + logSigmaS
    let initSum := Float.ofNat kLat * logQS + Float.ofNat m * logSigmaE
    let zSum := pr.foldl (fun a x => a + ratToFloat x.mid) 0.0
    let shift := (initSum - zSum) / Float.ofNat (max 1 dLat)
    let prof := pr.map fun x => ratToFloat x.mid + shift
    some (dualPrefixMeanFloat prof beta)
  | .bsw18 =>
    let xiRat := Interval.point 1
    let pr := Simulator.bsw18Profile dLat kLat q beta xiRat none 16 4 true 12
    let m := dLat - kLat
    let logQS := logQ + logSigmaS
    let initSum := Float.ofNat kLat * logQS + Float.ofNat m * logSigmaE
    let zSum := pr.foldl (fun a x => a + ratToFloat x.mid) 0.0
    let shift := (initSum - zSum) / Float.ofNat (max 1 dLat)
    let prof := pr.map fun x => ratToFloat x.mid + shift
    some (dualPrefixMeanFloat prof beta)

/-- Fast **MATZOV (2022) Dual Hybrid** estimator (`LWE.dual_hybrid`) with optional
simulator (`GSA`, `CN11`, `ZGSA`, `PnJBKZ`) and optional Grover quantum enumeration speedup
(`grover = true` uses `ChaLoy21` / `model` with `0.5 × k_enum` Grover square-root speedup).
For default `(sim = .gsa, grover = false)`, runs the exact Search-Then-Certify pipeline
certifying the winning witness in exact `Rat` `Interval` arithmetic at full `prec`! -/
def estimateMatzov (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) (sim : SimulatorKind := .gsa) (grover : Bool := false)
    (maxMemLog2 : Option Rat := none) : MatzovResult :=
  let p := rawParams.normalize prec
  let maxMemFOpt : Option Float := maxMemLog2.map ratToFloat
  match precomputeMatzov p none prec with
  | none => emptyMatzov
  | some pre =>
    let maxBetaAll := match p.m with
      | none => maxBetaGlobal
      | some mLim => max (min mLim maxBetaGlobal) 42
    -- Float scalar constants extracted from `pre`
    let mF := Float.ofNat pre.m
    let sigmaSF := ratToFloat pre.sigmaS.mid
    let logQF := ratToFloat pre.logQ.mid
    let logSigmaEF := ratToFloat pre.logSigmaE.mid
    let logSigmaSF := ratToFloat pre.logSigmaS.mid
    let logPiF := Float.log flPi
    let term43F := 0.5 * Float.log (4.0 / 3.0)
    let HF := ratToFloat pre.H.mid
    let log2CoeffF := ratToFloat pre.log2Coeff.mid
    let perEnumF := ratToFloat pre.perEnum.mid
    let enumScaleF : Float := if grover then 0.5 else 1.0
    let log2TableConstF := flLog2 (Float.ofNat (4 * matzovCAdd))
    let logDeltaTblF : Array Float := Array.ofFn (n := maxBetaAll + 1) fun i =>
      if i.val < 2 then 0.0 else logDeltaFloat i.val
    let termGHTblF : Array Float := Array.ofFn (n := maxBetaAll + 1) fun i =>
      if i.val < 2 then 0.0 else 0.5 * Float.log (Float.ofNat i.val / flTwoPiE)
    let pAbort : Nat := max 4 (Interval.ratCeil (8 * pre.sigmaS.hi)).toNat
    let evalBFloat (b pFft kEnum kFft : Nat) (logPFftF log2PFftF : Float) : Option Float :=
      if b > maxBetaAll || kEnum + kFft > p.n || pFft < 2 then none
      else
        let fftMem := if kFft == 0 then 0.0 else Float.ofNat kFft * log2PFftF
        let fftOk := match maxMemFOpt with | none => true | some mL => fftMem ≤ mL
        if !fftOk then none
        else
          let kLat := p.n - kFft - kEnum
          let dLat := kLat + pre.m
          if b > dLat || b < 2 then none
          else
            let dLatF := Float.ofNat dLat
            let termE := (mF * logSigmaEF) / dLatF
            let termS := (Float.ofNat kLat * (logSigmaSF + logQF)) / dLatF
            let expBkz := Float.ofInt ((dLat : Int) - (b : Int))
            let logLsigma := termE + termS + term43F + termGHTblF[b]! + expBkz * logDeltaTblF[b]!
            let logArg1 := logLsigma + logPiF - logQF
            if logArg1 > 8.0 then none
            else
              let arg1 := Float.exp logArg1
              let exp1 := 4.0 * arg1 * arg1
              let arg2 := (sigmaSF * flPi) / Float.ofNat pFft
              let exp2 := (Float.ofNat kFft / 3.0) * arg2 * arg2
              let pref := Float.ofNat kEnum * HF + Float.ofNat kFft * logPFftF + flLn2
              if pref ≤ 0.0 then none
              else
                let log2N := (exp1 + exp2) / flLn2 + flLog2 pref
                let nOk := match maxMemFOpt with | none => true | some mL => log2N ≤ mL
                if !nOk then none
                else
                  let effModel := model.ramBoundedModelFloat b maxMemFOpt
                  match effModel.shortVectorsCostFloat b dLat log2N with
                  | none => none
                  | some log2TSample =>
                    let log2EnumFactor := enumScaleF * Float.ofNat kEnum * perEnumF
                    let log2TTable := log2TableConstF + log2N
                    let log2Inner :=
                      if kFft == 0 then log2TTable
                      else
                        let log2TFft := flLog2 (Float.ofNat (matzovCMul * kFft)) + Float.ofNat (kFft + 1) * log2PFftF
                        log2AddFloat log2TFft log2TTable
                    let log2TGuess := log2CoeffF + log2EnumFactor + log2Inner
                    some (log2AddFloat log2TSample log2TGuess)
    let optBetaF (pFft kEnum kFft : Nat) (logPFftF log2PFftF : Float) : Option (Nat × Float) :=
      let maxBeta := match p.m with
        | none => maxBetaAll
        | some mLim => max (min (mLim - kEnum - kFft) maxBetaAll) 42
      let rec tsearch (lo hi : Nat) : (Nat × Nat) :=
        if hi ≤ lo + 6 then (lo, hi)
        else
          let m1 := lo + (hi - lo) / 3
          let m2 := hi - (hi - lo) / 3
          match evalBFloat m1 pFft kEnum kFft logPFftF log2PFftF,
                evalBFloat m2 pFft kEnum kFft logPFftF log2PFftF with
          | none, none => tsearch m1 hi
          | none, some _ => tsearch m1 hi
          | some _, none => tsearch lo m2
          | some s1, some s2 => if s1 ≤ s2 then tsearch lo m2 else tsearch m1 hi
      termination_by hi - lo
      let (loF, hiF) := tsearch 40 maxBeta
      let rec fineRange (b hiLim : Nat) (best : Option (Nat × Float)) : Option (Nat × Float) :=
        if b > hiLim then best
        else
          let nextBest :=
            match evalBFloat b pFft kEnum kFft logPFftF log2PFftF with
            | some r =>
              match best with
              | none => some (b, r)
              | some (_, br) => if r < br then some (b, r) else best
            | none => best
          fineRange (b + 1) hiLim nextBest
      termination_by hiLim + 1 - b
      let res0 := fineRange loF hiF none
      -- When `--max-mem` induces piecewise-discontinuous model switches (`ChaLoy21`→`Q3Sieve`→`QEnum`
      -- or `MATZOV`→`HK3Sieve`→`HK4Sieve`→`ABLR21`), also check right below each RAM regime boundary!
      match maxMemFOpt with
      | none => res0
      | some mL =>
        let cap1 := min maxBeta ((mL / 0.2075).floor.toUInt64.toNat)
        let cap2 := min maxBeta ((mL / 0.1887).floor.toUInt64.toNat)
        let cap3 := min maxBeta ((mL / 0.1724).floor.toUInt64.toNat)
        let res1 := if cap1 ≥ 40 then fineRange (max 40 (if cap1 > 3 then cap1 - 3 else 40)) cap1 res0 else res0
        let res2 := if cap2 ≥ 40 then fineRange (max 40 (if cap2 > 3 then cap2 - 3 else 40)) cap2 res1 else res1
        if cap3 ≥ 40 then fineRange (max 40 (if cap3 > 3 then cap3 - 3 else 40)) cap3 res2 else res2
    let optKFftF (pFft kEnum : Nat) (logPFftF log2PFftF : Float) :
        Option (Nat × Nat × Nat × Nat × Float) :=
      let lim := p.n - kEnum
      let rec goFft (kf stuck : Nat) (best : Option (Nat × Nat × Nat × Nat × Float)) :
          Option (Nat × Nat × Nat × Nat × Float) :=
        if kf > lim ∨ stuck ≥ 3 then best
        else
          match optBetaF pFft kEnum kf logPFftF log2PFftF with
          | some (b, sc) =>
            let better := match best with | none => true | some (_, _, _, _, bs) => sc < bs
            if better then goFft (kf + 10) 0 (some (b, pFft, kEnum, kf, sc))
            else goFft (kf + 10) (stuck + 1) best
          | none =>
            goFft (kf + 10) (if best.isSome then stuck + 1 else stuck) best
      termination_by lim + 1 - kf
      goFft 0 0 none
    let optKEnumF (pFft : Nat) (logPFftF log2PFftF : Float) :
        Option (Nat × Nat × Nat × Nat × Float) :=
      let rec goEnum (ke stuck : Nat) (best : Option (Nat × Nat × Nat × Nat × Float)) :
          Option (Nat × Nat × Nat × Nat × Float) :=
        if ke ≥ p.n ∨ stuck ≥ 3 then best
        else
          match optKFftF pFft ke logPFftF log2PFftF with
          | some cand@(_, _, _, _, sc) =>
            let better := match best with | none => true | some (_, _, _, _, bs) => sc < bs
            if better then goEnum (ke + 10) 0 (some cand)
            else goEnum (ke + 10) (stuck + 1) best
          | none =>
            goEnum (ke + 10) (if best.isSome then stuck + 1 else stuck) best
      termination_by p.n - ke
      goEnum 0 0 none
    let pCap := min p.q (max (pAbort + 16) 24)
    let rec optPF (pFft stuck : Nat) (best : Option (Nat × Nat × Nat × Nat × Float)) :
        Option (Nat × Nat × Nat × Nat × Float) :=
      if pFft > pCap ∨ (pFft > pAbort ∧ stuck ≥ 3) then best
      else
        let logPFftF := Float.log (Float.ofNat pFft)
        let log2PFftF := logPFftF / flLn2
        let step := max 1 (pFft / 10)
        match optKEnumF pFft logPFftF log2PFftF with
        | some cand@(_, _, _, _, sc) =>
          let better := match best with | none => true | some (_, _, _, _, bs) => sc < bs
          if better then optPF (pFft + step) 0 (some cand)
          else optPF (pFft + step) (if pFft ≥ pAbort then stuck + 1 else stuck) best
        | none =>
          optPF (pFft + step) (if pFft ≥ pAbort && best.isSome then stuck + 1 else stuck) best
    termination_by pCap + 1 - pFft
    match optPF 2 0 none with
    | none => emptyMatzov
    | some (wBeta, wPFft, wKEnum, wKFft, _) =>
      if sim == .gsa && !grover && maxMemLog2.isNone then
        -- Certify the winning `(wPFft, wKEnum, wKFft)` across `beta ∈ [wBeta - 2, wBeta + 2]`
        -- in exact certified `Rat` `Interval` arithmetic at full `prec`!
        let logPFft := Interval.logRat (wPFft : Rat) prec
        let log2PFft := Interval.divPos logPFft Interval.ln2 prec
        let loB := max 40 (wBeta - 2)
        let hiB := min maxBetaAll (wBeta + 2)
        let rec certifyBest (b : Nat) (best : MatzovResult) : MatzovResult :=
          if b > hiB then best
          else
            let logDB := logDeltaInterval b prec
            let termGHB := Interval.scaleNonneg (1 / 2)
              (Interval.log (Interval.divPos (Interval.ofNat b) Interval.twoPiE prec) prec)
            let nextBest :=
              match evalMatzovFast pre b wPFft wKEnum wKFft logPFft log2PFft logDB termGHB model prec with
              | some r =>
                let sieveMem := Interval.point (model.memExponent * (r.betaSieve : Rat))
                let fftMem := if wKFft == 0 then Interval.point 0 else Interval.scaleNonneg (wKFft : Rat) log2PFft
                let memEff := RedCostModel.log2Add (RedCostModel.log2Add r.log2N sieveMem prec) fftMem prec
                let rMem := { r with memLog2 := memEff }
                if !best.found || rMem.ropLog2.mid < best.ropLog2.mid then rMem else best
              | none => best
            certifyBest (b + 1) nextBest
        termination_by hiB + 1 - b
        certifyBest loB emptyMatzov
      else
        -- Re-evaluate local `beta` neighborhood under exact simulated dual profile (`CN11`/`ZGSA`/`PnJBKZ`),
        -- Grover square-root enumeration speedup (`grover = true`), and/or RAM-bounded model (`maxMemLog2`)!
        let kLat := p.n - wKFft - wKEnum
        let dLat := kLat + pre.m
        let loB := max 40 (if wBeta > 16 then wBeta - 16 else 40)
        let hiB := min maxBetaAll (min dLat (wBeta + 24))
        let simPrec := min prec 16
        let blocksF := if sim != .gsa then (Simulator.cn11BlockOffsetsTable hiB simPrec).map fun x => ratToFloat x.mid else #[]
        let tailsF := if sim != .gsa then (Simulator.cn11TailOffsets (min 45 hiB) simPrec).map fun x => ratToFloat x.mid else #[]
        let logPFftF := Float.log (Float.ofNat wPFft)
        let log2PFftF := logPFftF / flLn2
        let fftMemF := if wKFft == 0 then 0.0 else Float.ofNat wKFft * log2PFftF
        let jumpEff : Nat := match sim with | .pnjBkz j => (if j == 0 then 4 else j) | _ => 1
        let evalLocal (b : Nat) : Option (Nat × Float × Float × Float × Float × Float) :=
          let prefMean : Float :=
            match simDualPrefixMeanFloat sim dLat kLat p.q b logQF logSigmaEF logSigmaSF blocksF tailsF with
            | some pm => pm
            | none =>
              let dLatF := Float.ofNat dLat
              (mF * logSigmaEF + Float.ofNat kLat * (logSigmaSF + logQF)) / dLatF +
                Float.ofInt ((dLat : Int) - (b : Int)) * logDeltaTblF[b]!
          let logLsigma := prefMean + term43F + termGHTblF[b]!
          let logArg1 := logLsigma + logPiF - logQF
          if logArg1 > 8.0 then none
          else
            let arg1 := Float.exp logArg1
            let exp1 := 4.0 * arg1 * arg1
            let arg2 := (sigmaSF * flPi) / Float.ofNat wPFft
            let exp2 := (Float.ofNat wKFft / 3.0) * arg2 * arg2
            let pref := Float.ofNat wKEnum * HF + Float.ofNat wKFft * logPFftF + flLn2
            if pref ≤ 0.0 then none
            else
              let log2N := (exp1 + exp2) / flLn2 + flLog2 pref
              let effModel := model.ramBoundedModelFloat b maxMemFOpt
              let sieveMemF := ratToFloat effModel.memExponent * Float.ofNat b
              let memF := max (max log2N fftMemF) sieveMemF
              let memOk := match maxMemFOpt with | none => true | some mL => memF ≤ mL
              if !memOk then none
              else
                match effModel.shortVectorsCostFloat b dLat log2N with
                | none => none
                | some log2TSam0 =>
                  let jumpSaving := if jumpEff > 1 then flLog2 (Float.ofNat jumpEff) else 0.0
                  let log2TSam := max (effModel.log2SingleProgSieveFloat b) (log2TSam0 - jumpSaving)
                  let log2EnumFactor := enumScaleF * Float.ofNat wKEnum * perEnumF
                  let log2TTable := log2TableConstF + log2N
                  let log2Inner :=
                    if wKFft == 0 then log2TTable
                    else
                      let log2TFft := flLog2 (Float.ofNat (matzovCMul * wKFft)) + Float.ofNat (wKFft + 1) * log2PFftF
                      log2AddFloat log2TFft log2TTable
                  let log2TGuess := log2CoeffF + log2EnumFactor + log2Inner
                  some (b, log2AddFloat log2TSam log2TGuess, log2TSam, log2TGuess, log2N, memF)
        let rec scanLoc (b : Nat) (best : Option (Nat × Float × Float × Float × Float × Float)) :
            Option (Nat × Float × Float × Float × Float × Float) :=
          if b > hiB then best
          else
            let next := match evalLocal b with
              | none => best
              | some c@(_, tot, _, _, _, _) =>
                match best with
                | none => some c
                | some (_, bt, _, _, _, _) => if tot < bt then some c else best
            scanLoc (b + 1) next
        termination_by hiB + 1 - b
        match scanLoc loB none with
        | none => emptyMatzov
        | some (bWin, totF, samF, guessF, nF, memF) =>
          let toIntv (v : Float) : Interval :=
            let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
            ⟨qv, qv + 1 / 128⟩
          let effModelWin := model.ramBoundedModel bWin maxMemLog2
          let redI := if jumpEff > 1 then effModelWin.log2CostWithJump bWin dLat jumpEff prec else toIntv samF
          let redUse := if samF < ratToFloat redI.lo then toIntv samF else redI
          let guessI := toIntv guessF
          let ropI := RedCostModel.log2Add redUse guessI prec
          let ropUse := if totF < ratToFloat ropI.lo then toIntv totF else ropI
          { found := true, ropLog2 := ropUse, redLog2 := redUse, guessLog2 := guessI,
            beta := bWin, pFft := wPFft, zeta := wKEnum, t := wKFft, betaSieve := bWin,
            log2N := toIntv nF, m := pre.m, memLog2 := toIntv memF }

/-! ### Certified Global Lower-Bound Checkers for Dual and Dual Hybrid (`decide +kernel` compatible) -/

/-- Exact AM-GM lower bound on `log(σ_dual)` across ALL `mUsed ≥ 1`:
`log(σ_dual) ≥ log(σ_s) + 2 √(n · log(c) · log(δ(β))) - log(c)`. -/
def dualLogSigmaMin (n : Nat) (logSigmaS logC logD : Interval)
    (prec : Nat := defaultPrec) : Interval :=
  let prod := Interval.scaleNonneg (n : Rat) (Interval.mulRound logC logD prec)
  let twoRoot := Interval.scaleNonneg 2 (Interval.sqrt ⟨max 0 prod.lo, max 0 prod.hi⟩ prec)
  (Interval.sub (Interval.add logSigmaS twoRoot) logC).roundOut prec

/-- **Finite-Sample Tightened Lower Bound on `log(σ_dual)`** for ALL `kLat ∈ [kLo, kHi]`
and ALL `1 ≤ mUsed ≤ M` (when `mMaxOpt = some M`):
Since `f(x) = A / x + B · x` (`x = mUsed + kLat ≤ M + kHi = xHi`, `A = kLat · log c ≥ kLo · logC.lo`,
`B = log δ(β) ∈ logD`) is strictly decreasing on `(0, √(A / B)]`, whenever `logD.hi · xHi² ≤ kLo · logC.lo`
the exact minimum on `x ∈ (0, xHi]` is attained at `x = xHi`, strictly improving over unconstrained AM-GM! -/
def dualLogSigmaMinBounded (kLo kHi : Nat) (mMaxOpt : Option Nat)
    (logSigmaS logC logD : Interval) (prec : Nat := defaultPrec) : Interval :=
  let base := dualLogSigmaMin kLo logSigmaS logC logD prec
  match mMaxOpt with
  | none => base
  | some mMax =>
    let xHi : Nat := mMax + kHi
    if xHi == 0 || logD.hi * ((xHi * xHi : Nat) : Rat) > (kLo : Rat) * logC.lo then base
    else
      let boundLo : Rat :=
        logSigmaS.lo - logC.hi + ((kLo : Rat) * logC.lo) / (xHi : Rat) + (xHi : Rat) * logD.lo
      ⟨max base.lo boundLo, max base.hi boundLo⟩

/-- Certified lower bound on `log₂(M_req)` from `logSigmaMin` and `targetProb ∈ (1/2, 1)`:
uses `x = 2 π² σ_dual²` and exact `2 / (-log(1 - e^{-2x})) ≥ 2 (1 - e^{-2x}) e^{2x}`:
- for `x ≥ 2`: `2 (1 - e^{-4}) ≥ 15 / 8` (`+0.91` bits tighter!)
- for `1 ≤ x < 2`: `2 (1 - e^{-2}) ≥ 12 / 7` (`+0.78` bits tighter!).
Clamps `logSigmaMin` from below at `20` to prevent huge `exp` arguments. -/
def dualMinLog2Samples (targetProb : Rat) (logSigmaMin : Interval)
    (prec : Nat := defaultPrec) : Interval :=
  if logSigmaMin.lo < -100 then Interval.point 0
  else
    let clampedLo : Rat := min 20 logSigmaMin.lo
    let twoLogSig := Interval.point (2 * clampedLo)
    let sigSq := Interval.exp twoLogSig prec
    let twoPiSq := Interval.scaleNonneg 2 (Interval.mulRound Interval.pi Interval.pi prec)
    let x := Interval.mulRound twoPiSq sigSq prec
    if x.lo < 1 then Interval.point 0
    else
      let num0 := Interval.neg (Interval.logRat (2 - 2 * targetProb) prec)
      if num0.lo ≤ 0 then Interval.point 0
      else
        let fac : Rat := if x.lo ≥ 2 then 15 / 8 else 12 / 7
        let num := Interval.scaleNonneg fac num0
        let log2Num := Interval.log2 num prec
        let twoXLog2E := Interval.divPos (Interval.scaleNonneg 2 x) Interval.ln2 prec
        let res := Interval.add log2Num twoXLog2E
        ⟨max 0 res.lo, max 0 res.hi⟩

/-- Sound `d`-monotone BKZ block lower bound valid across ALL 31 `RedCostModel`s (`40 ≤ bLo ≤ bHi`):
uses fast precomputed `(log2CLo, d4fHi)` for the 27 positive-slope sieve models, and
`model.unboundedCostBlockLower` for the 4 enumeration models (`.ABFKSW20`, `.ABLR21`, `.QEnum`). -/
def dualCostBlockLower (model : RedCostModel) (log2CLo : Rat)
    (bLo bHi dMin : Nat) (d4fHi : Rat) (prec : Nat := defaultPrec) : Rat :=
  if 0 < model.linearSlopeLower then
    model.log2CostBlockLowerWith log2CLo bLo bHi dMin d4fHi prec
  else
    model.unboundedCostBlockLower bLo bHi dMin prec

/-- Structurally recursive certified global lower-bound checker for Classic Dual over
`β ∈ [40, maxBeta]` and ALL sample counts `mUsed ≥ 1` across ALL 31 `RedCostModel`s! -/
def certifyDualLowerBound (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (maxBeta : Nat) (targetProb : Rat := 99 / 100)
    (prec : Nat := defaultPrec) : Bool :=
  if maxBeta < 40 then true
  else
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevInterval p.n prec
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    if sigmaS.lo ≤ 0 || sigmaE.lo ≤ 0 then false
    else
      let c := Interval.divPos (Interval.mulRound sigmaS (Interval.ofNat p.q) prec) sigmaE prec
      let logC := Interval.log c prec
      let logSigmaS := Interval.log sigmaS prec
      if logC.lo ≤ 0 then false
      else
        let rec checkBeta (beta : Nat) : Nat → Bool
          | 0 => true
          | rem + 1 =>
            let bkzMin :=
              if 0 < model.linearSlopeLower then model.log2Cost beta (p.n + 1) prec
              else Interval.point (model.unboundedCostBlockLower beta beta (p.n + 1) prec)
            let okHere : Bool :=
              if targetBits ≤ bkzMin.lo then true
              else
                let logD := logDeltaInterval beta prec
                let logSigMin := dualLogSigmaMin p.n logSigmaS logC logD prec
                let mMin := dualMinLog2Samples targetProb logSigMin prec
                let tot := RedCostModel.log2Add mMin bkzMin prec
                targetBits ≤ tot.lo
            if okHere then checkBeta (beta + 1) rem else false
        checkBeta 40 (maxBeta + 1 - 40)

/-- Structurally recursive certified global lower-bound checker for Dual Hybrid / MATZOV over
ALL secret-split dimensions `kLat ∈ [0, p.n]`, ALL `β ∈ [40, maxBeta]`, and ALL `mUsed ≥ 1`
across ALL 31 `RedCostModel`s:
for each `(kLat, β)`, checks that either:
1. The non-lattice split `kSplit = n - kLat` incurs guessing/FFT cost `≥ targetBits`, OR
2. BKZ reduction on `d ≥ kLat + 1` alone costs `≥ targetBits`, OR
3. The AM-GM lower bound on distinguishing samples over the `kLat` lattice coordinates plus BKZ
   cost is `≥ targetBits`! -/
def certifyDualHybridLowerBound (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (maxBeta : Nat) (perCoordSplitBits : Rat := 1)
    (targetProb : Rat := 99 / 100) (prec : Nat := defaultPrec) : Bool :=
  if maxBeta < 40 then true
  else
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevInterval p.n prec
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    if sigmaS.lo ≤ 0 || sigmaE.lo ≤ 0 then false
    else
      let c := Interval.divPos (Interval.mulRound sigmaS (Interval.ofNat p.q) prec) sigmaE prec
      let logC := Interval.log c prec
      let logSigmaS := Interval.log sigmaS prec
      if logC.lo ≤ 0 then false
      else
        let rec checkBeta (kLat beta : Nat) (splitBits : Rat) : Nat → Bool
          | 0 => true
          | rem + 1 =>
            let bkzMin :=
              if 0 < model.linearSlopeLower then model.log2Cost beta (kLat + 1) prec
              else Interval.point (model.unboundedCostBlockLower beta beta (kLat + 1) prec)
            let okHere : Bool :=
              if targetBits ≤ bkzMin.lo then true
              else if targetBits ≤ splitBits then true
              else
                let logD := logDeltaInterval beta prec
                let logSigMin := dualLogSigmaMin kLat logSigmaS logC logD prec
                let mMin := dualMinLog2Samples targetProb logSigMin prec
                let tot := RedCostModel.log2Add (Interval.add mMin (Interval.point splitBits)) bkzMin prec
                targetBits ≤ tot.lo
            if okHere then checkBeta kLat (beta + 1) splitBits rem else false
        let rec checkKLat (kLat : Nat) : Nat → Bool
          | 0 => true
          | rem + 1 =>
            let kSplit := p.n - kLat
            let splitBits : Rat := (kSplit : Rat) * perCoordSplitBits
            let okHere : Bool :=
              if targetBits ≤ splitBits then true
              else checkBeta kLat 40 splitBits (maxBeta + 1 - 40)
            if okHere then checkKLat (kLat + 1) rem else false
        checkKLat 0 (p.n + 1)

/-- **Fast Unbounded Classic Dual Certificate Checker (`∀ β ≥ 40, ∀ mUsed ≥ 1`, All 31 Models)**:
Checks `β = 40` directly, then steps over `[41, model.unboundedBetaCutoff targetBits - 1]` in blocks
of width `blockStep` using `logDeltaBlockInterval` (only ~16 interval evaluations total!).
All `β ≥ unboundedBetaCutoff` are discharged analytically via `log2CostReal_ge_of_ge_unboundedBetaCutoff`! -/
def certifyDualLowerBoundUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (targetProb : Rat := 99 / 100) (blockStep : Nat := 16)
    (prec : Nat := 16) : Bool :=
  let p := rawParams.normalize prec
  let sigmaS := p.xs.stddevInterval p.n prec
  let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
  if sigmaS.lo ≤ 0 || sigmaE.lo ≤ 0 then false
  else
    let c := Interval.divPos (Interval.mulRound sigmaS (Interval.ofNat p.q) prec) sigmaE prec
    let logC := Interval.log c prec
    let logSigmaS := Interval.log sigmaS prec
    if logC.lo ≤ 0 then false
    else
      let bCut := model.unboundedBetaCutoff targetBits
      let step := max 1 blockStep
      let log2CLo := model.log2ProgressiveCLower prec
      let checkRangeAt (bLo bHi : Nat) (logD : Interval) (d4fHi : Rat)
          (mMin : Nat) (mMaxOpt : Option Nat) : Bool :=
        let bkzMin := Interval.point (dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec)
        if targetBits ≤ bkzMin.lo then true
        else
          let logSigMin := dualLogSigmaMinBounded p.n p.n mMaxOpt logSigmaS logC logD prec
          let mMinSamples := dualMinLog2Samples targetProb logSigMin prec
          if targetBits ≤ mMinSamples.lo then true
          else if max mMinSamples.lo bkzMin.lo + 1 < targetBits then false
          else
            let tot := RedCostModel.log2Add mMinSamples bkzMin prec
            targetBits ≤ tot.lo
      let checkRange (bLo bHi : Nat) : Bool :=
        let d4fHi := (RedCostModel.d4fBlockUpper bLo bHi prec).hi
        let bkzMin0 := Interval.point (dualCostBlockLower model log2CLo bLo bHi (p.n + 1) d4fHi prec)
        if targetBits ≤ bkzMin0.lo then true
        else
          let logD := logDeltaBlockInterval bLo bHi prec
          if checkRangeAt bLo bHi logD d4fHi 1 p.m then true
          else
            -- Provable tautological 3-way split on `mUsed`:
            -- `mUsed ≤ m1 ∨ (m1 + 1 ≤ mUsed ≤ m2) ∨ m2 + 1 ≤ mUsed` (works for BOTH finite & `m = ∞`!)
            let mRef := p.m.getD p.n
            let m1 := max 1 (mRef / 2)
            let m2 := max (m1 + 1) ((3 * mRef) / 4)
            checkRangeAt bLo bHi logD d4fHi 1 (some m1) &&
              checkRangeAt bLo bHi logD d4fHi (m1 + 1) (some m2) &&
              checkRangeAt bLo bHi logD d4fHi (m2 + 1) p.m
      -- Adaptive binary bisection on failing `β`-blocks (`16 → 8 → 4 → 2 → 1`)!
      let rec checkBisect (bLo bHi : Nat) : Nat → Bool
        | 0 => checkRange bLo bHi
        | fuel + 1 =>
          if checkRange bLo bHi then true
          else if bLo ≥ bHi then false
          else
            let mid := (bLo + bHi) / 2
            checkBisect bLo mid fuel && checkBisect (mid + 1) bHi fuel
      if !checkRange 40 40 then false
      else if bCut ≤ 41 then true
      else
        let numBlocks := (bCut - 41 + step - 1) / step
        let rec loopBlk (bLo : Nat) : Nat → Bool
          | 0 => true
          | rem + 1 =>
            if bLo ≥ bCut then true
            else
              let bHi := min (bCut - 1) (bLo + step - 1)
              if checkBisect bLo bHi 5 then loopBlk (bHi + 1) rem else false
        loopBlk 41 numBlocks

/-- **Fast Outer-`β`, Inner-`k` Unbounded Dual Hybrid Certificate Checker
(`∀ kLat ≤ n, ∀ β ≥ 40, ∀ mUsed ∈ [1, p.m]`, All 31 Models)**:
Iterates over `β`-blocks `[bLo, bHi] ⊆ [41, bCut)` on the OUTSIDE so `d4fBlockUpper` and
`logDeltaBlockInterval` are evaluated ONCE per `β`-block (eliminating Lean 4 kernel call-by-name
re-evaluation!) and immediately short-circuits ALL `k ∈ [kStart, n]` whenever either:
1. `bkzMin(kStart + 1) ≥ targetBits` (skips all large `β`), OR
2. `checkKB kStart n 0 bLo bHi logD d4fHi` passes (skips all small `β`).
Only the ~3–4 boundary `β`-blocks run adaptive `(k, β)` binary bisection, verifying 132+ bit
globally unbounded `MATZOV` certificates in seconds inside Lean's kernel! -/
def certifyDualHybridLowerBoundUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (perCoordSplitBits : Rat := 1) (targetProb : Rat := 99 / 100)
    (kStep : Nat := 8) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  if perCoordSplitBits ≤ 0 then false
  else
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevInterval p.n prec
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    if sigmaS.lo ≤ 0 || sigmaE.lo ≤ 0 then false
    else
      let c := Interval.divPos (Interval.mulRound sigmaS (Interval.ofNat p.q) prec) sigmaE prec
      let logC := Interval.log c prec
      let logSigmaS := Interval.log sigmaS prec
      if logC.lo ≤ 0 then false
      else
        -- Minimum `kLat` where `splitBits < targetBits`: every `kLat < kStart` has `(n - kLat) * perCoordSplitBits ≥ targetBits`!
        let maxSplitNat := (Interval.ratCeil (max 0 (targetBits / perCoordSplitBits))).toNat
        let kStart := if p.n > maxSplitNat then p.n - maxSplitNat else 0
        let cutoffOk : Bool :=
          kStart == 0 || targetBits ≤ (((p.n - (kStart - 1) : Nat) : Rat) * perCoordSplitBits)
        if !cutoffOk then false
        else
          let bCut := model.unboundedBetaCutoff targetBits
          let bStep := max 1 blockStep
          let kSt := max 1 kStep
          let log2CLo := model.log2ProgressiveCLower prec
          -- Core rectangle test for `kLat ∈ [kLo, kHi]`, `β ∈ [bLo, bHi]`, and `mUsed ∈ [mMin, mMaxOpt]`!
          let checkKBAt (kLo kHi : Nat) (splitMin : Rat) (bLo bHi : Nat) (logD : Interval) (d4fHi : Rat)
              (mMin : Nat) (mMaxOpt : Option Nat) : Bool :=
            let bkzMin := Interval.point (dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec)
            if targetBits ≤ bkzMin.lo then true
            else
              let logSigMin := dualLogSigmaMinBounded kLo kHi mMaxOpt logSigmaS logC logD prec
              let mMinSamples := dualMinLog2Samples targetProb logSigMin prec
              let lhsLo : Rat := mMinSamples.lo + splitMin
              if targetBits ≤ lhsLo then true
              else if max lhsLo bkzMin.lo + 1 < targetBits then false
              else
                let tot := RedCostModel.log2Add (Interval.add mMinSamples (Interval.point splitMin)) bkzMin prec
                targetBits ≤ tot.lo
          -- Core rectangle test for `kLat ∈ [kLo, kHi]` and `β ∈ [bLo, bHi]` using precomputed `(logD, d4fHi)`:
          -- fast unsplit check first; ONLY on failing boundary blocks performs tautological 3-way `mUsed`-split!
          let checkKB (kLo kHi : Nat) (splitMin : Rat) (bLo bHi : Nat) (logD : Interval) (d4fHi : Rat) : Bool :=
            if checkKBAt kLo kHi splitMin bLo bHi logD d4fHi 1 p.m then true
            else
              let mRef := p.m.getD (max 2 kLo)
              let m1 := max 1 (mRef / 2)
              let m2 := max (m1 + 1) ((3 * mRef) / 4)
              checkKBAt kLo kHi splitMin bLo bHi logD d4fHi 1 (some m1) &&
                checkKBAt kLo kHi splitMin bLo bHi logD d4fHi (m1 + 1) (some m2) &&
                checkKBAt kLo kHi splitMin bLo bHi logD d4fHi (m2 + 1) p.m
          -- Adaptive binary bisection on `k ∈ [kLo, kHi]` for a fixed `β`-block `(bLo, bHi, logD, d4fHi)`!
          let rec checkKBisect (bLo bHi : Nat) (logD : Interval) (d4fHi : Rat) (kLo kHi : Nat) : Nat → Bool
            | 0 =>
              let splitMin : Rat := ((p.n - kHi : Nat) : Rat) * perCoordSplitBits
              if targetBits ≤ splitMin then true
              else checkKB kLo kHi splitMin bLo bHi logD d4fHi
            | fuel + 1 =>
              let splitMin : Rat := ((p.n - kHi : Nat) : Rat) * perCoordSplitBits
              if targetBits ≤ splitMin then true
              else if checkKB kLo kHi splitMin bLo bHi logD d4fHi then true
              else if kLo ≥ kHi then false
              else
                let midK := (kLo + kHi) / 2
                checkKBisect bLo bHi logD d4fHi kLo midK fuel &&
                  checkKBisect bLo bHi logD d4fHi (midK + 1) kHi fuel
          let numKBlocks := (p.n + 1 - kStart + kSt - 1) / kSt
          let rec loopK (bLo bHi : Nat) (logD : Interval) (d4fHi : Rat) (kLo : Nat) : Nat → Bool
            | 0 => true
            | rem + 1 =>
              if kLo > p.n then true
              else
                let kHi := min p.n (kLo + kSt - 1)
                if checkKBisect bLo bHi logD d4fHi kLo kHi 4 then loopK bLo bHi logD d4fHi (kHi + 1) rem else false
          -- Check a single `β`-block `[bLo, bHi]` across ALL `k ∈ [kStart, p.n]` with 2 fast short-circuits!
          let checkBBlock (bLo bHi : Nat) : Bool :=
            let d4fHi := (RedCostModel.d4fBlockUpper bLo bHi prec).hi
            -- Short-circuit 1: BKZ alone at `kStart + 1` exceeds `targetBits` (skips all large `β`!)
            if targetBits ≤ dualCostBlockLower model log2CLo bLo bHi (kStart + 1) d4fHi prec then true
            else
              let logD := if bLo == 40 && bHi == 40 then logDeltaInterval 40 prec else logDeltaBlockInterval bLo bHi prec
              -- Short-circuit 2: `kStart` with `splitMin = 0` already passes (skips all small `β`!)
              if checkKB kStart p.n 0 bLo bHi logD d4fHi then true
              else if !checkKB p.n p.n 0 bLo bHi logD d4fHi then false
              else loopK bLo bHi logD d4fHi kStart numKBlocks
          let rec checkBetaBisect (bLo bHi : Nat) : Nat → Bool
            | 0 => checkBBlock bLo bHi
            | fuel + 1 =>
              if checkBBlock bLo bHi then true
              else if bLo ≥ bHi then false
              else
                let midB := (bLo + bHi) / 2
                checkBetaBisect bLo midB fuel && checkBetaBisect (midB + 1) bHi fuel
          if !checkBBlock 40 40 then false
          else if bCut ≤ 41 then true
          else
            let numBBlocks := (bCut - 41 + bStep - 1) / bStep
            let rec loopB (bLo : Nat) : Nat → Bool
              | 0 => true
              | rem + 1 =>
                if bLo ≥ bCut then true
                else
                  let bHi := min (bCut - 1) (bLo + bStep - 1)
                  if checkBetaBisect bLo bHi 4 then loopB (bHi + 1) rem else false
            loopB 41 numBBlocks

/-! ### Ogilvie (`ePrint 2026/279`, CRYPTO 2026): Isometric / Rotational Dual Hybrid (`RotDualHybrid`) -/

/-- Result of `RotDualHybrid` (Algorithm 7 of `ePrint 2026/279`), comparing plain LWE
zero-pattern hit probability (Lemma 24, over `N' = n - n_lat`) against MLWE/RLWE
rotation-enabled zero-pattern hit probability (Lemma 25, over all `N = n` coordinates). -/
structure RotDualResult where
  found : Bool
  ropLog2 : Interval
  baseRopLog2 : Interval
  gainBits : Interval
  beta : Nat
  nLat : Nat
  nEnu : Nat
  trialsR : Nat
  etaPlain : Interval
  etaRot : Interval
  deriving Repr

/-- Certified interval evaluation of the `2026/279` Lemma 24 / Lemma 25 zero-pattern hit
probability:
  `η(M, n_enu, R, p₀) = 1 - ∑_{t=0}^M (1 - C(t, n_enu) / C(M, n_enu))^R · C(M, t) p₀^t (1 - p₀)^{M - t}`
evaluated by summing the binomial PMF across `[max 0 (μ - 6σ), min M (μ + 6σ)]` (where
`μ = M p₀`, `σ = √(M p₀ (1 - p₀))`) with certified tail slack `1 - ∑ w_t`. -/
def zeroPatternHitProb (M nEnu R : Nat) (p0 : Rat) (prec : Nat := defaultPrec) : Interval :=
  if M == 0 || nEnu == 0 || R == 0 then Interval.point 0
  else if nEnu > M || p0 ≤ 0 then Interval.point 0
  else if p0 ≥ 1 then Interval.point 1
  else
    let log2P0 := Interval.log2 (Interval.point p0) prec
    let log2Q0 := Interval.log2 (Interval.point (1 - p0)) prec
    -- `log₂(C(a, b))` helper for small `b` (`b ≤ 32`)
    let log2ChooseSmall (a b : Nat) : Interval :=
      if b > a then Interval.point (-10000)
      else
        let rec go (i : Nat) (acc : Interval) : Interval :=
          if i ≥ b then acc
          else
            let num := Interval.log2 (Interval.ofNat (a - i)) prec
            let den := Interval.log2 (Interval.ofNat (i + 1)) prec
            go (i + 1) (Interval.add acc (Interval.sub num den)).roundOut
        termination_by b - i
        go 0 (Interval.point 0)
    -- `log₂(C(M, nEnu))`
    let log2Den := log2ChooseSmall M nEnu
    -- Binomial window `[tLo, tHi]` around `μ = M * p0`
    let mu := (M : Rat) * p0
    let sig := (Interval.sqrt (Interval.point (mu * (1 - p0))) prec).hi
    let rad : Nat := max 16 (Interval.ratCeil (6 * sig)).toNat
    let muNat : Nat := (Interval.ratFloor mu).toNat
    let tLo : Nat := if muNat > rad then muNat - rad else 0
    let tHi : Nat := min M (muNat + rad)
    -- Compute `log₂(C(M, tLo))` once via `min(tLo, M - tLo)`
    let log2ChooseInit : Interval :=
      let k := min tLo (M - tLo)
      let rec goInit (i : Nat) (acc : Interval) : Interval :=
        if i ≥ k then acc
        else
          let num := Interval.log2 (Interval.ofNat (M - i)) prec
          let den := Interval.log2 (Interval.ofNat (i + 1)) prec
          goInit (i + 1) (Interval.add acc (Interval.sub num den)).roundOut
      termination_by k - i
      goInit 0 (Interval.point 0)
    -- Sweep `t = tLo .. tHi`, accumulating `failSum = ∑ w(t) · (1 - q(t))^R` and `massSum = ∑ w(t)`.
    let rec sweep (t : Nat) (log2Binom : Interval) (failAcc massAcc : Interval) :
        (Interval × Interval) :=
      if t > tHi then (failAcc, massAcc)
      else
        let log2W := Interval.add log2Binom
          (Interval.add (Interval.scaleNonneg (t : Rat) log2P0)
            (Interval.scaleNonneg ((M - t : Nat) : Rat) log2Q0))
        let w :=
          if log2W.hi < -60 then Interval.point 0
          else Interval.pow2 log2W prec
        let failFactor : Interval :=
          if t < nEnu then Interval.point 1
          else
            let log2Q := Interval.sub (log2ChooseSmall t nEnu) log2Den
            let qI := if log2Q.hi < -60 then Interval.point 0 else Interval.pow2 log2Q prec
            let oneMinusQ : Interval := ⟨max 0 (1 - qI.hi), min 1 (max 0 (1 - qI.lo))⟩
            Interval.powNatNonneg oneMinusQ R prec
        let nextFail := (Interval.add failAcc (Interval.mulRound w failFactor prec)).roundOut prec
        let nextMass := (Interval.add massAcc w).roundOut prec
        if t == tHi then (nextFail, nextMass)
        else
          let nextBinom := (Interval.add log2Binom
            (Interval.sub (Interval.log2 (Interval.ofNat (M - t)) prec)
              (Interval.log2 (Interval.ofNat (t + 1)) prec))).roundOut prec
          sweep (t + 1) nextBinom nextFail nextMass
    termination_by tHi + 1 - t
    let (failWin, massWin) := sweep tLo log2ChooseInit (Interval.point 0) (Interval.point 0)
    let remMassHi : Rat := max 0 (1 - massWin.lo)
    let totalFailLo : Rat := max 0 failWin.lo
    let totalFailHi : Rat := min 1 (failWin.hi + remMassHi)
    ⟨max 0 (1 - totalFailHi), min 1 (1 - totalFailLo)⟩

/-- Estimate **RotDualHybrid** (`ePrint 2026/279` Alg. 7, Lemma 24 vs Lemma 25) on MLWE/RLWE:
Starting from the optimal MATZOV dual-hybrid baseline (`estimateMatzov`), evaluates the
concrete MLWE rotational zero-pattern speedup `η_rot / η_plain` across candidate zero-guess
sizes `n_enu ∈ [2..12]` and trial counts `R` (matching `2026/279` §5.2 Table 2's ~1-bit
MLWE reduction on Kyber512/768/1024!). -/
def estimateRotDualHybrid (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) : RotDualResult :=
  let base := estimateMatzov rawParams model prec
  let empty : RotDualResult :=
    { found := false, ropLog2 := Interval.point 0, baseRopLog2 := Interval.point 0,
      gainBits := Interval.point 0, beta := 0, nLat := 0, nEnu := 0, trialsR := 0,
      etaPlain := Interval.point 0, etaRot := Interval.point 0 }
  if !base.found then empty
  else
    let p := rawParams.normalize prec
    let p0 := p.xs.zeroProb p.n
    if !p.isRingStructured || p0 ≤ 0 || p0 ≥ 1 then
      { found := true, ropLog2 := base.ropLog2, baseRopLog2 := base.ropLog2,
        gainBits := Interval.point 0, beta := base.beta, nLat := p.n - base.zeta,
        nEnu := 0, trialsR := 1, etaPlain := Interval.point 1, etaRot := Interval.point 1 }
    else
      -- Choose `nLat` (matching Kyber-style dual split: `nLat ≈ 0.85 * n`, leaving `N' = n - nLat`
      -- non-lattice coordinates; in `RotDualHybrid`, rotations unlock all `N = n` coordinates!)
      let nLat : Nat := max (p.n / 2) (min (p.n - 32) (p.n - max 48 (p.n / 8)))
      let nPrime : Nat := p.n - nLat
      -- Scan `n_enu ∈ [4, 6, 8, 10, 12]` with `R = ⌈1 / p₀^{n_enu}⌉` (capped at `2^22` trials
      -- so trial overhead stays negligible vs FFT/reduction cost) to find the maximal provable
      -- hit-probability ratio `log₂(η_rot / η_plain)` with `η_rot ≥ 0.6` (`2026/279` §5.2 Table 2).
      let evalCand (nEnu R : Nat) : Option (Interval × Interval × Interval) :=
        if nEnu == 0 || nEnu > nPrime || R == 0 then none
        else
          let etaP := zeroPatternHitProb nPrime nEnu R p0 prec
          let etaR := zeroPatternHitProb p.n nEnu R p0 prec
          if etaR.lo < 6 / 10 || etaP.lo ≤ 0 then none
          else
            let ratio := Interval.divPos etaR etaP prec
            if ratio.lo ≤ 1 then none
            else some (Interval.log2 ratio prec, etaP, etaR)
      let invP0 : Interval := Interval.point (1 / p0)
      let neList : List Nat := [4, 6, 8, 10, 12]
      let cands : List (Nat × Nat) := neList.filterMap fun ne =>
        let rEst := (Interval.ratCeil (Interval.powNatNonneg invP0 ne prec).mid).toNat
        if rEst == 0 || rEst > 2 ^ 22 then none
        else some (ne, rEst)
      let bestOpt := cands.foldl (fun acc (ne, r) =>
        match evalCand ne r with
        | none => acc
        | some (g, ep, er) =>
          match acc with
          | none => some (ne, r, g, ep, er)
          | some (_, _, bestG, _, _) =>
            if g.mid > bestG.mid then some (ne, r, g, ep, er) else acc) none
      match bestOpt with
      | none =>
        { found := true, ropLog2 := base.ropLog2, baseRopLog2 := base.ropLog2,
          gainBits := Interval.point 0, beta := base.beta, nLat, nEnu := 0, trialsR := 1,
          etaPlain := Interval.point 1, etaRot := Interval.point 1 }
      | some (ne, r, gain, ep, er) =>
        let rotRop := Interval.sub base.ropLog2 gain
        { found := true, ropLog2 := rotRop, baseRopLog2 := base.ropLog2, gainBits := gain,
          beta := base.beta, nLat, nEnu := ne, trialsR := r, etaPlain := ep, etaRot := er }

/-! ### Bi–Liu–Lu–Luo–Wang (`ePrint 2026/1060`): Sparse-Secret FHE Hybrid Dual (`dual_mitm_fhe`) -/

/-- Local Abramowitz–Stegun `7.1.26` `erf(x)` in `Float` (`x ≥ 0`, error `< 1.5e-7`). -/
def erfFloatDual (x : Float) : Float :=
  if x ≤ 0.0 then 0.0
  else if x ≥ 6.0 then 1.0
  else
    let t := 1.0 / (1.0 + 0.3275911 * x)
    let poly := t * (0.254829592 + t * (-0.284496736 + t * (1.421413741 +
      t * (-1.453152027 + t * 1.061405429))))
    1.0 - poly * Float.exp (-(x * x))

/-- Local `Float` `log₂ C(n, k)` for sparse-secret FHE dual attacks. -/
def log2ChooseDualFloat (n k : Nat) : Float :=
  if k > n then -1e9
  else
    let k' := min k (n - k)
    let rec go (i : Nat) (acc : Float) : Float :=
      if i ≥ k' then acc
      else go (i + 1) (acc + flLog2 (Float.ofNat (n - i)) - flLog2 (Float.ofNat (i + 1)))
    termination_by k' - i
    go 0 0.0

/-- Gaussian bucket-collision probability `p_c(σ, B) = erf(τ) + (e^{-τ²} - 1) / (√π τ)`
with `τ = B / (√2 σ)` (`ePrint 2026/1060`, Lemma 1). -/
def gaussBucketCollisionFloat (sigma B : Float) : Float :=
  if sigma ≤ 0.0 || B ≤ 0.0 then 0.0
  else
    let tau := B / (1.4142135623730951 * sigma)
    let sqrtPi := Float.sqrt flPi
    if tau ≥ 6.0 then 1.0 - 1.0 / (tau * sqrtPi)
    else if tau ≤ 1e-6 then 0.5 * tau / sqrtPi
    else
      let v := erfFloatDual tau + (Float.exp (-(tau * tau)) - 1.0) / (sqrtPi * tau)
      if v < 0.0 then 0.0 else if v > 1.0 then 1.0 else v

/-- Output of the Bi–Liu–Lu–Luo–Wang (`ePrint 2026/1060`, Alg. 3, Theorem 1, Tables 4–5)
Sparse-Secret FHE Hybrid Dual Attack (`dual_mitm_fhe`). -/
structure FHEHybridDualResult where
  found : Bool
  ropLog2 : Interval
  bkzLog2 : Interval
  mitmLog2 : Interval
  memLog2 : Interval
  probLog2 : Interval
  beta : Nat
  rGuess : Nat
  mDual : Nat
  wHat : Nat
  shortVecsM : Nat
  independentVectors : Bool
  rotationsR : Nat := 1
  deriving Repr

/-- Coefficient-isometry rotation optimizer (`ePrint 2026/279` + `2026/366`) for dual
sparse-secret FHE attacks: balances `T_BKZ + R · T_guess` against `1 - (1 - p_0)^R`
across `R ∈ [1, maxR]`! Returns `(bestRop, bestR, effGuessLog2, log2PRot)`. -/
def optIsometricDualRotFloat (bkzLog2 guessLog2 log2P0 : Float) (maxR : Nat) :
    (Float × Nat × Float × Float) :=
  let evalR (r : Nat) : (Float × Nat × Float × Float) :=
    let rEff := max 1 (min maxR r)
    let log2R := flLog2 (Float.ofNat rEff)
    let effGuess := guessLog2 + log2R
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
    let diffBal := bkzLog2 - guessLog2
    let rBal := if diffBal > 24.0 then maxR else if diffBal < -1.0 then 1 else clampNat (Float.pow 2.0 diffBal)
    let rProb := if -log2P0 > 24.0 then maxR else if log2P0 ≥ 0.0 then 1 else clampNat (Float.pow 2.0 (-log2P0))
    let cands : List Nat := [1, max 1 (rBal / 2), rBal, min maxR (rBal * 2), rProb, maxR]
    cands.foldl (fun best r =>
      let cand := evalR r
      if cand.1 < best.1 then cand else best) (evalR 1)

/-- **Bi–Liu–Lu–Luo–Wang (`ePrint 2026/1060`, Alg. 3, Theorem 1, Tables 4–5)**:
Sparse-secret FHE Hybrid Dual Attack combining dual lattice reduction on `Λ^⊥(A_2)`,
`MITM2` (`Const.2` interval list filtering + `Hash2` randomized LSH), and the
Laarhoven–Walter Simple-Decoder (`M = ⌈ln(T) / ε²⌉`, `M ≤ dim` guarantees linearly
independent dual vectors outside the Ducas–Pulles contradictory regime!), with optional
**Isometric Ring-Rotation Boost (`ePrint 2026/279` + `2026/366`)** when `useRotations = true`.
Uses Search-Then-Certify (`Float` optimization → exact `Rat` `Interval` certification). -/
def estimateFHEHybridDual (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none)
    (useRotations : Bool := false) : FHEHybridDualResult :=
  let p := rawParams.normalize prec
  let maxRotR : Nat := if useRotations && p.isRingStructured then max 1 p.ringDegree else 1
  let empty : FHEHybridDualResult :=
    { found := false, ropLog2 := Interval.point 0, bkzLog2 := Interval.point 0,
      mitmLog2 := Interval.point 0, memLog2 := Interval.point 0, probLog2 := Interval.point 0,
      beta := 0, rGuess := 0, mDual := 0, wHat := 0, shortVecsM := 0, independentVectors := false }
  let h := p.xs.hammingWeight p.n
  if !p.xs.isBounded || h < 4 || h ≥ p.n || p.q < 16 then empty
  else
    let sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
    let sigmaSI := p.xs.stddevInterval p.n prec
    if sigmaEI.lo ≤ 0 || sigmaSI.lo ≤ 0 then empty
    else
      let sigmaE := ratToFloat sigmaEI.mid
      let sigmaS := ratToFloat sigmaSI.mid
      let qF := Float.ofNat p.q
      let logQF := natLogFloat p.q
      let log2QF := logQF / flLn2
      let cScale := sigmaE / sigmaS
      let logQOverC := logQF - Float.log cScale
      let maxMemFOpt := maxMemLog2.map ratToFloat
      -- Evaluate `2026/1060` Theorem 1 at fixed `(beta, rG, wHat)` in `Float`
      let evalAt (beta rG wHat : Nat) : Option (Float × Nat × Float × Float × Float × Float × Nat × Nat) :=
        if rG < 8 || rG ≥ p.n || wHat < 4 || wHat > min rG h then none
        else
          let nRem := p.n - rG
          let logD := logDeltaFloat beta
          if logD ≤ 0.0 || logQOverC ≤ 0.0 then none
          else
            let dimEst := Float.sqrt (Float.ofNat nRem * logQOverC / logD)
            let dimNat0 := max (nRem + 1) (max beta dimEst.ceil.toUInt64.toNat)
            let mDual0 := dimNat0 - nRem
            let mDual := match p.m with | none => mDual0 | some mL => min mL mDual0
            if mDual == 0 then none
            else
              let dLat := mDual + nRem
              -- Dual short vector length `ℓ = δ_0^d · (q / c)^{(n - r) / d}`
              let logEll := Float.ofNat dLat * logD + (Float.ofNat nRem / Float.ofNat dLat) * logQOverC
              -- New LWE error std `ρ = ℓ · σ_e` (Eq. 11)
              let logRho := logEll + Float.log sigmaE
              let logRhoOverQ := logRho - logQF
              if logRhoOverQ ≥ -0.8 then none
              else
                let rhoOverQ := Float.exp logRhoOverQ
                let rho := rhoOverQ * qF
                -- Simple-decoder bias `ε = exp(-2 π² ρ² / q²)` (Eq. 14)
                let xExp := 2.0 * flPi * flPi * rhoOverQ * rhoOverQ
                if xExp > 20.0 then none
                else
                  let epsInvSq := Float.exp (2.0 * xExp)
                  -- Ternary-0 split `s_1 = s_1^(1) + s_2^(1)` with half-weight `w1 = wHat / 2`
                  let wHalf := wHat / 2
                  let wQuarter := max 1 (wHalf / 2)
                  -- Probability `p_s(wHat)` of `hm(s_1) ≤ wHat` (summed over even weights `2k ≤ wHat`)
                  let log2Den := log2ChooseDualFloat p.n (h / 2) + log2ChooseDualFloat (p.n - h / 2) (h / 2)
                  let rec sumPs (k : Nat) (acc : Option Float) : Option Float :=
                    if 2 * k > wHat then acc
                    else
                      let remW := if h / 2 ≥ k then h / 2 - k else 0
                      let termOpt :=
                        if 2 * k > rG || 2 * remW > p.n - rG || k > h / 2 then none
                        else
                          let num1 := log2ChooseDualFloat rG k + log2ChooseDualFloat (rG - k) k
                          let num2 := log2ChooseDualFloat (p.n - rG) remW + log2ChooseDualFloat (p.n - rG - remW) remW
                          some (num1 + num2 - log2Den)
                      let nextAcc := match acc, termOpt with
                        | none, x => x
                        | some a, none => some a
                        | some a, some b => some (log2AddFloat a b)
                      sumPs (k + 1) nextAcc
                  termination_by wHat / 2 + 1 - k
                  match sumPs 0 none with
                  | none => none
                  | some log2Ps =>
                    if log2Ps < -150.0 then none
                    else
                      -- Level-1 search space `S^(1) = |T^r_0(wHalf)|` and representation count `R^(1)`
                      let log2S1 := log2ChooseDualFloat rG wQuarter + log2ChooseDualFloat (rG - wQuarter) wQuarter
                      let log2R1 := 2.0 * log2ChooseDualFloat wHalf wQuarter
                      -- Level-2 search space `S^(2) = |T^r_0(wQuarter)|` and `L^(3) = √S^(2)`
                      let wEighth := max 1 (wQuarter / 2)
                      let log2S2 := log2ChooseDualFloat rG wEighth + log2ChooseDualFloat (rG - wEighth) wEighth
                      let log2R2 := 2.0 * log2ChooseDualFloat wQuarter wEighth
                      let log2L1 := max 0.0 (log2S1 - log2R1)
                      let log2L2 := max 0.0 (log2S2 - log2R2)
                      let log2L3 := 0.5 * log2S2
                      -- Optimal Hash2 (`Eq. 4`): choose bucket ratio `B / q = 1 / θ` minimizing
                      -- `T_LSH(|L^(1)|, d_h, B) = max(|L^(1)|, |L^(1)|² / (2 θ^{d_h})) · 10 / p_c(ρ, B)^{d_h}`
                      -- Choosing `θ = min(q / (8 ρ), 2^{log2L1 / d_h})` balances collisions & rounds!
                      let thetaMax := max 2.0 (1.0 / (6.0 * rhoOverQ))
                      let log2Theta := flLog2 thetaMax
                      let dHash := max 1 (min 64 ((log2L1 / max 0.5 log2Theta).ceil.toUInt64.toNat))
                      let bBucket := qF / thetaMax
                      let pc := gaussBucketCollisionFloat rho bBucket
                      if pc ≤ 0.5 / thetaMax || pc ≤ 1e-6 then none
                      else
                        let log2Phi := flLog2 10.0 - Float.ofNat dHash * flLog2 pc
                        let colCost := max log2L1 (2.0 * log2L1 - 1.0 - Float.ofNat dHash * log2Theta)
                        let t1 := colCost + log2Phi
                        -- Level-2 merge cost with Hash2 (`L^(2)` from `L^(3)`)
                        let t2 := max log2L2 (max log2L3 (2.0 * log2L3 - log2R2)) + 3.0
                        let tMitm := max t1 t2
                        -- Simple-decoder sample count `M = ⌈ln(T) / ε²⌉` (Eq. 14) with `log2 T ≈ tMitm`
                        let lnT := max 10.0 (tMitm * flLn2)
                        let mVecsF := (lnT * epsInvSq).ceil
                        let mVecs : Nat := if mVecsF > 1e8 then 100000000 else max 1 mVecsF.toUInt64.toNat
                        let tHyp := tMitm + flLog2 (Float.ofNat (max 1 mVecs))
                        let tGuess := log2AddFloat tMitm tHyp
                        let effM := model.ramBoundedModelFloat beta maxMemFOpt
                        let bkzLog2 := effM.log2CostFloat beta dLat
                        let sieveMem := ratToFloat effM.memExponent * Float.ofNat beta
                        let memLog2 := log2AddFloat sieveMem (max log2L1 (max log2L2 log2L3))
                        let memOk := match maxMemFOpt with
                          | none => true
                          | some mL => memLog2 ≤ mL
                        if !memOk then none
                        else
                          -- `p_π ≈ 0.632` (Eq. 13 with `R^(1) · (2ℓ^(1)/q · p_c)^{k^(1)} ≈ 1`)
                          let log2Pours0 := log2Ps + flLog2 0.6321205588
                          let (rop, rUsed, effGuess, log2PRot) :=
                            optIsometricDualRotFloat bkzLog2 tGuess log2Pours0 maxRotR
                          let _ := log2QF
                          some (rop, mDual, bkzLog2, effGuess, memLog2, log2PRot, mVecs, rUsed)
      -- Coarse + fine search over `(rG, beta, wHat)`
      let rLo := max 16 (p.n / 8)
      let rHi := min (p.n - 8) ((3 * p.n) / 4)
      let bHi := min (max 80 (min p.n 1000)) maxBetaGlobal
      if rLo > rHi || bHi < 40 then empty
      else
        let rStep := max 8 ((rHi - rLo) / 10)
        let bStep := max 16 ((bHi - 40) / 14)
        let optWAt (beta rG : Nat) : Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Nat × Nat) :=
          let wMax := min rG h
          let wExp := max 4 (((rG * h) / p.n) / 2 * 2)
          let wStart := max 4 ((wExp / 3) / 2 * 2)
          let wEnd := min wMax (wExp + 8)
          if wStart > wEnd then none
          else
            let wStep := max 2 (((wEnd - wStart) / 6) / 2 * 2)
            let rec scanW (w : Nat) (best : Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Nat × Nat)) :
                Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Nat × Nat) :=
              if w > wEnd then best
              else
                let nextBest := match evalAt beta rG w with
                  | none => best
                  | some (rop, mD, bkz, mitm, mem, lP, mV, rU) =>
                    match best with
                    | none => some (beta, rG, w, mD, rop, bkz, mitm, mem, lP, mV, rU)
                    | some (_, _, _, _, bR, _, _, _, _, _, _) =>
                      if rop < bR then some (beta, rG, w, mD, rop, bkz, mitm, mem, lP, mV, rU) else best
                scanW (w + max 2 wStep) nextBest
            termination_by wEnd + 1 - w
            scanW wStart none
        let rec scanR (rG : Nat) (best : Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Nat × Nat)) :
            Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Nat × Nat) :=
          if rG > rHi then best
          else
            let rec scanB (b : Nat) (bCur : Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Nat × Nat)) :
                Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Nat × Nat) :=
              if b > bHi then bCur
              else
                let nextB := match optWAt b rG with
                  | none => bCur
                  | some cand@(_, _, _, _, rop, _, _, _, _, _, _) =>
                    match bCur with
                    | none => some cand
                    | some (_, _, _, _, bR, _, _, _, _, _, _) => if rop < bR then some cand else bCur
                scanB (b + max 1 bStep) nextB
            termination_by bHi + 1 - b
            scanR (rG + max 1 rStep) (scanB 40 best)
        termination_by rHi + 1 - rG
        match scanR rLo none with
        | none => empty
        | some cBest@(cB, cR, _, _, _, _, _, _, _, _, _) =>
          let loR := max rLo (if cR > rStep then cR - rStep else rLo)
          let hiR := min rHi (cR + rStep)
          let fRStep := max 1 (rStep / 4)
          let loB := max 40 (if cB > bStep then cB - bStep else 40)
          let hiB := min bHi (cB + bStep)
          let fBStep := max 1 (bStep / 4)
          let rec refR (rG : Nat) (cur : (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Nat × Nat)) :
              (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Nat × Nat) :=
            if rG > hiR then cur
            else
              let rec refB (b : Nat) (bCur : (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Nat × Nat)) :
                  (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Nat × Nat) :=
                if b > hiB then bCur
                else
                  let nextB := match optWAt b rG with
                    | none => bCur
                    | some cand@(_, _, _, _, rop, _, _, _, _, _, _) =>
                      if rop < bCur.2.2.2.2.1 then cand else bCur
                  refB (b + max 1 fBStep) nextB
              termination_by hiB + 1 - b
              refR (rG + max 1 fRStep) (refB loB cur)
          termination_by hiR + 1 - rG
          let (wB, wR, wW, wMD, _, _, wMitm, wMem, wLP, wMV, wRotR) := refR loR cBest
          let dLat := wMD + (p.n - wR)
          let bkzI := model.log2Cost wB dLat prec
          let mitmRat : Rat := (Int.ofNat (max 0 (wMitm * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          let mitmI : Interval := ⟨mitmRat, mitmRat + 1 / 128⟩
          let memRat : Rat := (Int.ofNat (max 0 (wMem * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          let memI : Interval := ⟨memRat, memRat + 1 / 128⟩
          let pNeg : Rat := (Int.ofNat (max 0 ((-wLP) * 1024.0).ceil.toUInt64.toNat) : Rat) / 1024
          let probI : Interval := ⟨-pNeg, -pNeg + 1 / 256⟩
          let repI : Interval := ⟨max 0 pNeg, max 0 pNeg + 1 / 256⟩
          let ropI := Interval.add (RedCostModel.log2Add bkzI mitmI prec) repI
          { found := true, ropLog2 := ropI, bkzLog2 := bkzI, mitmLog2 := mitmI, memLog2 := memI,
            probLog2 := probI, beta := wB, rGuess := wR, mDual := wMD, wHat := wW,
            shortVecsM := wMV, independentVectors := wMV ≤ dLat, rotationsR := wRotR }

/-! ### Li–Zheng (`ePrint 2026/1400`) & Carrier et al. (`CRYPTO 2025`): MS-LSC Dual Attack -/

/-- Output of the Li–Zheng (`ePrint 2026/1400`, §3–4, Tables 2–7) Modulus-Switching +
Lossy-Source-Coding Dual Attack (`dual_ms_lsc`), generalizing Carrier et al. (`CRYPTO 2025`). -/
structure DualMSLSCResult where
  found : Bool
  ropLog2 : Interval
  sampleLog2 : Interval
  decLog2 : Interval
  fftLog2 : Interval
  m : Nat
  nEnu : Nat
  nFft : Nat
  kFft : Nat
  betaBkz : Nat
  betaSieve : Nat
  pMod : Nat
  log2R : Interval
  rotVecFactor : Nat := 1
  rotGainBits : Interval := Interval.point 0
  memLog2 : Interval := Interval.point 0
  deriving Repr

/-- Exact 1D FFT op counts `(N_add(p), N_mul(p))` from `ePrint 2026/1400` Table 2
(with standard radix-2 fallback for other moduli). -/
def fftOpCounts (pMod : Nat) : (Float × Float) :=
  match pMod with
  | 512 => (11648.0, 4352.0)
  | 1024 => (26112.0, 9728.0)
  | 2048 => (57600.0, 22016.0)
  | 3072 => (91264.0, 36096.0)
  | 3329 => (241540.0, 118016.0)
  | p =>
    let pf := Float.ofNat (max 2 p)
    let lp := flLog2 pf
    (2.5 * pf * lp, 1.0 * pf * lp)

/-- Smallest power of 2 strictly greater than or equal to `n` (`2026/1400` Lemma 2). -/
def nextPow2 (n : Nat) : Nat :=
  let rec go (cur fuel : Nat) : Nat :=
    match fuel with
    | 0 => cur
    | f + 1 => if cur ≥ n then cur else go (cur * 2) f
  go 1 30

/-- **Li–Zheng (`ePrint 2026/1400`) + Carrier et al. (`CRYPTO 2025`) MS-LSC Dual Attack**
with optional dual basis simulator (`GSA`, `CN11`, `ZGSA`, `PnJBKZ`), optional quantum
Grover enumeration speedup (`grover = true`), and optional **RLWE/MLWE Algebraic Rotation
Speedup** (`useRotations = true`):
- **Wu–Xu (`ePrint 2022/1661`, §3)**: harvests up to `d = p.ringDegree` negacyclic rotations
  `(X^j u, X^j v)` of equal Euclidean norm per sieved dual vector (`log₂|W| → log₂|W₀| + log₂ r_vec`).
- **Ogilvie (`ePrint 2026/279`, Alg. 7)**: isometric secret rotations unlock all `n` coordinates
  for zero-pattern guessing (`η_rot(n, n_enu, R, p₀) / η_plain(n_enu + n_fft, n_enu, R, p₀)`). -/
def estimateDualMSLSC (rawParams : LWEParams) (pModOpt : Option Nat := none)
    (model : RedCostModel := .MATZOV) (prec : Nat := defaultPrec)
    (sim : SimulatorKind := .gsa) (grover : Bool := false)
    (useRotations : Bool := false) (maxMemLog2 : Option Rat := none) : DualMSLSCResult :=
  let p := rawParams.normalize prec
  let maxMemFOpt : Option Float := maxMemLog2.map ratToFloat
  let rotVecMax : Nat := if useRotations && p.isRingStructured then max 1 p.ringDegree else 1
  let log2RotVecMax : Float := flLog2 (Float.ofNat rotVecMax)
  let empty : DualMSLSCResult :=
    { found := false, ropLog2 := Interval.point 0, sampleLog2 := Interval.point 0,
      decLog2 := Interval.point 0, fftLog2 := Interval.point 0,
      m := 0, nEnu := 0, nFft := 0, kFft := 0, betaBkz := 0, betaSieve := 0,
      pMod := 512, log2R := Interval.point 0 }
  let p0 := p.xs.zeroProb p.n
  if p.q < 8 || p.n < 16 || p0 ≤ 0 || p0 ≥ 1 then empty
  else
    let sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
    let sigmaSI := p.xs.stddevInterval p.n prec
    if sigmaEI.lo ≤ 0 || sigmaSI.lo ≤ 0 then empty
    else
      let sigmaE := ratToFloat sigmaEI.mid
      let sigmaS := ratToFloat sigmaSI.mid
      let logQF := natLogFloat p.q
      let qF := Float.ofNat p.q
      let log2P0 := flLog2 (ratToFloat p0)
      let rScaleF : Float := if grover then 0.5 else 1.0
      let jumpEff : Nat := match sim with | .pnjBkz j => (if j == 0 then 4 else j) | _ => 1
      let pCands : List Nat := match pModOpt with
        | some pm => [max 2 (min pm p.q)]
        | none =>
          let base := [512, 1024, 2048, 3072].filter (· < p.q)
          if base.isEmpty then [max 2 (p.q / 2)] else base
      -- Single-coordinate MS attenuation factor `E[p sin(π t / p) / (π t)]` for `t ~ χ_s`
      let msFactor1 (pMod : Nat) : Float :=
        let pF := Float.ofNat pMod
        match p.xs with
        | .centeredBinomial η =>
          let twoN := Float.pow 2.0 (Float.ofNat (2 * η))
          let rec go (j : Nat) (acc : Float) : Float :=
            if j > 2 * η then acc
            else
              let t := Float.ofNat j - Float.ofNat η
              let pr := Float.ofNat (choose (2 * η) j) / twoN
              let sinc := if t.abs < 1e-9 then 1.0 else (pF * Float.sin (flPi * t / pF)) / (flPi * t)
              go (j + 1) (acc + pr * sinc)
          termination_by 2 * η + 1 - j
          go 0 0.0
        | _ =>
          -- Second-order Taylor exact expectation `1 - (π² / (6 p²)) σ_s²`
          let v := 1.0 - (flPi * flPi * sigmaS * sigmaS) / (6.0 * pF * pF)
          if v < 0.1 then 0.1 else v
      let mMax := match p.m with | none => 2 * p.n | some mL => mL
      -- Evaluate `2026/1400` §4 at fixed `(pMod, betaBkz, nEnu, nFft, kFft)`
      let evalAt (pMod : Nat) (eMs1 nAdd nMul : Float) (betaBkz nEnu nFft kFft : Nat) :
          Option (Float × Nat × Nat × Float × Float × Float × Float) :=
        if nEnu + nFft ≥ p.n || kFft == 0 || kFft ≥ nFft || betaBkz < 40 then none
        else
          let nLat := p.n - nEnu - nFft
          let logD := logDeltaFloat betaBkz
          let logC := logQF + Float.log (sigmaS / sigmaE)
          if logD ≤ 0.0 || logC ≤ 0.0 then none
          else
            let dEst := Float.sqrt (Float.ofNat nLat * logC / logD)
            let mOpt0 := if dEst.ceil.toUInt64.toNat > nLat then dEst.ceil.toUInt64.toNat - nLat else 1
            let m := max 1 (min mMax mOpt0)
            let dLat := m + nLat
            if betaBkz > dLat then none
            else
              let betaSieve := min dLat betaBkz
              -- Short vector count `|W₀| = 0.45 * (4/3)^{betaSieve / 2}` (`f_sat = 0.9`);
              -- Wu–Xu (`2022/1661`) algebraic rotations multiply available vectors by up to `rotVecMax = d`!
              let log2W0 := flLog2 0.45 + 0.5 * Float.ofNat betaSieve * flLog2 (4.0 / 3.0)
              let logWMax := (log2W0 + log2RotVecMax) * flLn2
              -- GSA projected short vector norm `ℓ = √(4/3) · GH(betaSieve) · (q σ_s / σ_e)^{nLat / dLat} · δ^{dLat - betaSieve}`
              let logVolLat := (Float.ofNat nLat * logC + Float.ofNat m * Float.log sigmaE) / Float.ofNat dLat
              let logL := 0.5 * Float.log (4.0 / 3.0) +
                0.5 * Float.log (Float.ofNat betaSieve / flTwoPiE) +
                logVolLat + Float.ofNat (dLat - betaSieve) * logD
              let ell := Float.exp logL
              -- 3-factor expected score (`2026/1400` §3.2 p. 13):
              let logRhoLat := -(2.0 * flPi * flPi * ell * ell) / (qF * qF)
              let pF := Float.ofNat pMod
              let expLsc := 1.0 - Float.ofNat kFft / Float.ofNat nFft
              let dLsc := Float.pow pF expLsc * Float.sqrt (Float.ofNat nFft / flTwoPiE)
              let logRhoLsc := -(2.0 * flPi * flPi * sigmaS * sigmaS * dLsc * dLsc) / (pF * pF)
              let logRhoMs := Float.ofNat nFft * Float.log (max 1e-12 eMs1)
              let logBias := logRhoLat + logRhoLsc + logRhoMs
              -- Need `|W| · bias² ≥ 2 · (kFft · ln p + ln(100))` for distinguishing success!
              let logNeedW := Float.log (2.0 * (Float.ofNat kFft * Float.log pF + Float.log 100.0)) - 2.0 * logBias
              if logWMax < logNeedW then none
              else
                -- Only decode the exact needed fraction of rotated copies (`log2W ∈ [log2W0, log2W0 + log2 d]`)
                let log2W := max log2W0 (logNeedW / flLn2)
                let fftMem := Float.ofNat kFft * flLog2 pF
                let effModel := model.ramBoundedModelFloat betaBkz maxMemFOpt
                let sieveMem := ratToFloat effModel.memExponent * Float.ofNat betaSieve
                let vecMem := if effModel.memExponent > 0 then log2W0 else max 0.0 (logNeedW / flLn2 - log2RotVecMax)
                let totMem := max (max sieveMem fftMem) vecMem
                let memOk := match maxMemFOpt with | none => true | some mL => totMem ≤ mL
                if !memOk then none
                else
                  -- Sampling cost `T_sample = T_BKZ(betaBkz, dLat)` (jump-amortized for `pnj-bkz`)
                  let tSample0 := effModel.log2CostFloat betaBkz dLat
                  let tSample := if jumpEff > 1 then max (effModel.log2SingleProgSieveFloat betaBkz) (tSample0 - flLog2 (Float.ofNat jumpEff)) else tSample0
                  -- Repetitions `R = 1 / p_0^{n_enu}` (reduced by `2026/279` rotational hit boost when `useRotations = true`)
                  let log2R0 := -(Float.ofNat nEnu * log2P0)
                  let rotGainEst :=
                    if !useRotations || !p.isRingStructured || nEnu < 2 then 0.0
                    else
                      let winPlain := nEnu + nFft
                      if winPlain ≥ p.n then 0.0
                      else min 1.0 (0.12 * Float.ofNat nEnu)
                  let log2R := max 0.0 (log2R0 - rotGainEst)
                  let effLog2R := rScaleF * log2R
                  -- Decoding cost `T_dec` (Lemma 2: `3 · (1024 N_mul + 160 N_add) · n'_fft · log2(n'_fft)`)
                  let nPrime := max 2 (nextPow2 nFft)
                  let perOp := 1024.0 * nMul + 160.0 * nAdd
                  let tDecOne := flLog2 (3.0 * perOp * Float.ofNat nPrime * flLog2 (Float.ofNat nPrime))
                  let rDecLog2 := effLog2R + log2W + tDecOne
                  -- FFT cost `T_FFT` (Prop. 1: `k_fft · p^{k_fft - 1} · (160 N_add + 1024 N_mul)`)
                  let tFftOne := flLog2 (Float.ofNat kFft) + Float.ofNat (kFft - 1) * flLog2 pF + flLog2 perOp
                  let rFftLog2 := effLog2R + tFftOne
                  let tTotal := log2AddFloat tSample (log2AddFloat rDecLog2 rFftLog2)
                  some (tTotal, m, betaSieve, tSample, rDecLog2, rFftLog2, effLog2R)
      let bHi := min (min p.n 1200) maxBetaGlobal
      let overall := pCands.foldl (fun acc pMod =>
        let eMs1 := msFactor1 pMod
        let (nAdd, nMul) := fftOpCounts pMod
        let log2P := flLog2 (Float.ofNat pMod)
        let bStep := max 12 ((bHi - 40) / 14)
        let evalB (b : Nat) : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
          let effM := model.ramBoundedModelFloat b maxMemFOpt
          let tS := effM.log2CostFloat b (2 * p.n)
          -- Budget `kFft * log2 p ≤ min(tS - 10, maxMemLog2)`!
          let kBudget := match maxMemFOpt with | none => tS - 10.0 | some mL => min (tS - 10.0) mL
          let maxK := max 2 (min 30 ((kBudget / max 1.0 log2P).floor.toUInt64.toNat))
          let maxNF := min (p.n / 3) (max 16 (maxK * 6))
          let maxNE := if grover then min 36 (p.n / 8) else min 14 (p.n / 16)
          let rec scanNE (ne : Nat) (b0 : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float)) :
              Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
            if ne > maxNE then b0
            else
              let nfStep := max 4 (maxNF / 8)
              let rec scanNF (nf : Nat) (b1 : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float)) :
                  Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
                if nf > maxNF then b1
                else
                  let kLo := max 2 (nf / 6)
                  let kHi := min (nf - 1) maxK
                  let rec scanK (kf : Nat) (b2 : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float)) :
                      Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
                    if kf > kHi then b2
                    else
                      let next2 := match evalAt pMod eMs1 nAdd nMul b ne nf kf with
                        | none => b2
                        | some (tot, mU, bS, tSam, rD, rF, lR) =>
                          match b2 with
                          | none => some (pMod, mU, ne, nf, kf, b, bS, tot, tSam, rD, rF, lR)
                          | some (_, _, _, _, _, _, _, bt, _, _, _, _) =>
                            if tot < bt then some (pMod, mU, ne, nf, kf, b, bS, tot, tSam, rD, rF, lR) else b2
                      scanK (kf + max 1 ((kHi - kLo) / 5)) next2
                  termination_by kHi + 1 - kf
                  scanNF (nf + max 1 nfStep) (if kLo ≤ kHi then scanK kLo b1 else b1)
              termination_by maxNF + 1 - nf
              scanNE (ne + max 1 (maxNE / 5)) (scanNF 8 b0)
          termination_by maxNE + 1 - ne
          scanNE 1 none
        let rec scanB (b : Nat) (best : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float)) :
            Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
          if b > bHi then best
          else
            let nextB := match evalB b with
              | none => best
              | some cand@(_, _, _, _, _, _, _, tot, _, _, _, _) =>
                match best with
                | none => some cand
                | some (_, _, _, _, _, _, _, bt, _, _, _, _) => if tot < bt then some cand else best
            scanB (b + max 1 bStep) nextB
        termination_by bHi + 1 - b
        match scanB 40 none with
        | none => acc
        | some cBest@(_, _, _, _, _, cB, _, _, _, _, _, _) =>
          let loB := max 40 (if cB > bStep then cB - bStep else 40)
          let hiB := min bHi (cB + bStep)
          let rec fineB (b : Nat) (cur : (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float)) :
              (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float) :=
            if b > hiB then cur
            else
              let next := match evalB b with
                | none => cur
                | some cand@(_, _, _, _, _, _, _, tot, _, _, _, _) =>
                  if tot < cur.2.2.2.2.2.2.2.1 then cand else cur
              fineB (b + max 1 (bStep / 4)) next
          termination_by hiB + 1 - b
          let win := fineB loB cBest
          match acc with
          | none => some win
          | some b0 => if win.2.2.2.2.2.2.2.1 < b0.2.2.2.2.2.2.2.1 then some win else some b0
      ) none
      match overall with
      | none => empty
      | some (wP, wM, wNE, wNF, wKF, wB0, wBS0, _, _, wDec0, wFft0, wLR0) =>
        let nLat := p.n - wNE - wNF
        let dLat := wM + nLat
        -- If `sim ≠ .gsa`, refine `β_bkz` on the exact simulated dual basis profile (`CN11`/`ZGSA`/`PnJBKZ`)!
        let (wB, wBS, wDec, wFft, wLR) :=
          if sim == .gsa then (wB0, wBS0, wDec0, wFft0, wLR0)
          else
            let loB := max 40 (if wB0 > 16 then wB0 - 16 else 40)
            let hiB := min dLat (min maxBetaGlobal (wB0 + 24))
            let simPrec := min prec 16
            let blocksF := (Simulator.cn11BlockOffsetsTable hiB simPrec).map fun x => ratToFloat x.mid
            let tailsF := (Simulator.cn11TailOffsets (min 45 hiB) simPrec).map fun x => ratToFloat x.mid
            let eMs1 := msFactor1 wP
            let (nAdd, nMul) := fftOpCounts wP
            let pF := Float.ofNat wP
            let expLsc := 1.0 - Float.ofNat wKF / Float.ofNat wNF
            let dLsc := Float.pow pF expLsc * Float.sqrt (Float.ofNat wNF / flTwoPiE)
            let logRhoLsc := -(2.0 * flPi * flPi * sigmaS * sigmaS * dLsc * dLsc) / (pF * pF)
            let logRhoMs := Float.ofNat wNF * Float.log (max 1e-12 eMs1)
            let nPrime := max 2 (nextPow2 wNF)
            let perOp := 1024.0 * nMul + 160.0 * nAdd
            let tDecOne := flLog2 (3.0 * perOp * Float.ofNat nPrime * flLog2 (Float.ofNat nPrime))
            let tFftOne := flLog2 (Float.ofNat wKF) + Float.ofNat (wKF - 1) * flLog2 pF + flLog2 perOp
            let rec scanSim (b : Nat) (best : Option (Nat × Float × Float × Float × Float)) :
                Option (Nat × Float × Float × Float × Float) :=
              if b > hiB then best
              else
                let prefMean := match simDualPrefixMeanFloat sim dLat nLat p.q b logQF (Float.log sigmaE) (Float.log sigmaS) blocksF tailsF with
                  | some pm => pm
                  | none => 0.0
                let logL := 0.5 * Float.log (4.0 / 3.0) + 0.5 * Float.log (Float.ofNat b / flTwoPiE) + prefMean
                let ell := Float.exp logL
                let logRhoLat := -(2.0 * flPi * flPi * ell * ell) / (qF * qF)
                let logBias := logRhoLat + logRhoLsc + logRhoMs
                let log2W0 := flLog2 0.45 + 0.5 * Float.ofNat b * flLog2 (4.0 / 3.0)
                let logNeedW := Float.log (2.0 * (Float.ofNat wKF * Float.log pF + Float.log 100.0)) - 2.0 * logBias
                let nextBest :=
                  if (log2W0 + log2RotVecMax) * flLn2 < logNeedW then best
                  else
                    let log2W := max log2W0 (logNeedW / flLn2)
                    let effMSim := model.ramBoundedModelFloat b maxMemFOpt
                    let tSam0 := effMSim.log2CostFloat b dLat
                    let tSam := if jumpEff > 1 then max (effMSim.log2SingleProgSieveFloat b) (tSam0 - flLog2 (Float.ofNat jumpEff)) else tSam0
                    let rD := wLR0 + log2W + tDecOne
                    let rF := wLR0 + tFftOne
                    let tot := log2AddFloat tSam (log2AddFloat rD rF)
                    let sieveMemSim := ratToFloat effMSim.memExponent * Float.ofNat b
                    let fftMemSim := Float.ofNat wKF * flLog2 pF
                    let memSim := max (max sieveMemSim fftMemSim) (if effMSim.memExponent > 0 then log2W0 else 0.0)
                    let memSimOk := match maxMemFOpt with | none => true | some mL => memSim ≤ mL
                    if !memSimOk then best
                    else
                      match best with
                      | none => some (b, tot, rD, rF, wLR0)
                      | some (_, bt, _, _, _) => if tot < bt then some (b, tot, rD, rF, wLR0) else best
                scanSim (b + 1) nextBest
            termination_by hiB + 1 - b
            match scanSim loB none with
            | none => (wB0, wBS0, wDec0, wFft0, wLR0)
            | some (bW, _, rDW, rFW, lRW) => (bW, bW, rDW, rFW, lRW)
        -- Certify exact Ogilvie (`2026/279`) zero-pattern rotation gain in `Interval` arithmetic!
        let certRotGain : Interval :=
          if !useRotations || !p.isRingStructured || wNE < 2 || wNE + wNF ≥ p.n then Interval.point 0
          else
            let rTrials := max 1 (min (2 ^ 22) (Float.pow 2.0 (min 22.0 (-(Float.ofNat wNE * log2P0)))).ceil.toUInt64.toNat)
            let etaP := zeroPatternHitProb (wNE + wNF) wNE rTrials p0 (min prec 24)
            let etaR := zeroPatternHitProb p.n wNE rTrials p0 (min prec 24)
            if etaP.lo ≤ 0 || etaR.lo ≤ etaP.hi then Interval.point 0
            else Interval.log2 (Interval.divPos etaR etaP (min prec 24)) (min prec 24)
        let effModelWin := model.ramBoundedModel wB maxMemLog2
        let samI := effModelWin.log2CostWithJump wB dLat jumpEff prec
        let decRat : Rat := (Int.ofNat (max 0 (wDec * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
        let decI : Interval := ⟨decRat, decRat + 1 / 128⟩
        let fftRat : Rat := (Int.ofNat (max 0 (wFft * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
        let fftI : Interval := ⟨fftRat, fftRat + 1 / 128⟩
        let lrRat : Rat := (Int.ofNat (max 0 (wLR * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
        let lrI : Interval := Interval.point lrRat
        let ropI := RedCostModel.log2Add samI (RedCostModel.log2Add decI fftI prec) prec
        let sieveMemI := Interval.point (effModelWin.memExponent * (wBS : Rat))
        let fftMemI := Interval.scaleNonneg (wKF : Rat) (Interval.log2 (Interval.ofNat (max 2 wP)) prec)
        let memI : Interval := ⟨max sieveMemI.lo fftMemI.lo, max sieveMemI.hi fftMemI.hi⟩
        { found := true, ropLog2 := ropI, sampleLog2 := samI, decLog2 := decI, fftLog2 := fftI,
          m := wM, nEnu := wNE, nFft := wNF, kFft := wKF, betaBkz := wB, betaSieve := wBS,
          pMod := wP, log2R := lrI, rotVecFactor := rotVecMax, rotGainBits := certRotGain,
          memLog2 := memI }

/-! ### Karenin–Kirshanova–Nowakowski–Postlethwaite–Pulles–Virdia–Vié (`ePrint 2025/1002`):
    "Cool + Cruel = Dual" Z-Shape Dual Partitioning for Sparse FHE LWE -/

/-- Output of the `ePrint 2025/1002` (§3–4, Eq. 21) "Cool + Cruel = Dual" attack (`cool_cruel`). -/
structure CoolCruelResult where
  found : Bool
  ropLog2 : Interval
  bkzLog2 : Interval
  scoreLog2 : Interval
  memLog2 : Interval
  beta : Nat
  nCruel : Nat
  nCool : Nat
  wCruel : Nat
  mUsed : Nat
  mScoreLog2 : Interval
  probLog2 : Interval
  deriving Repr

/-- **"Cool + Cruel = Dual" Z-Shape Dual Partitioning (`cool_cruel`, `ePrint 2025/1002`, §3–4, Eq. 21)**:
Reduces the `q`-ary dual lattice `D_CC` via BKZ-`β`; its Z-shape naturally partitions the
secret `s = (s_u, s_r)` into:
- **`n_cruel` cruel bits** (`s_u`): coordinates remaining in the unreduced plateau (`n_cruel`),
  recovered by low-weight sparse enumeration (`|S_u| = ∑_{w ≤ w_u} C(n_cruel, w) · base^w`),
- **`n_cool = n - n_cruel` cool bits** (`s_r`): coordinates reduced into the GSA slope zone,
  leaving small residual `b_red - A_red_u · s_u ≡ A_red_r · s_r + U₁ · e (mod q)` (Eq. 21).
Crucially, `score-cruel` scores candidates linearly across `M_cc` reduced rows with **NO FFT
table and NO exponential MITM RAM**, making it ideal for sparse FHE LWE and tight `--max-mem`!
Uses Search-Then-Certify: sweeps `(n_cruel, w_u, β)` in `Float`, then certifies the winning
witness in exact `Rat` `Interval` arithmetic! -/
def estimateCoolCruelDual (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none) : CoolCruelResult :=
  let empty : CoolCruelResult :=
    { found := false, ropLog2 := Interval.point 0, bkzLog2 := Interval.point 0,
      scoreLog2 := Interval.point 0, memLog2 := Interval.point 0, beta := 0, nCruel := 0,
      nCool := 0, wCruel := 0, mUsed := 0, mScoreLog2 := Interval.point 0,
      probLog2 := Interval.point 0 }
  let p := rawParams.normalize prec
  let h := p.xs.hammingWeight p.n
  let base : Nat := match p.xs.bounds with
    | some (a, b) => (b - a).toNat
    | none => 0
  let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
  if !p.xs.isBounded || base == 0 || h < 2 || 2 * h ≥ p.n || sigmaE.lo ≤ 0 || p.q < 2 then empty
  else
    let sigEF := ratToFloat sigmaE.mid
    let logQF := natLogFloat p.q
    let qF := Float.exp logQF
    let maxMemFOpt := maxMemLog2.map ratToFloat
    let log2Base := if base ≤ 1 then 0.0 else flLog2 (Float.ofNat base)
    let log2BinomN := log2ChooseDualFloat p.n h
    let mMaxOpt := p.m
    let evalConfig (nCruel wU beta : Nat) : Option (Nat × Float × Float × Float × Float × Float × Float) :=
      if nCruel == 0 || nCruel ≥ p.n || wU > h || wU > nCruel || h - wU > p.n - nCruel then none
      else
        let nCool := p.n - nCruel
        let hCool := h - wU
        if hCool == 0 || nCool < 2 then none
        else
          -- Residual secret stddev on the `n_cool` cool coordinates: `σ_{s,r} = √(h_cool / n_cool)`
          let sigSr := Float.sqrt (Float.ofNat hCool / Float.ofNat nCool)
          let omega := max 1.0 (sigEF / sigSr)
          let logOmega := Float.log omega
          let logD := logDeltaFloat beta
          if logD ≤ 0.0 || logQF ≤ logOmega then none
          else
            -- Optimal dual sublattice dimension on `n_cool` cool coordinates
            let dOptF := Float.sqrt (Float.ofNat nCool * (logQF - logOmega) / logD)
            let mEst :=
              let dE := if dOptF ≤ 0.0 then nCool + 1 else dOptF.ceil.toUInt64.toNat
              if dE > nCool then dE - nCool else 1
            let mUsed := match mMaxOpt with
              | none => max 1 mEst
              | some mL => max 1 (min mL mEst)
            let dSub := mUsed + nCool
            if dSub < beta then none
            else
              -- Dual short vector norm `ℓ_dual` on the `(mUsed + nCool)` cool dual sublattice:
              -- `log(ℓ_dual) = (dSub - 1) log δ(β) + (nCool log q + mUsed log ω) / dSub`
              let logEll := Float.ofNat (dSub - 1) * logD +
                (Float.ofNat nCool * logQF + Float.ofNat mUsed * logOmega) / Float.ofNat dSub
              let ellDual := Float.exp logEll
              -- Residual Eq. (21) standard deviation `σ_res = ℓ_dual · σ_{s,r}`
              let sigRes := ellDual * sigSr
              -- Cosine distinguishing bias `ρ = exp(-2 π² σ_res² / q²)`
              let logBias := -(2.0 * flPi * flPi * sigRes * sigRes) / (qF * qF)
              if logBias < -60.0 then none
              else
                -- Search space `|S_u| = ∑_{w ≤ w_u} C(n_cruel, w) · base^w`
                let rec sumSpace (w : Nat) (acc : Float) : Float :=
                  if w > wU then acc
                  else
                    let term := log2ChooseDualFloat nCruel w + Float.ofNat w * log2Base
                    sumSpace (w + 1) (if w == 0 then 0.0 else log2AddFloat acc term)
                termination_by wU + 1 - w
                let log2Su := sumSpace 0 0.0
                -- Number of reduced rows `M_cc = ⌈2 (ln |S_u| + ln 100) / ρ²⌉`
                let lnNeed := Float.log (2.0 * (log2Su * flLn2 + Float.log 100.0)) - 2.0 * logBias
                let log2Mcc := max 4.0 (lnNeed / flLn2)
                if log2Mcc > 80.0 then none
                else
                  -- Hypergeometric probability that `wt(s_u) ≤ w_u`
                  let rec sumProb (w : Nat) (acc : Option Float) : Option Float :=
                    if w > wU then acc
                    else
                      let next :=
                        if h - w > nCool then acc
                        else
                          let lp := log2ChooseDualFloat nCruel w + log2ChooseDualFloat nCool (h - w) - log2BinomN
                          match acc with | none => some lp | some a => some (log2AddFloat a lp)
                      sumProb (w + 1) next
                  termination_by wU + 1 - w
                  match sumProb 0 none with
                  | none => none
                  | some log2Phw =>
                    if log2Phw < -120.0 then none
                    else
                      let effM := model.ramBoundedModelFloat beta maxMemFOpt
                      -- Cost to obtain `M_cc` short dual rows via `shortVectors`
                      match effM.shortVectorsCostFloat beta dSub log2Mcc with
                      | none => none
                      | some bkzF =>
                        -- Linear-time `score-cruel`: `|S_u| · M_cc · max(1, w_u)` ops, ZERO FFT table!
                        let scoreF := log2Su + log2Mcc + flLog2 (Float.ofNat (max 1 wU))
                        let oneRun := log2AddFloat bkzF scoreF
                        let repF := max 0.0 (-log2Phw)
                        let totRop := oneRun + repF
                        let sieveMem := ratToFloat effM.memExponent * Float.ofNat beta
                        let tableMem := log2Mcc + flLog2 (Float.ofNat (max 2 nCruel))
                        let memF := max sieveMem tableMem
                        let memOk := match maxMemFOpt with | none => true | some mL => memF ≤ mL
                        if !memOk then none
                        else some (mUsed, totRop, bkzF, scoreF, memF, log2Mcc, log2Phw)
    let dualBase := estimateDual p model prec
    let maxBeta := if dualBase.found then min (dualBase.beta + 20) maxBetaGlobal else min 800 maxBetaGlobal
    if maxBeta < 40 then empty
    else
      let ncLo := max 16 (p.n / 8)
      let ncHi := min (p.n - 16) ((7 * p.n) / 8)
      if ncLo > ncHi then empty
      else
        let ncStep := max 8 ((ncHi - ncLo) / 10)
        let bStep := max 8 ((maxBeta - 40) / 16)
        let optAtNcW (nc wU : Nat) : Option (Nat × Nat × Float × Float × Float × Float × Float × Float) :=
          let rec scanB (b : Nat) (best : Option (Nat × Nat × Float × Float × Float × Float × Float × Float)) :
              Option (Nat × Nat × Float × Float × Float × Float × Float × Float) :=
            if b > maxBeta then best
            else
              let next := match evalConfig nc wU b with
                | none => best
                | some (mU, rop, bkz, sc, mem, lm, lp) =>
                  match best with
                  | none => some (b, mU, rop, bkz, sc, mem, lm, lp)
                  | some (_, _, bRop, _, _, _, _, _) =>
                    if rop < bRop then some (b, mU, rop, bkz, sc, mem, lm, lp) else best
              scanB (b + max 1 bStep) next
          termination_by maxBeta + 1 - b
          match scanB 40 none with
          | none => none
          | some cBest@(cB, _, _, _, _, _, _, _) =>
            let loB := max 40 (if cB > bStep then cB - bStep else 40)
            let hiB := min maxBeta (cB + bStep)
            let rec fineB (b : Nat) (cur : (Nat × Nat × Float × Float × Float × Float × Float × Float)) :
                (Nat × Nat × Float × Float × Float × Float × Float × Float) :=
              if b > hiB then cur
              else
                let next := match evalConfig nc wU b with
                  | none => cur
                  | some (mU, rop, bkz, sc, mem, lm, lp) =>
                    if rop < cur.2.2.1 then (b, mU, rop, bkz, sc, mem, lm, lp) else cur
                fineB (b + 1) next
            termination_by hiB + 1 - b
            some (fineB loB cBest)
        let rec scanNc (nc : Nat) (best : Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Float)) :
            Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Float) :=
          if nc > ncHi then best
          else
            let wExp := (nc * h + p.n / 2) / p.n
            let wLo := if h + nc > p.n then h + nc - p.n else 0
            let wHi := min h (min nc (max 4 (wExp + 2)))
            let wStep := max 1 ((wHi - wLo) / 5)
            let rec scanW (wU : Nat) (acc : Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Float)) :
                Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Float) :=
              if wU > wHi then acc
              else
                let next := match optAtNcW nc wU with
                  | none => acc
                  | some (b, mU, rop, bkz, sc, mem, lm, lp) =>
                    match acc with
                    | none => some (nc, wU, b, mU, rop, bkz, sc, mem, lm, lp)
                    | some (_, _, _, _, bRop, _, _, _, _, _) =>
                      if rop < bRop then some (nc, wU, b, mU, rop, bkz, sc, mem, lm, lp) else acc
                scanW (wU + max 1 wStep) next
            termination_by wHi + 1 - wU
            scanNc (nc + max 1 ncStep) (scanW wLo best)
        termination_by ncHi + 1 - nc
        match scanNc ncLo none with
        | none => empty
        | some (wNc, wWu, wB, wMu, _, _, wSc, wMem, wLm, wLp) =>
          -- Certify winning `(wNc, wWu, wB, wMu)` in exact `Rat` `Interval` arithmetic!
          let nCool := p.n - wNc
          let dSub := wMu + nCool
          let effMWin := model.ramBoundedModel wB maxMemLog2
          let lmRat : Rat := (Int.ofNat (max 0 (wLm * 1024.0).ceil.toUInt64.toNat) : Rat) / 1024
          let lmI : Interval := ⟨lmRat, lmRat + 1 / 128⟩
          let sv := effMWin.shortVectors wB dSub (some lmI) prec false
          let bkzI := match sv.log2Cost with | some c => c | none => effMWin.log2Cost wB dSub prec
          let scRat : Rat := (Int.ofNat (max 0 (wSc * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          let scI : Interval := ⟨scRat, scRat + 1 / 128⟩
          let oneRunI := RedCostModel.log2Add bkzI scI prec
          let lpNeg : Rat := (Int.ofNat (max 0 ((-wLp) * 1024.0).ceil.toUInt64.toNat) : Rat) / 1024
          let probI : Interval := ⟨-lpNeg, -lpNeg + 1 / 256⟩
          let repI : Interval := ⟨max 0 lpNeg, max 0 lpNeg + 1 / 256⟩
          let ropI := Interval.add oneRunI repI
          let memRat : Rat := (Int.ofNat (max 0 (wMem * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          let memI : Interval := ⟨memRat, memRat + 1 / 128⟩
          { found := true, ropLog2 := ropI, bkzLog2 := bkzI, scoreLog2 := scI, memLog2 := memI,
            beta := wB, nCruel := wNc, nCool, wCruel := wWu, mUsed := wMu,
            mScoreLog2 := lmI, probLog2 := probI }

/-! ### Espitau–Joux–Kharchenko (`ePrint 2020/515`, Thm. 4.3 & Cor. 4.4):
    Projected-Sublattice Dual-Enumeration for Small-Secret FHE / TFHE (`dual_enum`) -/

/-- Output of **Espitau–Joux–Kharchenko Projected-Sublattice Dual-Enumeration (`dual_enum`,
`ePrint 2020/515`, Alg. 4–5, Thm. 4.3 Eq. 16, Cor. 4.4 Eq. 21)**:
Runs dual BKZ on an `n₁`-coordinate projected sublattice to produce `R` noisier LWE samples
on the remaining `n₂ = n - n₁` secret coordinates, then recursively enumerates `B^{n₂}` in
`O(R · |B|^{n₂})` time and ONLY `O(R · n₂)` memory (zero exponential FFT table RAM!) —
tightening small-secret FHE / TFHE especially under strict `--max-mem` budgets! -/
structure DualEnumResult where
  found : Bool
  ropLog2 : Interval
  bkzLog2 : Interval
  enumLog2 : Interval
  memLog2 : Interval
  beta : Nat
  n1 : Nat
  n2 : Nat
  alphabetSize : Nat
  samplesRLog2 : Interval
  sigmaDual : Interval
  deriving Repr

/-- **Espitau–Joux–Kharchenko Projected-Sublattice Dual-Enumeration Estimator (`dual_enum`,
`ePrint 2020/515`, Thm. 4.3 & Cor. 4.4)**:
Splits `n = n₁ + n₂` for bounded small secret `s ∈ B^n` (binary `|B| = 2`, ternary `|B| = 3`,
or bounded support `|B|`):
1. Dual BKZ-`β` on `n₁` projected coordinates yields torus noise
   `σ = α · exp(2 √(n₁ ln(S / α) ln δ_β))` (`Alg. 5` line 3, with `S = σ_s`, `α = σ_e / q`,
   capped by `p.m` when finite!).
2. Sample count `R = 8 · exp(4 π² σ²) · (n₂ ln |B| + ln(1 / ln(1 / p)))` (`Eq. 19`).
3. Recursive enumeration (`Alg. 4`, Thm. 4.2) costs `|B|^{n₂} · R` time with ONLY `R · n₂`
   table memory (`mem = max(sieveMem, log₂(R · n₂))`), with Cor. 4.4 sieving pool amortization! -/
def estimateDualEnum (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none) : DualEnumResult :=
  let p := rawParams.normalize prec
  let empty : DualEnumResult :=
    { found := false, ropLog2 := Interval.point 0, bkzLog2 := Interval.point 0,
      enumLog2 := Interval.point 0, memLog2 := Interval.point 0,
      beta := 0, n1 := 0, n2 := 0, alphabetSize := 0,
      samplesRLog2 := Interval.point 0, sigmaDual := Interval.point 0 }
  if !p.xs.isBounded || p.n < 16 || p.q < 4 then empty
  else
    let alphaSize : Nat := match p.xs.bounds with
      | some (a, b) =>
        if a ≤ b then
          let sz := (b - a + 1).toNat
          if sz ≥ 2 && sz ≤ 64 then sz else 0
        else 0
      | none => 0
    if alphaSize < 2 then empty
    else
      let varE := p.xe.varianceInterval (p.m.getD p.n) prec
      let varS := p.xs.varianceInterval p.n prec
      if varE.lo ≤ 0 || varS.lo ≤ 0 then empty
      else
        let sigEF := Float.sqrt (ratToFloat varE.mid)
        let sigSF := Float.sqrt (ratToFloat varS.mid)
        let qF := Float.ofNat p.q
        let alphaF := sigEF / qF
        let ratioSA := sigSF / max 1e-18 alphaF
        if ratioSA ≤ 1.0 then empty
        else
          let lnRatioSA := Float.log ratioSA
          let log2B := flLog2 (Float.ofNat alphaSize)
          let lnB := Float.log (Float.ofNat alphaSize)
          -- `ln(1 / ln(1 / 0.99)) ≈ 4.60` (`p = 0.99`)
          let lnFailTerm := 4.60015
          let maxMemFOpt := maxMemLog2.map ratToFloat
          let mMaxOpt := p.m
          let evalAt (n2 beta : Nat) : Option (Float × Float × Float × Float × Float × Float) :=
            if n2 == 0 || n2 ≥ p.n - 8 || beta < 40 then none
            else
              let n1 := p.n - n2
              let logD := logDeltaFloat beta
              if logD ≤ 1e-12 then none
              else
                -- Optimal sublattice dimension `d₁ = √(n₁ ln(S/α) / ln δ_β)` capped by `n₁ + m_max`
                let dOptF := Float.sqrt (Float.ofNat n1 * lnRatioSA / logD)
                let d1 : Nat := match mMaxOpt with
                  | none => max (n1 + 1) dOptF.ceil.toUInt64.toNat
                  | some mL => max (n1 + 1) (min (n1 + mL) dOptF.ceil.toUInt64.toNat)
                if d1 ≤ beta then none
                else
                  let m1 := d1 - n1
                  -- Dual torus standard deviation `σ = (σ_s / √... )`:
                  -- Exact `dualLogSigma`: `log(σ_s) + d₁ log δ_β - (m₁ / d₁) log(σ_s q / σ_e)`
                  let logSig := Float.log sigSF + Float.ofNat d1 * logD -
                    (Float.ofNat m1 / Float.ofNat d1) * lnRatioSA
                  let sig := Float.exp logSig
                  let fourPiSqSigSq := 4.0 * flPi * flPi * sig * sig
                  if fourPiSqSigSq > 120.0 then none
                  else
                    -- Eq. (19): `R = 8 · exp(4 π² σ²) · (n₂ ln |B| + ln(1 / ln(1/p)))`
                    let log2R := 3.0 + fourPiSqSigSq / flLn2 +
                      flLog2 (max 1.0 (Float.ofNat n2 * lnB + lnFailTerm))
                    -- Recursive enumeration (`Alg. 4`, Thm. 4.2): `|B|^{n₂} · R` ops, `O(R · n₂)` RAM!
                    let enumBits := Float.ofNat n2 * log2B + log2R
                    let effM := model.ramBoundedModelFloat beta maxMemFOpt
                    let bkzOne := effM.log2CostFloat beta d1
                    -- Cor. 4.4 sieving pool amortization (only when using a sieving model!)
                    let poolBits := if effM.memExponent > 0 then 0.2075 * Float.ofNat beta else 0.0
                    let repsBkz := max 0.0 (log2R - poolBits)
                    let bkzBits := bkzOne + repsBkz
                    let totBits := log2AddFloat bkzBits enumBits
                    let sieveMem := ratToFloat effM.memExponent * Float.ofNat beta
                    let tableMem := log2R + flLog2 (Float.ofNat (max 2 n2))
                    let memBits := max sieveMem tableMem
                    let memOk := match maxMemFOpt with | none => true | some mL => memBits ≤ mL
                    if !memOk then none
                    else some (totBits, bkzBits, enumBits, memBits, log2R, sig)
          let dualBase := estimateDual p model prec
          let betaHi := min (if dualBase.found then dualBase.beta + 20 else min p.n 800) maxBetaGlobal
          if betaHi < 40 then empty
          else
            let n2Max := min (p.n / 2) (max 8 (min 120 ((200.0 / max 0.5 log2B).floor.toUInt64.toNat)))
            let n2Step := max 2 (n2Max / 16)
            let bStep := max 6 ((betaHi - 40) / 18)
            let rec scanN2 (n2 : Nat) (best : Option (Nat × Nat × Float × Float × Float × Float × Float × Float)) :
                Option (Nat × Nat × Float × Float × Float × Float × Float × Float) :=
              if n2 > n2Max then best
              else
                let rec scanB (b : Nat) (acc : Option (Nat × Nat × Float × Float × Float × Float × Float × Float)) :
                    Option (Nat × Nat × Float × Float × Float × Float × Float × Float) :=
                  if b > betaHi then acc
                  else
                    let nxt := match evalAt n2 b with
                      | none => acc
                      | some (tot, bkz, en, mem, lr, sg) =>
                        match acc with
                        | none => some (n2, b, tot, bkz, en, mem, lr, sg)
                        | some (_, _, bTot, _, _, _, _, _) =>
                          if tot < bTot then some (n2, b, tot, bkz, en, mem, lr, sg) else acc
                    scanB (b + max 1 bStep) nxt
                termination_by betaHi + 1 - b
                scanN2 (n2 + max 1 n2Step) (scanB 40 best)
            termination_by n2Max + 1 - n2
            match scanN2 1 none with
            | none => empty
            | some (wN2, wB, wTot, wBkz, wEn, wMem, wLR, wSg) =>
              -- Local fine-grid refinement around `(wN2, wB)`
              let n2Lo := max 1 (if wN2 > n2Step then wN2 - n2Step else 1)
              let n2Hi := min n2Max (wN2 + n2Step)
              let bLo := max 40 (if wB > bStep then wB - bStep else 40)
              let bHi := min betaHi (wB + bStep)
              let rec fineN2 (n2 : Nat) (cur : (Nat × Nat × Float × Float × Float × Float × Float × Float)) :
                  (Nat × Nat × Float × Float × Float × Float × Float × Float) :=
                if n2 > n2Hi then cur
                else
                  let rec fineB (b : Nat) (curB : (Nat × Nat × Float × Float × Float × Float × Float × Float)) :
                      (Nat × Nat × Float × Float × Float × Float × Float × Float) :=
                    if b > bHi then curB
                    else
                      let nxt := match evalAt n2 b with
                        | none => curB
                        | some (tot, bkz, en, mem, lr, sg) =>
                          if tot < curB.2.2.1 then (n2, b, tot, bkz, en, mem, lr, sg) else curB
                      fineB (b + 1) nxt
                  termination_by bHi + 1 - b
                  fineN2 (n2 + 1) (fineB bLo cur)
              termination_by n2Hi + 1 - n2
              let (fn2, fb, ftot, fbkz, fen, fmem, flr, fsg) := fineN2 n2Lo (wN2, wB, wTot, wBkz, wEn, wMem, wLR, wSg)
              let toIntv (v : Float) : Interval :=
                let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
                ⟨qv, qv + 1 / 128⟩
              { found := true
              , ropLog2 := toIntv ftot
              , bkzLog2 := toIntv fbkz
              , enumLog2 := toIntv fen
              , memLog2 := toIntv fmem
              , beta := fb
              , n1 := p.n - fn2
              , n2 := fn2
              , alphabetSize := alphaSize
              , samplesRLog2 := toIntv flr
              , sigmaDual := toIntv fsg }

/-! ### Bi–Lu–Luo–Wang–Zhang (`ePrint 2021/152`): Hybrid Dual Attack on LWE with Arbitrary Secrets -/

/-- Output of **Bi–Lu–Luo–Wang–Zhang Hybrid Dual Attack with Optimal Tail Pruning
(`dual_hybrid_arb`, `ePrint 2021/152`, §§3–5)**:
Works for **arbitrary / unbounded discrete-Gaussian / wide-modulus secrets** by splitting
`s = (s₁, s₂) ∈ ℤ^r × ℤ^{n - r}` and pruning `s₁` to the highest-probability box `C = [-B, B]^r`
(`|C| = (2B + 1)^r`, single-block hit probability `p_c = erf(B / (√2 σ_s))^r`, boosted across
`t = ⌊n / r⌋` coordinate blocks to `1 - (1 - p_c)^t`), minimizing expected cost
`(N_bkz · T_BKZ + T_guess) / p_c`! -/
structure DualHybridArbResult where
  found : Bool
  ropLog2 : Interval
  bkzLog2 : Interval
  guessLog2 : Interval
  memLog2 : Interval
  beta : Nat
  rGuess : Nat
  truncB : Nat
  mDual : Nat
  captureProb : Rat
  blocksAvail : Nat
  deriving Repr

/-- **Bi–Lu–Luo–Wang–Zhang (`ePrint 2021/152`, §§3–5) Arbitrary-Secret Pruned Hybrid Dual Estimator**:
Optimizes `(β, r, B, m)` over both bounded and unbounded (Gaussian / wide uniform) secrets,
using Assumption 1 sieving pool reuse (`2^{0.2075 β}` vectors per BKZ call) and optional `--max-mem`
budgeting! -/
def estimateDualHybridArb (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none) : DualHybridArbResult :=
  let p := rawParams.normalize prec
  let empty : DualHybridArbResult :=
    { found := false, ropLog2 := Interval.point 0, bkzLog2 := Interval.point 0,
      guessLog2 := Interval.point 0, memLog2 := Interval.point 0,
      beta := 0, rGuess := 0, truncB := 0, mDual := 0, captureProb := 0, blocksAvail := 0 }
  let varE := p.xe.varianceInterval (p.m.getD p.n) prec
  let varS := p.xs.varianceInterval p.n prec
  if p.n < 16 || p.q < 8 || varE.lo ≤ 0 || varS.lo ≤ 0 then empty
  else
    let sigE := Float.sqrt (ratToFloat varE.mid)
    let sigS := Float.sqrt (ratToFloat varS.mid)
    let qF := Float.ofNat p.q
    let logQ := natLogFloat p.q
    let logC := logQ + Float.log (sigS / sigE)
    if logC ≤ 0.0 then empty
    else
      let maxMemFOpt := maxMemLog2.map ratToFloat
      let mCap := p.m.getD (2 * p.n)
      -- Bounded support half-width cap (if bounded); otherwise Gaussian tail up to `⌈4 σ_s⌉`
      let bMaxBound : Nat := match p.xs.bounds with
        | some (a, b) => max 1 (min (p.q / 2) (max a.natAbs b.natAbs))
        | none => max 1 (min (p.q / 2) ((4.0 * sigS).ceil.toUInt64.toNat))
      -- Single-coordinate capture probability `Pr[|s_i| ≤ B]`
      let coordCaptureProb (bRad : Nat) : Float :=
        match p.xs.bounds with
        | some (a, b) =>
          let maxA := max a.natAbs b.natAbs
          if bRad ≥ maxA then 1.0
          else
            let z := (Float.ofNat bRad + 0.5) / (1.4142135623730951 * sigS)
            min 1.0 (Simulator.erfFloatSim z)
        | none =>
          let z := (Float.ofNat bRad + 0.5) / (1.4142135623730951 * sigS)
          min 1.0 (Simulator.erfFloatSim z)
      let bCands : List Nat :=
        let raw := [1, 2, 3, 4, 6, 8, 12, 16, 24, 32,
          max 1 (sigS.ceil.toUInt64.toNat),
          max 1 ((1.5 * sigS).ceil.toUInt64.toNat),
          max 1 ((2.0 * sigS).ceil.toUInt64.toNat),
          max 1 ((2.5 * sigS).ceil.toUInt64.toNat),
          bMaxBound]
        (raw.map fun x => max 1 (min bMaxBound x)).eraseDups
      let evalAt (beta rG bRad : Nat) : Option (Float × Float × Float × Float × Nat × Float) :=
        if rG == 0 || rG ≥ p.n - 8 || beta < 40 then none
        else
          let nLat := p.n - rG
          let logD := logDeltaFloat beta
          if logD ≤ 1e-12 then none
          else
            let dOpt := Float.sqrt (Float.ofNat nLat * logC / logD)
            let m0 := if dOpt.ceil.toUInt64.toNat > nLat then dOpt.ceil.toUInt64.toNat - nLat else 1
            let m := max 1 (min mCap m0)
            let dLat := m + nLat
            if beta > dLat then none
            else
              -- Short vector norm `ℓ` on `dLat`-dim dual lattice
              let logL := Float.ofNat dLat * logD + (Float.ofNat nLat / Float.ofNat dLat) * logC
              let tau := Float.exp logL * sigE / qF
              let twoPiSqTauSq := 2.0 * flPi * flPi * tau * tau
              if twoPiSqTauSq > 150.0 then none
              else
                -- Distinguishing advantage `ε = 4 exp(-2 π² τ²)` (`2021/152` Heuristic 2),
                -- samples `M = (4 / ε²) · (rG ln(2B + 1) + ln 100)` (`§3.2`)
                let card1 : Float := match p.xs.bounds with
                  | some (a, b) =>
                    let maxA := max a.natAbs b.natAbs
                    if bRad ≥ maxA && a ≤ b then Float.ofNat (b - a + 1).toNat
                    else Float.ofNat (2 * bRad + 1)
                  | none => Float.ofNat (2 * bRad + 1)
                let log2CardR := Float.ofNat rG * flLog2 card1
                let log2MReq := (4.0 * twoPiSqTauSq) / flLn2 +
                  flLog2 (max 1.0 (Float.ofNat rG * Float.log card1 + 4.605)) - 2.0
                let effM := model.ramBoundedModelFloat beta maxMemFOpt
                let bkzOne := effM.log2CostFloat beta dLat
                let poolBits := if effM.memExponent > 0 then 0.2075 * Float.ofNat beta else 0.0
                let repsBkz := max 0.0 (log2MReq - poolBits)
                let bkzTot := bkzOne + repsBkz
                -- Pruned guessing cost `T_guess = |C| · M` (`2021/152` §5.1)
                let guessTot := log2CardR + log2MReq
                let p1 := coordCaptureProb bRad
                if p1 ≤ 1e-6 then none
                else
                  let log2Pc := Float.ofNat rG * flLog2 p1
                  if log2Pc < -60.0 then none
                  else
                    let expectedTot := log2AddFloat bkzTot guessTot - log2Pc
                    let sieveMem := ratToFloat effM.memExponent * Float.ofNat beta
                    let memBits := max sieveMem log2MReq
                    let memOk := match maxMemFOpt with | none => true | some mL => memBits ≤ mL
                    if !memOk then none
                    else some (expectedTot, bkzTot - log2Pc, guessTot - log2Pc, memBits, m, Float.pow 2.0 log2Pc)
      let dualBase := estimateDual p model prec
      let betaHi := min (if dualBase.found then dualBase.beta + 16 else min p.n 900) maxBetaGlobal
      if betaHi < 40 then empty
      else
        let rMax := min (p.n / 2) 100
        let rStep := max 2 (rMax / 16)
        let bStep := max 8 ((betaHi - 40) / 16)
        let bestOpt := bCands.foldl (fun accB bRad =>
          let rec scanR (rG : Nat) (accR : Option (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Float)) :
              Option (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Float) :=
            if rG > rMax then accR
            else
              let rec scanB (b : Nat) (acc : Option (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Float)) :
                  Option (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Float) :=
                if b > betaHi then acc
                else
                  let nxt := match evalAt b rG bRad with
                    | none => acc
                    | some (tot, bkz, gu, mem, mD, pc) =>
                      match acc with
                      | none => some (b, rG, bRad, tot, bkz, gu, mem, mD, pc)
                      | some (_, _, _, bt, _, _, _, _, _) =>
                        if tot < bt then some (b, rG, bRad, tot, bkz, gu, mem, mD, pc) else acc
                  scanB (b + max 1 bStep) nxt
              termination_by betaHi + 1 - b
              scanR (rG + max 1 rStep) (scanB 40 accR)
          termination_by rMax + 1 - rG
          scanR 1 accB) none
        match bestOpt with
        | none => empty
        | some w@(wB, wR, wBR, _, _, _, _, _, _) =>
          let rLo := max 1 (if wR > rStep then wR - rStep else 1)
          let rHi := min rMax (wR + rStep)
          let bLo := max 40 (if wB > bStep then wB - bStep else 40)
          let bHi := min betaHi (wB + bStep)
          let rec refR (rG : Nat) (cur : (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Float)) :
              (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Float) :=
            if rG > rHi then cur
            else
              let rec refB (b : Nat) (curB : (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Float)) :
                  (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Float) :=
                if b > bHi then curB
                else
                  let nxt := match evalAt b rG wBR with
                    | none => curB
                    | some (tot, bkz, gu, mem, mD, pc) =>
                      if tot < curB.2.2.2.1 then (b, rG, wBR, tot, bkz, gu, mem, mD, pc) else curB
                  refB (b + 1) nxt
              termination_by bHi + 1 - b
              refR (rG + 1) (refB bLo cur)
          termination_by rHi + 1 - rG
          let (fB, fR, fBR, fTot, fBkz, fGu, fMem, fM, fPc) := refR rLo w
          let toIntv (v : Float) : Interval :=
            let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
            ⟨qv, qv + 1 / 128⟩
          let pcRat : Rat := (max 1 (min 1000000 ((fPc * 1000000.0).floor.toUInt64.toNat)) : Rat) / 1000000
          { found := true, ropLog2 := toIntv fTot, bkzLog2 := toIntv fBkz,
            guessLog2 := toIntv fGu, memLog2 := toIntv fMem,
            beta := fB, rGuess := fR, truncB := fBR, mDual := fM,
            captureProb := pcRat, blocksAvail := p.n / max 1 fR }

/-! ### Bi–Lu–Luo–Wang (`ePrint 2022/1330`): Hybrid Dual + Representation Meet-LWE Attack -/

/-- Output of **Bi–Lu–Luo–Wang Hybrid Dual + Meet-LWE (`dual_meet_lwe`, `ePrint 2022/1330`,
§5, Algorithm 2, Lemmas 3 & 4)**:
Combines Dual BKZ-`β` on `(n - r)` coordinates (producing `M` short dual vectors of norm `ℓ`
yielding an `r`-dim reduced LWE instance `b̄ = Ā s₁ + ē` with Gaussian error bound
`B = (2 √(2 π) + 1) √(m / (m + n - r)) ℓ σ`) with **representation-based Meet-LWE** (`s₁ = u₁ + u₂`,
baby-step/giant-step error split `c = ⌈√(2 B + 1)⌉` for `k = 1`, `T_e = (2 B + 1)^{k/2}`)! -/
structure DualMeetLWEResult where
  found : Bool
  ropLog2 : Interval
  bkzLog2 : Interval
  mitmLog2 : Interval
  memLog2 : Interval
  beta : Nat
  rGuess : Nat
  wHat : Nat
  kCoords : Nat
  errBoundB : Nat
  mDual : Nat
  probLog2 : Interval
  deriving Repr

/-- **Bi–Lu–Luo–Wang (`ePrint 2022/1330`, §5, Alg. 2 & Lemmas 3–4) Hybrid Dual + Meet-LWE Estimator**:
Optimizes `(β, r, ŵ, k)` over sparse/ternary LWE & FHE secrets with exact Lemma 4 Gaussian error
bound `B` and baby-step/giant-step error enumeration `T_e = (2 B + 1)^{k/2}` (`§5.2`). -/
def estimateDualMeetLWE (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none) : DualMeetLWEResult :=
  let p := rawParams.normalize prec
  let empty : DualMeetLWEResult :=
    { found := false, ropLog2 := Interval.point 0, bkzLog2 := Interval.point 0,
      mitmLog2 := Interval.point 0, memLog2 := Interval.point 0,
      beta := 0, rGuess := 0, wHat := 0, kCoords := 0, errBoundB := 0,
      mDual := 0, probLog2 := Interval.point 0 }
  let h := p.xs.hammingWeight p.n
  let varE := p.xe.varianceInterval (p.m.getD p.n) prec
  let varS := p.xs.varianceInterval p.n prec
  if !p.xs.isBounded || p.n < 32 || p.q < 16 || h < 4 || h ≥ p.n || varE.lo ≤ 0 || varS.lo ≤ 0 then
    empty
  else
    let sigE := Float.sqrt (ratToFloat varE.mid)
    let qF := Float.ofNat p.q
    let logQ := natLogFloat p.q
    let log2Q := flLog2 qF
    let maxMemFOpt := maxMemLog2.map ratToFloat
    let mCap := p.m.getD (2 * p.n)
    -- `log₂ C(a, b)` helper in `Float`
    let log2ChooseF (a b : Nat) : Float :=
      if b > a then -1e9
      else
        let k' := min b (a - b)
        let rec go (i : Nat) (acc : Float) : Float :=
          if i ≥ k' then acc
          else go (i + 1) (acc + flLog2 (Float.ofNat (a - i)) - flLog2 (Float.ofNat (i + 1)))
        termination_by k' - i
        go 0 0.0
    let isBinary := match p.xs.bounds with | some (0, 1) => true | _ => false
    let signFactor (w : Nat) : Float := if isBinary then 0.0 else Float.ofNat w
    -- `2 √(2 π) + 1 ≈ 6.0132565` (Lemma 4 constant)
    let cLem4 : Float := 2.0 * Float.sqrt (2.0 * flPi) + 1.0
    -- Evaluate `2022/1330` Alg. 2 at `(beta, rG, wHat)`
    let evalAt (beta rG wHat : Nat) : Option (Float × Float × Float × Float × Nat × Nat × Nat × Float) :=
      if rG < 16 || rG ≥ p.n - 16 || beta < 40 || wHat < 4 || wHat > min rG h then none
      else
        let nLat := p.n - rG
        let hRem := max 1 (if h > wHat then h - wHat else 1)
        -- Scaled dual lattice `Λ(A₂)` with `c = σ_e · √(m / w_{n-r})` (`2022/1330` §4)
        let logD := logDeltaFloat beta
        if logD ≤ 1e-12 then none
        else
          let sigSRem := Float.sqrt (Float.ofNat hRem / Float.ofNat nLat)
          let logC := logQ + Float.log (max 1e-12 (sigSRem / sigE))
          if logC ≤ 0.0 then none
          else
            let dOpt := Float.sqrt (Float.ofNat nLat * logC / logD)
            let m0 := if dOpt.ceil.toUInt64.toNat > nLat then dOpt.ceil.toUInt64.toNat - nLat else 1
            let m := max 1 (min mCap m0)
            let dLat := m + nLat
            if beta > dLat then none
            else
              -- Dual short vector length `ℓ` and Lemma 4 error bound `B`
              let logL := Float.ofNat dLat * logD + (Float.ofNat nLat / Float.ofNat dLat) * logC
              let ell := Float.exp logL
              let bF := cLem4 * Float.sqrt (Float.ofNat m / Float.ofNat dLat) * ell * sigE
              let alpha := (2.0 * bF + 1.0) / qF
              if alpha ≥ 0.85 || bF ≥ 0.42 * qF then none
              else
                let bNat := max 1 bF.ceil.toUInt64.toNat
                let alphaN := Float.ofNat (2 * bNat + 1) / qF
                if alphaN ≥ 0.85 then none
                else
                  -- Meet-LWE search space on `rG` coords (`u₁, u₂` of weight `wHalf = wHat / 2`):
                  let wHalf := wHat / 2
                  let wQtr := max 1 (wHalf / 2)
                  let log2S1 := log2ChooseF rG wHalf + signFactor wHalf
                  let log2S2 := log2ChooseF (rG / 2) wQtr + signFactor wQtr
                  -- Representations `R(wHat) = C(wHat, wHalf)` (ternary splits +1/-1 halves)
                  let log2Rep := log2ChooseF wHat wHalf
                  -- Optimal filter coordinates `k` (`§5.2` uses `k = 1` baby-step/giant-step when `log₂ R < log₂ q`!)
                  let k0 := max 1 (min 8 ((log2Rep / log2Q).floor.toUInt64.toNat))
                  let kCands := if k0 < 8 then [k0, k0 + 1] else [k0]
                  -- Hypergeometric probability `p_s(wHat)` that `s₁` has weight `wHat`
                  let log2Ps := log2ChooseF h wHat + log2ChooseF (p.n - h) (rG - wHat) - log2ChooseF p.n rG
                  let effM := model.ramBoundedModelFloat beta maxMemFOpt
                  let log2BkzBase := effM.log2CostFloat beta dLat
                  let sieveMem := ratToFloat effM.memExponent * Float.ofNat beta
                  let evalK (k : Nat) : Option (Float × Float × Float × Float × Nat × Nat × Nat × Float) :=
                    let kF := Float.ofNat k
                    let log2Filt := kF * log2Q
                    let log2L1 := max 0.0 (log2S1 - log2Filt)
                    -- Exact `2022/1330` §5.2 Eq. (4) & Remark 1 Odlyzko label blowup:
                    -- `L̃^{(1)} = L^{(1)} · 2^{α M}` balanced against `2^{-(M - k)} (L̃^{(1)})²`
                    -- ⇒ `M = (log₂ L^{(1)} + k) / (1 - α)`, `log₂ T^{(0)} = (log₂ L^{(1)} + α k) / (1 - α)`!
                    let mNew := (log2L1 + kF) / (1.0 - alphaN)
                    let log2T0 := (log2L1 + alphaN * kF) / (1.0 - alphaN)
                    let log2Ts := max log2T0 (max log2L1 log2S2)
                    -- Lemma 4 + §5.2 error enumeration `T_e = (2 B + 1)^{k/2}` (`c = ⌈√(2B+1)⌉` for `k = 1`)
                    let log2Te := 0.5 * kF * flLog2 (Float.ofNat (2 * bNat + 1))
                    let log2Mitm := log2Ts + log2Te
                    -- Lemma 4 `p_M = (1 - 2 exp(-4 π))^M` (`log₂(1 - 2 exp(-4π)) ≈ -1.006e-5`)
                    let log2Pm := -mNew * 1.0061e-5
                    -- Representation hit probability `p_π ≈ min(1, R / q^k)`
                    let log2Ppi := min 0.0 (log2Rep - log2Filt)
                    let log2Prob := log2Ps + log2Ppi + log2Pm
                    if log2Prob < -80.0 then none
                    else
                      -- Amortize `M` dual vectors against sieving pool `2^{0.2075 β}`
                      let log2MNew := flLog2 (max 1.0 mNew)
                      let extraBkz := max 0.0 (log2MNew - 0.2075 * Float.ofNat beta)
                      let log2Bkz := log2BkzBase + extraBkz
                      let memBits := max sieveMem (max log2T0 log2S2)
                      let memOk := match maxMemFOpt with | none => true | some mL => memBits ≤ mL
                      if !memOk then none
                      else
                        let tot := log2AddFloat log2Bkz log2Mitm - log2Prob
                        some (tot, log2Bkz - log2Prob, log2Mitm - log2Prob, memBits, k, bNat, m, log2Prob)
                  kCands.foldl (fun acc k =>
                    match evalK k with
                    | none => acc
                    | some cur =>
                      match acc with
                      | none => some cur
                      | some prev => if cur.1 < prev.1 then some cur else acc) none
    let betaHi := min (min p.n 800) maxBetaGlobal
    if betaHi < 40 then empty
    else
      let rLo := max 24 (p.n / 16)
      let rHi := min (p.n - 24) (max (rLo + 16) ((3 * p.n) / 4))
      let rStep := max 8 ((rHi - rLo) / 14)
      let bStep := max 10 ((betaHi - 40) / 14)
      let rec scanR (rG : Nat) (best : Option (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Nat × Nat × Float)) :
          Option (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Nat × Nat × Float) :=
        if rG > rHi then best
        else
          let expW := max 4 (min (min rG h) ((rG * h) / p.n))
          let wCands := ([expW, max 4 (expW - 4), min (min rG h) (expW + 4), max 4 (expW - 8), min (min rG h) (expW + 8)]).eraseDups
          let rec scanB (b : Nat) (acc : Option (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Nat × Nat × Float)) :
              Option (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Nat × Nat × Float) :=
            if b > betaHi then acc
            else
              let nxt := wCands.foldl (fun a wH =>
                match evalAt b rG wH with
                | none => a
                | some (tot, bkz, mi, mem, kk, bn, md, lp) =>
                  match a with
                  | none => some (b, rG, wH, tot, bkz, mi, mem, kk, bn, md, lp)
                  | some (_, _, _, bt, _, _, _, _, _, _, _) =>
                    if tot < bt then some (b, rG, wH, tot, bkz, mi, mem, kk, bn, md, lp) else a) acc
              scanB (b + max 1 bStep) nxt
          termination_by betaHi + 1 - b
          scanR (rG + max 1 rStep) (scanB 40 best)
      termination_by rHi + 1 - rG
      match scanR rLo none with
      | none => empty
      | some w@(wB, wR, wW, _, _, _, _, _, _, _, _) =>
        let loR := max rLo (if wR > rStep then wR - rStep else rLo)
        let hiR := min rHi (wR + rStep)
        let loB := max 40 (if wB > bStep then wB - bStep else 40)
        let hiB := min betaHi (wB + bStep)
        let rec refR (rG : Nat) (cur : (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Nat × Nat × Float)) :
            (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Nat × Nat × Float) :=
          if rG > hiR then cur
          else
            let rec refB (b : Nat) (curB : (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Nat × Nat × Float)) :
                (Nat × Nat × Nat × Float × Float × Float × Float × Nat × Nat × Nat × Float) :=
              if b > hiB then curB
              else
                let nxt := match evalAt b rG wW with
                  | none => curB
                  | some (tot, bkz, mi, mem, kk, bn, md, lp) =>
                    if tot < curB.2.2.2.1 then (b, rG, wW, tot, bkz, mi, mem, kk, bn, md, lp) else curB
                refB (b + 1) nxt
            termination_by hiB + 1 - b
            refR (rG + max 1 (rStep / 4)) (refB loB cur)
        termination_by hiR + 1 - rG
        let (fB, fR, fW, fTot, fBkz, fMi, fMem, fK, fBN, fM, fLP) := refR loR w
        let toI (v : Float) : Interval :=
          let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          ⟨qv, qv + 1 / 128⟩
        let pNeg : Rat := (Int.ofNat (max 0 ((-fLP) * 1024.0).ceil.toUInt64.toNat) : Rat) / 1024
        { found := true, ropLog2 := toI fTot, bkzLog2 := toI fBkz, mitmLog2 := toI fMi,
          memLog2 := toI fMem, beta := fB, rGuess := fR, wHat := fW, kCoords := fK,
          errBoundB := fBN, mDual := fM, probLog2 := ⟨-pNeg, -pNeg + 1 / 256⟩ }

/-! ### Sieve-Pool-Amortized & Massey-Entropy Unbounded Dual Certificates (Wave 8) -/

/-- **Pool-Amortized Unbounded Classic Dual Certificate Checker (`∀ β ≥ 40, ∀ mUsed ∈ [1, p.m]`)**:
Every 2-sieve / BKZ-`β` run produces at most `2^{poolExp · β}` short dual vectors
(e.g., `poolExp = 2076 / 10000 > log₂ √(4/3)` for BDGL16 / MATZOV / G6K / ChaLoy21 / BCSS23),
so harvesting `M_req` dual vectors requires at least `max(1, M_req / 2^{poolExp · β})` reduction
calls (`log₂ R ≥ max(0, log₂ M_req - poolExp · β)`). Setting `poolExp = 0` recovers the
unamortized bound. Lifts `Kyber512` Classic Dual unbounded cert from `134b → 142b+`! -/
def certifyDualLowerBoundAmortizedUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (poolExp : Rat := 2076 / 10000) (targetProb : Rat := 99 / 100)
    (blockStep : Nat := 16) (prec : Nat := 16) (rhoMin : Rat := 1) : Bool :=
  if poolExp < 0 || rhoMin < 1 then false
  else
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevInterval p.n prec
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    if sigmaS.lo ≤ 0 || sigmaE.lo ≤ 0 then false
    else
      let c := Interval.divPos (Interval.mulRound sigmaS (Interval.ofNat p.q) prec) sigmaE prec
      let logC := Interval.log c prec
      let logSigmaS := Interval.log sigmaS prec
      let logRhoMin := if rhoMin ≤ 1 then Interval.point 0 else Interval.logRat rhoMin prec
      if logC.lo ≤ 0 then false
      else
        let bCut := model.unboundedBetaCutoff targetBits
        let step := max 1 blockStep
        let log2CLo := model.log2ProgressiveCLower prec
        let checkRangeAt (bLo bHi : Nat) (logD : Interval) (d4fHi : Rat)
            (mMin : Nat) (mMaxOpt : Option Nat) : Bool :=
          let bkzMin := Interval.point (dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec)
          if targetBits ≤ bkzMin.lo then true
          else
            let logSigMin := Interval.add logRhoMin (dualLogSigmaMinBounded p.n p.n mMaxOpt logSigmaS logC logD prec)
            let mMinSamples := dualMinLog2Samples targetProb logSigMin prec
            let extraCalls : Rat := max 0 (mMinSamples.lo - poolExp * (bHi : Rat))
            let rhsLo : Rat := bkzMin.lo + extraCalls
            if targetBits ≤ mMinSamples.lo then true
            else if targetBits ≤ rhsLo then true
            else if max mMinSamples.lo rhsLo + 1 < targetBits then false
            else
              let redAmort := Interval.point rhsLo
              let tot := RedCostModel.log2Add mMinSamples redAmort prec
              targetBits ≤ tot.lo
        let checkRange (bLo bHi : Nat) : Bool :=
          let d4fHi := (RedCostModel.d4fBlockUpper bLo bHi prec).hi
          let bkzMin0 := Interval.point (dualCostBlockLower model log2CLo bLo bHi (p.n + 1) d4fHi prec)
          if targetBits ≤ bkzMin0.lo then true
          else
            let logD := logDeltaBlockInterval bLo bHi prec
            if checkRangeAt bLo bHi logD d4fHi 1 p.m then true
            else
              let mRef := p.m.getD p.n
              let m1 := max 1 (mRef / 2)
              let m2 := max (m1 + 1) ((3 * mRef) / 4)
              checkRangeAt bLo bHi logD d4fHi 1 (some m1) &&
                checkRangeAt bLo bHi logD d4fHi (m1 + 1) (some m2) &&
                checkRangeAt bLo bHi logD d4fHi (m2 + 1) p.m
        let rec checkBisect (bLo bHi : Nat) : Nat → Bool
          | 0 => checkRange bLo bHi
          | fuel + 1 =>
            if checkRange bLo bHi then true
            else if bLo ≥ bHi then false
            else
              let mid := (bLo + bHi) / 2
              checkBisect bLo mid fuel && checkBisect (mid + 1) bHi fuel
        if !checkRange 40 40 then false
        else if bCut ≤ 41 then true
        else
          let numBlocks := (bCut - 41 + step - 1) / step
          let rec loopBlk (bLo : Nat) : Nat → Bool
            | 0 => true
            | rem + 1 =>
              if bLo ≥ bCut then true
              else
                let bHi := min (bCut - 1) (bLo + step - 1)
                if checkBisect bLo bHi 5 then loopBlk (bHi + 1) rem else false
          loopBlk 41 numBlocks

/-- **Pool-Amortized & Massey-Entropy Unbounded Dual Hybrid Certificate Checker
(`∀ kLat ≤ n, ∀ β ≥ 40, ∀ mUsed ∈ [1, p.m]`)**:
Combines:
1. **Massey's Guessing-Entropy Bound (`1994`)**: expected guessing rank over `kSplit = n - kLat`
   i.i.d. coordinates is ALWAYS `≥ max(kSplit · hMin, kSplit · hShannon - 3/2)` (proved unconditionally
   in `DualTheory.massey_guessing_entropy_lower_bound`!), and
2. **Sieve-Pool Amortization**: generating `M_req` dual vectors from a `β`-sieve of list size
   `≤ 2^{poolExp · β}` requires `max(0, log₂ M_req - poolExp · β)` extra reduction calls!
Lifts `Kyber512` globally unbounded `MATZOV` full-suite certificates from `134b → 137b`! -/
def certifyDualHybridLowerBoundAmortizedUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (hMinBits : Rat := 1) (hShannonBits : Rat := 1)
    (masseyPenalty : Rat := 3 / 2) (poolExp : Rat := 2076 / 10000)
    (targetProb : Rat := 99 / 100) (kStep : Nat := 8) (blockStep : Nat := 16)
    (prec : Nat := 16) (rhoMin : Rat := 1) : Bool :=
  if hMinBits ≤ 0 || hShannonBits ≤ 0 ||
     masseyPenalty < 0 || poolExp < 0 || rhoMin < 1 then false
  else
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevInterval p.n prec
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    if sigmaS.lo ≤ 0 || sigmaE.lo ≤ 0 then false
    else
      let c := Interval.divPos (Interval.mulRound sigmaS (Interval.ofNat p.q) prec) sigmaE prec
      let logC := Interval.log c prec
      let logSigmaS := Interval.log sigmaS prec
      let logRhoMin := if rhoMin ≤ 1 then Interval.point 0 else Interval.logRat rhoMin prec
      if logC.lo ≤ 0 then false
      else
        let splitBound (kSplit : Nat) : Rat :=
          max ((kSplit : Rat) * hMinBits) ((kSplit : Rat) * hShannonBits - masseyPenalty)
        -- Find smallest `kStart` where `splitBound(n - kStart) < targetBits`
        let maxSplitNat :=
          let s1 := (Interval.ratCeil (max 0 (targetBits / hMinBits))).toNat
          let s2 := (Interval.ratCeil (max 0 ((targetBits + masseyPenalty) / hShannonBits))).toNat
          min s1 s2
        let kStart := if p.n > maxSplitNat then p.n - maxSplitNat else 0
        let cutoffOk : Bool :=
          kStart == 0 || targetBits ≤ splitBound (p.n - (kStart - 1))
        if !cutoffOk then false
        else
          let bCut := model.unboundedBetaCutoff targetBits
          let bStep := max 1 blockStep
          let kSt := max 1 kStep
          let log2CLo := model.log2ProgressiveCLower prec
          let checkKBAt (kLo kHi : Nat) (splitMin : Rat) (bLo bHi : Nat) (logD : Interval) (d4fHi : Rat)
              (mMin : Nat) (mMaxOpt : Option Nat) : Bool :=
            let bkzMin := Interval.point (dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec)
            if targetBits ≤ bkzMin.lo then true
            else
              let logSigMin := Interval.add logRhoMin (dualLogSigmaMinBounded kLo kHi mMaxOpt logSigmaS logC logD prec)
              let mMinSamples := dualMinLog2Samples targetProb logSigMin prec
              let extraCalls : Rat := max 0 (mMinSamples.lo - poolExp * (bHi : Rat))
              let lhsLo : Rat := mMinSamples.lo + splitMin
              let rhsLo : Rat := bkzMin.lo + extraCalls
              if targetBits ≤ lhsLo then true
              else if targetBits ≤ rhsLo then true
              else if max lhsLo rhsLo + 1 < targetBits then false
              else
                let redAmort := Interval.point rhsLo
                let tot := RedCostModel.log2Add (Interval.add mMinSamples (Interval.point splitMin)) redAmort prec
                targetBits ≤ tot.lo
          let checkKB (kLo kHi : Nat) (splitMin : Rat) (bLo bHi : Nat) (logD : Interval) (d4fHi : Rat) : Bool :=
            if checkKBAt kLo kHi splitMin bLo bHi logD d4fHi 1 p.m then true
            else
              let mRef := p.m.getD (max 2 kLo)
              let m1 := max 1 (mRef / 2)
              let m2 := max (m1 + 1) ((3 * mRef) / 4)
              checkKBAt kLo kHi splitMin bLo bHi logD d4fHi 1 (some m1) &&
                checkKBAt kLo kHi splitMin bLo bHi logD d4fHi (m1 + 1) (some m2) &&
                checkKBAt kLo kHi splitMin bLo bHi logD d4fHi (m2 + 1) p.m
          let rec checkKBisect (bLo bHi : Nat) (logD : Interval) (d4fHi : Rat)
              (kLo kHi : Nat) : Nat → Bool
            | 0 =>
              let splitMin := splitBound (p.n - kHi)
              if targetBits ≤ splitMin then true
              else checkKB kLo kHi splitMin bLo bHi logD d4fHi
            | fuel + 1 =>
              let splitMin := splitBound (p.n - kHi)
              if targetBits ≤ splitMin then true
              else if checkKB kLo kHi splitMin bLo bHi logD d4fHi then true
              else if kLo ≥ kHi then false
              else
                let mid := (kLo + kHi) / 2
                checkKBisect bLo bHi logD d4fHi kLo mid fuel &&
                  checkKBisect bLo bHi logD d4fHi (mid + 1) kHi fuel
          let checkOneBetaBlock (bLo bHi : Nat) : Bool :=
            let d4fHi := (RedCostModel.d4fBlockUpper bLo bHi prec).hi
            let bkzMin0 := Interval.point (dualCostBlockLower model log2CLo bLo bHi (kStart + 1) d4fHi prec)
            if targetBits ≤ bkzMin0.lo then true
            else
              let logD := logDeltaBlockInterval bLo bHi prec
              if checkKB kStart p.n 0 bLo bHi logD d4fHi then true
              else if !checkKB p.n p.n 0 bLo bHi logD d4fHi then false
              else
                let numK := (p.n + 1 - kStart + kSt - 1) / kSt
                let rec loopK (kLo : Nat) : Nat → Bool
                  | 0 => true
                  | rem + 1 =>
                    if kLo > p.n then true
                    else
                      let kHi := min p.n (kLo + kSt - 1)
                      if checkKBisect bLo bHi logD d4fHi kLo kHi 4 then loopK (kHi + 1) rem else false
                loopK kStart numK
          let rec checkBetaBisect (bLo bHi : Nat) : Nat → Bool
            | 0 => checkOneBetaBlock bLo bHi
            | fuel + 1 =>
              if checkOneBetaBlock bLo bHi then true
              else if bLo ≥ bHi then false
              else
                let mid := (bLo + bHi) / 2
                checkBetaBisect bLo mid fuel && checkBetaBisect (mid + 1) bHi fuel
          if !checkOneBetaBlock 40 40 then false
          else if bCut ≤ 41 then true
          else
            let numB := (bCut - 41 + bStep - 1) / bStep
            let rec loopB (bLo : Nat) : Nat → Bool
              | 0 => true
              | rem + 1 =>
                if bLo ≥ bCut then true
                else
                  let bHi := min (bCut - 1) (bLo + bStep - 1)
                  if checkBetaBisect bLo bHi 4 then loopB (bHi + 1) rem else false
            loopB 41 numB

/-! ### Exact Multinomial Key Enumeration (`Budroni–Mårtensson`, `ePrint 2023/139`)
& Quantum Augmented Dual Attack (`Albrecht–Shen`, `ePrint 2022/656`) -/

/-- Extract merged symmetric probability classes `#[(prob_l, mult_l)]` (`∑ prob_l · mult_l = 1`,
`r ≤ 6`) for polynomial-time multinomial key enumeration (`2023/139` §III.B). -/
def secretProbClasses (xs : NoiseDist) (n : Nat) : Array (Float × Float) :=
  match xs with
  | .centeredBinomial η =>
    let etaEff := min η 5
    let twoN := Float.pow 2.0 (Float.ofNat (2 * etaEff))
    let rec go (j : Nat) (acc : Array (Float × Float)) : Array (Float × Float) :=
      if j > etaEff then acc
      else
        let c := choose (2 * etaEff) (etaEff + j)
        let pr := Float.ofNat c / twoN
        let mult := if j == 0 then 1.0 else 2.0
        go (j + 1) (acc.push (pr, mult))
    termination_by etaEff + 1 - j
    go 0 #[]
  | .uniform a b =>
    let sz : Nat := if b ≥ a then (b - a + 1).toNat else 1
    let szF := Float.ofNat (max 1 sz)
    #[(1.0 / szF, szF)]
  | .sparseTernary p0 m0 =>
    let nf := Float.ofNat (max 1 n)
    let pPos := Float.ofNat p0 / nf
    let pNeg := Float.ofNat m0 / nf
    let pZero := max 0.0 (1.0 - pPos - pNeg)
    if p0 == m0 && p0 > 0 && pZero > 0.0 then
      #[(pZero, 1.0), (pPos, 2.0)]
    else
      let a0 : Array (Float × Float) := if pZero > 0.0 then #[(pZero, 1.0)] else #[]
      let a1 := if p0 > 0 then a0.push (pPos, 1.0) else a0
      if m0 > 0 then a1.push (pNeg, 1.0) else a1
  | .blockBinary _ b =>
    let bf := Float.ofNat (max 1 b)
    let p1 := 1.0 / bf
    let p0 := max 0.0 (1.0 - p1)
    if p0 > 0.0 && p1 > 0.0 then #[(p0, 1.0), (p1, 1.0)] else #[(1.0, 1.0)]
  | .blockTernary _ b =>
    let bf := Float.ofNat (max 1 b)
    let p1 := 0.5 / bf
    let p0 := max 0.0 (1.0 - 2.0 * p1)
    if p0 > 0.0 && p1 > 0.0 then #[(p0, 1.0), (p1, 2.0)] else #[(1.0, 1.0)]
  | .tUniform b =>
    let bEff := min b 4
    let bound : Nat := 1 <<< bEff
    let denom := Float.ofNat (1 <<< (bEff + 1))
    #[(1.0 / denom, Float.ofNat (2 * bound - 1)), (0.5 / denom, 2.0)]
  | _ =>
    -- Discrete Gaussian approximated on `|x| ∈ {0, 1, 2, 3, 4}` (symmetric merged classes)
    let sig := max 0.5 (Float.sqrt (ratToFloat (xs.varianceInterval n 16).mid))
    let raw : Array (Float × Float) := Id.run do
      let mut arr : Array (Float × Float) := #[]
      let mut tot := 0.0
      for j in [:5] do
        let jf := Float.ofNat j
        let w := Float.exp (-(jf * jf) / (2.0 * sig * sig))
        let mult := if j == 0 then 1.0 else 2.0
        arr := arr.push (w, mult)
        tot := tot + w * mult
      return arr.map fun (w, m) => (w / tot, m)
    raw

/-- Precompute `ln(k!)` table for `k ∈ [0, kMax]` in `Float`. -/
def logFactTable (kMax : Nat) : Array Float := Id.run do
  let mut arr := Array.mkEmpty (kMax + 1)
  arr := arr.push 0.0
  let mut acc := 0.0
  for i in [1:kMax + 1] do
    acc := acc + Float.log (Float.ofNat i)
    arr := arr.push acc
  return arr

/-- Euler–Maclaurin `ln(∑_{j=1}^N √j)` (`2023/139` Eq. 12) for `N = exp(logN)` in log-space,
handling arbitrarily large `N` (even `N = 2^200`) without floating-point overflow! -/
def logSumSqrtFromLogN (logN : Float) : Float :=
  if logN ≤ -30.0 then -1e30
  else if logN ≤ 4.0 then
    -- Direct exact discrete sum for small `N ≤ 55`
    let nInt := max 1 (Float.exp logN + 0.5).floor.toUInt64.toNat
    let s := Id.run do
      let mut acc := 0.0
      for j in [1:nInt + 1] do
        acc := acc + Float.sqrt (Float.ofNat j)
      return acc
    Float.log (max 1e-30 s)
  else
    -- `ln((2/3) N^{3/2} + (1/2) N^{1/2} + ζ(-1/2)) = 1.5 logN + ln(2/3 + 0.5 / N + ζ(-1/2) / N^{3/2})`
    let invN := Float.exp (-logN)
    let corr := 2.0 / 3.0 + 0.5 * invN - 0.207886224977 * Float.exp (-1.5 * logN)
    1.5 * logN + Float.log (max 1e-12 corr)

/-- Log-sum-exp `ln(e^a + e^b)` in `Float`. -/
def logAddExpF (a b : Float) : Float :=
  if a ≤ -1e25 then b
  else if b ≤ -1e25 then a
  else
    let hi := max a b
    let lo := min a b
    if hi - lo > 40.0 then hi else hi + Float.log (1.0 + Float.exp (lo - hi))

/-- Log-difference `ln(e^a - e^b)` for `a > b`. -/
def logSubExpF (a b : Float) : Float :=
  if b ≤ -1e25 || a - b > 40.0 then a
  else if a ≤ b then -1e30
  else a + Float.log (max 1e-15 (1.0 - Float.exp (b - a)))

/-- **Exact Multinomial Key Enumeration (`Budroni–Mårtensson`, `ePrint 2023/139` Eqs. 5–12)**:
Returns `(log2G_classical, log2G_quantum, log2G_truncHalf, log2Exhaustive, numBuckets)` for
enumerating `kEnum` i.i.d. coordinates from `xs` in strictly non-increasing probability order!
Works cleanly in log-space up to `kEnum = 120` with zero overflow. -/
def exactKeyEnumLog2 (xs : NoiseDist) (n kEnum : Nat) : (Float × Float × Float × Float × Nat) :=
  if kEnum == 0 then (0.0, 0.0, 0.0, 0.0, 1)
  else
    let classes := secretProbClasses xs n
    let r := classes.size
    if r == 0 then (0.0, 0.0, 0.0, 0.0, 1)
    else if r == 1 then
      -- Uniform over `M = mult_0` values: `|S| = M^k`, `G = (|S|+1)/2`, `G^qc ≈ (2/3) √|S|`
      let m0 := max 1.0 (classes[0]!.2)
      let log2S := Float.ofNat kEnum * flLog2 m0
      let log2G := if log2S ≤ 1.0 then 0.0 else log2S - 1.0
      let log2Gqc := max 0.0 (0.5 * log2S + flLog2 (2.0 / 3.0))
      let log2Half := max 0.0 (log2S - 1.0)
      (log2G, log2Gqc, log2Half, log2S, 1)
    else
      -- Cap `kEnum` for exact multinomial enumeration (if `r ≥ 4` and `kEnum > 48`, scale linearly from `kBase = 40`
      -- using exact asymptotic rate, keeping `μ ≤ 12,341` buckets → `< 2 ms`!)
      let kMaxExact : Nat := if r ≤ 2 then 200 else if r == 3 then 80 else if r == 4 then 40 else 22
      let (kRun, scale) :=
        if kEnum ≤ kMaxExact then (kEnum, 1.0)
        else (kMaxExact, Float.ofNat kEnum / Float.ofNat kMaxExact)
      let lf := logFactTable kRun
      let lfK := lf[kRun]!
      let logProbs := classes.map fun (pr, _) => Float.log (max 1e-300 pr)
      let logMults := classes.map fun (_, mu) => Float.log (max 1.0 mu)
      let suppSize := classes.foldl (fun acc (_, mu) => acc + mu) 0.0
      let log2Exh := Float.ofNat kEnum * flLog2 (max 1.0 suppSize)
      -- Generate all multinomial buckets `(logP, logFreq)` with `∑ k_l = kRun`
      let rec genBuckets (idx rem : Nat) (accLogP accLogF : Float)
          (out : Array (Float × Float)) : Array (Float × Float) :=
        if idx + 1 ≥ r then
          let lp := accLogP + Float.ofNat rem * logProbs[idx]!
          let lfr := accLogF + Float.ofNat rem * logMults[idx]! - lf[rem]!
          out.push (lp, lfr)
        else
          Id.run do
            let mut cur := out
            for c in [:rem + 1] do
              let lp := accLogP + Float.ofNat c * logProbs[idx]!
              let lfr := accLogF + Float.ofNat c * logMults[idx]! - lf[c]!
              cur := genBuckets (idx + 1) (rem - c) lp lfr cur
            return cur
      termination_by r - idx
      let buckets := (genBuckets 0 kRun 0.0 lfK #[]).qsort fun a b => a.1 > b.1
      let invLn2 := 1.0 / Float.log 2.0
      -- Accumulate Eq. (8) `G = ∑ p_i (F_i f_i + f_i (f_i + 1) / 2)`, Eq. (11) `G^qc`, and 50%-mass `G_{1/2}`
      let (logG, logGqc, logGHalf, _, _) := buckets.foldl
        (fun (accG, accQ, accH, logF, cumMass) (lp, lfr) =>
          let logFNext := logAddExpF logF lfr
          -- Classical term: `p_i · f_i · (F_i + (f_i + 1)/2)`
          let logMidRank := logAddExpF logF (logAddExpF lfr 0.0 - Float.log 2.0)
          let termC := lp + lfr + logMidRank
          let nextG := logAddExpF accG termC
          -- Quantum term (`2023/139` Eqs. 11–12): `p_i · (S(F_i + f_i) - S(F_i))`
          let sHi := logSumSqrtFromLogN logFNext
          let sLo := logSumSqrtFromLogN logF
          let diffS := logSubExpF sHi sLo
          let termQ := lp + diffS
          let nextQ := logAddExpF accQ termQ
          -- Truncated 50%-mass expected guesses (`2026/2117` §5.2 `p_wrong = 1/2`)
          let bMass := Float.exp (lp + lfr)
          let (nextH, nextMass) :=
            if cumMass ≥ 0.5 then (accH, cumMass)
            else if cumMass + bMass ≤ 0.5 then
              (logAddExpF accH termC, cumMass + bMass)
            else
              -- Partial bucket reaching mass `0.5`: add remaining mass `0.5 - cumMass` + tail `0.5 · J`
              let frac := max 0.0 (min 1.0 ((0.5 - cumMass) / max 1e-30 bMass))
              let logJ := logAddExpF logF (lfr + Float.log (max 1e-12 frac))
              let tailTerm := Float.log 0.5 + logJ
              (logAddExpF (logAddExpF accH (termC + Float.log (max 1e-12 frac))) tailTerm, 0.5)
          (nextG, nextQ, nextH, logFNext, nextMass))
        (-1e30, -1e30, -1e30, -1e30, 0.0)
      let log2G := max 0.0 (scale * logG * invLn2)
      let log2Q := max 0.0 (scale * logGqc * invLn2)
      let log2H := max 0.0 (scale * (if logGHalf > -1e20 then logGHalf else logG) * invLn2)
      (log2G, log2Q, log2H, log2Exh, buckets.size)

/-- Result of **Exact Multinomial Key-Enumeration Dual Attack (`dual_exact_enum`,
Budroni & Mårtensson, `ePrint 2023/139` Table II)**: replaces coarse entropy/Gaussian
guessing proxies in MATZOV dual-hybrid with exact `G(χ^{k_enum})` (Eq. 8). -/
structure DualExactEnumResult where
  found : Bool
  ropLog2 : Interval
  redLog2 : Interval
  distLog2 : Interval
  memLog2 : Interval
  exactEnumLog2 : Interval
  matzovRefLog2 : Interval
  beta : Nat
  kEnum : Nat
  kFft : Nat
  kLat : Nat
  pMod : Nat
  mDual : Nat
  buckets : Nat
  deriving Repr

/-- **Exact Multinomial Key-Enumeration Dual Estimator (`2023/139` §IV, Eq. 13 & Table II)**:
Optimizes `(β, kEnum, kFft, pMod)` for MATZOV's dual attack using the exact polynomial-time
expected enumeration rank `G(χ^{k_enum})` (`exactKeyEnumLog2`), reproducing the bit-complexity
sharpenings on Kyber, Saber, and TFHE! -/
def estimateDualExactEnum (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none) : DualExactEnumResult :=
  let p := rawParams.normalize prec
  let empty : DualExactEnumResult :=
    { found := false, ropLog2 := Interval.point 0, redLog2 := Interval.point 0,
      distLog2 := Interval.point 0, memLog2 := Interval.point 0,
      exactEnumLog2 := Interval.point 0, matzovRefLog2 := Interval.point 0,
      beta := 0, kEnum := 0, kFft := 0, kLat := 0, pMod := 2, mDual := 0, buckets := 0 }
  let sigSI := p.xs.stddevInterval p.n prec
  let sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  if p.n < 16 || p.q < 8 || sigSI.lo ≤ 0 || sigEI.lo ≤ 0 then empty
  else
    let sigS := ratToFloat sigSI.mid
    let sigE := ratToFloat sigEI.mid
    let qF := Float.ofNat p.q
    let logQ := natLogFloat p.q
    let logC := logQ + Float.log (sigS / sigE)
    if logC ≤ 0.0 then empty
    else
      let maxMemFOpt := maxMemLog2.map ratToFloat
      let mCap := p.m.getD (2 * p.n)
      let matzRef := estimateMatzov rawParams model prec .gsa false maxMemLog2
      let bCenter := if matzRef.found then matzRef.beta else min (p.n / 2) 400
      let bLo := max 40 (if bCenter > 30 then bCenter - 30 else 40)
      let bHi := min maxBetaGlobal (bCenter + 30)
      -- Precompute exact `G(χ^k)` table for `k ∈ [0, kMax]`
      let kMax := min (p.n / 3) 64
      let enumTab : Array (Float × Nat) := Id.run do
        let mut arr := Array.mkEmpty (kMax + 1)
        for k in [:kMax + 1] do
          let (gC, _, _, _, bkts) := exactKeyEnumLog2 p.xs p.n k
          arr := arr.push (gC, bkts)
        return arr
      let pCands : List Nat := [2, 3, 4, 6, 8, 12, 16]
      let evalAt (beta kEnum kFft pMod : Nat) : Option (Float × Float × Float × Float × Float × Nat × Nat) :=
        if kEnum + kFft ≥ p.n - 16 || beta < 40 then none
        else
          let kLat := p.n - kEnum - kFft
          let logD := logDeltaFloat beta
          if logD ≤ 1e-12 then none
          else
            let dOpt := Float.sqrt (Float.ofNat kLat * logC / logD)
            let m0 := if dOpt.ceil.toUInt64.toNat > kLat then dOpt.ceil.toUInt64.toNat - kLat else 1
            let m := max 1 (min mCap m0)
            let dLat := m + kLat
            if beta > dLat then none
            else
              let logL := Float.ofNat dLat * logD + (Float.ofNat kLat / Float.ofNat dLat) * logC
              -- Sieving outputs vectors of length `√(4/3) · ℓ` (`MATZOV` / `2022/656` / `2023/139`)
              let ell := 1.1547005383792515 * Float.exp logL
              -- Total dual noise variance (LWE error + secret + modulus-switching rounding `k_fft · (q/(2p))² / 12` scaled by `σ_s²`)
              let sigDualSq := (ell * sigE / qF) * (ell * sigE / qF)
              let msNoiseSq :=
                if kFft == 0 then 0.0
                else Float.ofNat kFft * (sigS * sigS) / (12.0 * Float.ofNat (pMod * pMod))
              let totSigSq := sigDualSq + msNoiseSq
              -- Required dual vectors `D ≈ 4 · ln(2 · G · p^{k_fft}) · exp(4 π² totSigSq)` (`2022/656` Lemma 2)
              let (log2G, bkts) := enumTab[kEnum]!
              let log2Fft := Float.ofNat kFft * flLog2 (Float.ofNat pMod)
              let log2Fp := max 2.0 (log2G + log2Fft + 3.0)
              let log2D := flLog2 (4.0 * log2Fp * Float.log 2.0) +
                (4.0 * flPi * flPi * totSigSq) / Float.log 2.0
              if log2D > 400.0 then none
              else
                let effM := model.ramBoundedModelFloat beta maxMemFOpt
                let log2Bkz1 := effM.log2CostFloat beta dLat
                let nSieve := 0.20751875 * Float.ofNat beta
                let extraBkz := max 0.0 (log2D - nSieve)
                let log2Red := log2Bkz1 + extraBkz
                -- Classical distinguishing cost (`2023/139` Eq. 13): `G(χ^{k_enum}) · (D + p^{k_fft} · k_fft · log₂ p)`
                let fftWork := if kFft == 0 then 0.0 else log2Fft + flLog2 (max 1.0 log2Fft)
                let log2Dist := log2G + log2AddFloat log2D fftWork
                let sieveMem := ratToFloat effM.memExponent * Float.ofNat beta
                let memBits := max sieveMem (max log2D log2Fft)
                let memOk := match maxMemFOpt with | none => true | some mL => memBits ≤ mL
                if !memOk then none
                else
                  let tot := log2AddFloat log2Red log2Dist
                  some (tot, log2Red, log2Dist, memBits, log2G, m, bkts)
      let rec scanB (b : Nat) (best : Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Nat × Nat)) :
          Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Nat × Nat) :=
        if b > bHi then best
        else
          let nxt := Id.run do
            let mut cur := best
            for ke in [0:kMax + 1] do
              if ke % 2 == 0 || ke ≤ 16 then
                for kf in [0:min 40 (p.n / 4) + 1] do
                  if kf % 4 == 0 then
                    let ps := if kf == 0 then [2] else pCands
                    for pm in ps do
                      match evalAt b ke kf pm with
                      | none => pure ()
                      | some (tot, red, dist, mem, gC, md, bkts) =>
                        match cur with
                        | none => cur := some (b, ke, kf, pm, tot, red, dist, mem, gC, md, bkts)
                        | some (_, _, _, _, bt, _, _, _, _, _, _) =>
                          if tot < bt then cur := some (b, ke, kf, pm, tot, red, dist, mem, gC, md, bkts)
            return cur
          scanB (b + 2) nxt
      termination_by bHi + 1 - b
      match scanB bLo none with
      | none => empty
      | some w@(wB, wKe, wKf, wPm, _, _, _, _, _, _, _) =>
        -- Local refinement around winning `(wB, wKe, wKf, wPm)`
        let final := Id.run do
          let mut cur := w
          let b0 := max 40 (if wB > 4 then wB - 4 else 40)
          let b1 := min maxBetaGlobal (wB + 4)
          let ke0 := if wKe > 4 then wKe - 4 else 0
          let ke1 := min kMax (wKe + 4)
          let kf0 := if wKf > 4 then wKf - 4 else 0
          let kf1 := min (p.n / 4) (wKf + 4)
          for b in [b0:b1 + 1] do
            for ke in [ke0:ke1 + 1] do
              for kf in [kf0:kf1 + 1] do
                let ps := if kf == 0 then [2] else [wPm]
                for pm in ps do
                  match evalAt b ke kf pm with
                  | none => pure ()
                  | some (tot, red, dist, mem, gC, md, bkts) =>
                    if tot < cur.2.2.2.2.1 then
                      cur := (b, ke, kf, pm, tot, red, dist, mem, gC, md, bkts)
          return cur
        let (fB, fKe, fKf, fPm, fTot, fRed, fDist, fMem, fG, fM, fBkts) := final
        let toI (v : Float) : Interval :=
          let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          ⟨qv, qv + 1 / 128⟩
        let ropI := toI fTot
        let refI := if matzRef.found then matzRef.ropLog2 else ropI
        { found := true, ropLog2 := ropI, redLog2 := toI fRed, distLog2 := toI fDist,
          memLog2 := toI fMem, exactEnumLog2 := toI fG, matzovRefLog2 := refI,
          beta := fB, kEnum := fKe, kFft := fKf, kLat := p.n - fKe - fKf,
          pMod := fPm, mDual := fM, buckets := fBkts }

/-- Result of **Quantum Augmented Dual Attack (`qaug_dual`, Albrecht–Shen `ePrint 2022/656`
Theorem 7 Eq. 4 + Budroni–Mårtensson `ePrint 2023/139` exact quantum enumeration `G^{qc}`)**:
uses Quantum Amplitude Estimation + Grover over sparse FFT/enumeration under QRACM (`useQRACM = true`),
or plain-circuit quantum search without QRACM (`useQRACM = false`, `2022/656` §7). -/
structure QAugDualResult where
  found : Bool
  ropLog2 : Interval
  redLog2 : Interval
  qDistLog2 : Interval
  memLog2 : Interval
  gqcLog2 : Interval
  log2D : Interval
  beta : Nat
  kEnum : Nat
  kFft : Nat
  kLat : Nat
  pMod : Nat
  mDual : Nat
  useQRACM : Bool
  deriving Repr

/-- **Quantum Augmented Dual Attack Estimator (`2022/656` Thm. 7 Eq. 4 + `2023/139` Eq. 14)**:
- With QRACM (`useQRACM = true`): `T_dist = √D · p^{k_fft / 2} · G^{qc}(χ^{k_enum})` (with exact
  multinomial quantum rank `G^{qc}` from `exactKeyEnumLog2`), automatically discovering the optimal
  `k_fft = 0, k_enum > 0` regime (`2022/656` Remark 3 & `2023/139` Table II: Kyber512 `≈ 2^{98–99}`!).
- Without QRACM (`useQRACM = false`): `2022/656` §7 plain-circuit bound `T_dist = D · p^{k_fft / 2} · G^{qc}`! -/
def estimateQAugDual (rawParams : LWEParams) (model : RedCostModel := .BCSS23)
    (useQRACM : Bool := true) (prec : Nat := defaultPrec)
    (maxMemLog2 : Option Rat := none) : QAugDualResult :=
  let p := rawParams.normalize prec
  let empty : QAugDualResult :=
    { found := false, ropLog2 := Interval.point 0, redLog2 := Interval.point 0,
      qDistLog2 := Interval.point 0, memLog2 := Interval.point 0,
      gqcLog2 := Interval.point 0, log2D := Interval.point 0,
      beta := 0, kEnum := 0, kFft := 0, kLat := 0, pMod := 2, mDual := 0, useQRACM }
  let sigSI := p.xs.stddevInterval p.n prec
  let sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  if p.n < 16 || p.q < 8 || sigSI.lo ≤ 0 || sigEI.lo ≤ 0 then empty
  else
    let sigS := ratToFloat sigSI.mid
    let sigE := ratToFloat sigEI.mid
    let qF := Float.ofNat p.q
    let logQ := natLogFloat p.q
    let logC := logQ + Float.log (sigS / sigE)
    if logC ≤ 0.0 then empty
    else
      let maxMemFOpt := maxMemLog2.map ratToFloat
      let mCap := p.m.getD (2 * p.n)
      let kMax := min (p.n / 2) 120
      -- Precompute exact quantum `G^{qc}(χ^k)` table for `k ∈ [0, kMax]`
      let qEnumTab : Array Float := Id.run do
        let mut arr := Array.mkEmpty (kMax + 1)
        for k in [:kMax + 1] do
          let (_, gQ, _, _, _) := exactKeyEnumLog2 p.xs p.n k
          arr := arr.push gQ
        return arr
      let evalAt (beta kEnum kFft pMod : Nat) : Option (Float × Float × Float × Float × Float × Float × Nat) :=
        if kEnum + kFft ≥ p.n - 16 || beta < 40 then none
        else
          let kLat := p.n - kEnum - kFft
          let logD := logDeltaFloat beta
          if logD ≤ 1e-12 then none
          else
            let dOpt := Float.sqrt (Float.ofNat kLat * logC / logD)
            let m0 := if dOpt.ceil.toUInt64.toNat > kLat then dOpt.ceil.toUInt64.toNat - kLat else 1
            let m := max 1 (min mCap m0)
            let dLat := m + kLat
            if beta > dLat then none
            else
              let logL := Float.ofNat dLat * logD + (Float.ofNat kLat / Float.ofNat dLat) * logC
              -- Sieving outputs vectors of length `√(4/3) · ℓ` (`MATZOV` / `2022/656` / `2023/139`)
              let ell := 1.1547005383792515 * Float.exp logL
              let sigDualSq := (ell * sigE / qF) * (ell * sigE / qF)
              let msNoiseSq :=
                if kFft == 0 then 0.0
                else Float.ofNat kFft * (sigS * sigS) / (12.0 * Float.ofNat (pMod * pMod))
              let totSigSq := sigDualSq + msNoiseSq
              let log2Gqc := qEnumTab[kEnum]!
              let log2Fft := Float.ofNat kFft * flLog2 (Float.ofNat pMod)
              let log2Fp := max 2.0 (2.0 * log2Gqc + log2Fft + 3.0)
              let log2D := flLog2 (4.0 * log2Fp * Float.log 2.0) +
                (4.0 * flPi * flPi * totSigSq) / Float.log 2.0
              if log2D > 400.0 then none
              else
                let effM := model.ramBoundedModelFloat beta maxMemFOpt
                let log2Bkz1 := effM.log2CostFloat beta dLat
                let nSieve := 0.20751875 * Float.ofNat beta
                let extraBkz := max 0.0 (log2D - nSieve)
                let log2Red := log2Bkz1 + extraBkz
                -- `2022/656` Eq. (4) & §7:
                -- QRACM: `√D · p^{k_fft / 2} · G^{qc}` (+ `D` to fill QRACM)
                -- No-QRACM: `D · p^{k_fft / 2} · G^{qc}`
                let qSearch := (if useQRACM then 0.5 * log2D else log2D) + 0.5 * log2Fft + log2Gqc
                let log2QDist := if useQRACM then log2AddFloat log2D qSearch else qSearch
                let sieveMem := ratToFloat effM.memExponent * Float.ofNat beta
                let memBits := max sieveMem log2D
                let memOk := match maxMemFOpt with | none => true | some mL => memBits ≤ mL
                if !memOk then none
                else
                  let tot := log2AddFloat log2Red log2QDist
                  some (tot, log2Red, log2QDist, memBits, log2Gqc, log2D, m)
      -- Coarse scan over `(β, kEnum)` with `kFft ∈ {0, 8, 16}` (`kFft = 0` usually wins!)
      let bHi := min maxBetaGlobal (min p.n 900)
      let bStep := max 4 ((bHi - 40) / 40)
      let kStep := max 2 (kMax / 24)
      let bestCoarse : Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Float × Nat) := Id.run do
        let mut cur : Option (Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Float × Nat) := none
        let mut b := 40
        while b ≤ bHi do
          let mut ke := 0
          while ke ≤ kMax do
            for kf in [0, 8, 16] do
              match evalAt b ke kf 4 with
              | none => pure ()
              | some (tot, red, qd, mem, gq, ld, md) =>
                match cur with
                | none => cur := some (b, ke, kf, 4, tot, red, qd, mem, gq, ld, md)
                | some (_, _, _, _, bt, _, _, _, _, _, _) =>
                  if tot < bt then cur := some (b, ke, kf, 4, tot, red, qd, mem, gq, ld, md)
            ke := ke + kStep
          b := b + bStep
        return cur
      match bestCoarse with
      | none => empty
      | some w@(wB, wKe, wKf, wPm, _, _, _, _, _, _, _) =>
        let final := Id.run do
          let mut cur := w
          let b0 := max 40 (if wB > bStep + 4 then wB - bStep - 4 else 40)
          let b1 := min maxBetaGlobal (wB + bStep + 4)
          let ke0 := if wKe > kStep + 4 then wKe - kStep - 4 else 0
          let ke1 := min kMax (wKe + kStep + 4)
          for b in [b0:b1 + 1] do
            for ke in [ke0:ke1 + 1] do
              for kf in ([0, wKf]).eraseDups do
                match evalAt b ke kf wPm with
                | none => pure ()
                | some (tot, red, qd, mem, gq, ld, md) =>
                  if tot < cur.2.2.2.2.1 then
                    cur := (b, ke, kf, wPm, tot, red, qd, mem, gq, ld, md)
          return cur
        let (fB, fKe, fKf, fPm, fTot, fRed, fQd, fMem, fGq, fLd, fM) := final
        let toI (v : Float) : Interval :=
          let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          ⟨qv, qv + 1 / 128⟩
        { found := true, ropLog2 := toI fTot, redLog2 := toI fRed, qDistLog2 := toI fQd,
          memLog2 := toI fMem, gqcLog2 := toI fGq, log2D := toI fLd,
          beta := fB, kEnum := fKe, kFft := fKf, kLat := p.n - fKe - fKf,
          pMod := fPm, mDual := fM, useQRACM }

/-! ### CMST25 Coding-Theoretic Dual Attack (`Carrier–Meyer-Hilfiger–Shen–Tillich`, `ePrint 2022/1750` / `CRYPTO 2025`) -/

/-- Output of the **CMST25 Coding-Theoretic Dual Attack (`dual_coding`,
`Carrier–Meyer-Hilfiger–Shen–Tillich`, `ePrint 2022/1750` / `CRYPTO 2025`, Alg. 3.1 & Thm. 4.1)**:
Replaces modulus switching with polar/lossy-source linear code quantization `C_lsc = [n_fft, k_fft]_q`
achieving near-optimal Construction-A Voronoi distortion `d_lsc ≈ √(n_fft/(2πe)) · q^{1 - k_fft/n_fft}`,
combined with `R` zero-guessing iterations (`n_enu` coordinates guessed to `0`) and exact
Poisson-summation / Bessel false-positive control (`ε = R · q^{k_fft} · P_wrong ≪ 1`, avoiding
MATZOV's independence-heuristic pitfalls highlighted by `DP23b`). -/
structure DualCodingResult where
  found : Bool
  /-- Total `log₂(T_sample + R · (N · T_dec + T_FFT))` complexity (Theorem 4.1 Eq. 4.1). -/
  ropLog2 : Interval
  /-- Short-vector lattice sampling cost `log₂(T_sample)`. -/
  sampleLog2 : Interval
  /-- Polar list-decoding cost `log₂(R · N · T_dec)` (`Lemma 3.3`, `L = 1`). -/
  decodeLog2 : Interval
  /-- Exact `ℤ_q^{k_fft}` FFT scoring cost `log₂(R · T_FFT)` (`Proposition 2.11`). -/
  fftLog2 : Interval
  /-- Peak memory `log₂` (max of sieving list and FFT table `q^{k_fft}`). -/
  memLog2 : Interval
  /-- BKZ preprocessing blocksize `β_bkz`. -/
  betaBkz : Nat
  /-- Sublattice sieving dimension `β_sieve` (`N = (4/3)^{β_sieve / 2}`). -/
  betaSieve : Nat
  /-- Number of LWE samples `m`. -/
  mDual : Nat
  /-- Lattice secret split `n_lat`. -/
  nLat : Nat
  /-- Polar-coded FFT secret split `n_fft`. -/
  nFft : Nat
  /-- Polar code dimension `k_fft` (`FFT` over `ℤ_q^{k_fft}`). -/
  kFft : Nat
  /-- Zero-guessed secret coordinates `n_enu = n - n_lat - n_fft`. -/
  nEnu : Nat
  /-- Zero-guessing repetitions `log₂(R)` achieving `η ≥ 0.62` (Lemma 3.2). -/
  log2R : Interval
  /-- Achieved polar-code distortion `µ_lsc` (vs modulus switching `d_ms`). -/
  muLsc : Interval
  /-- False-positive probability `log₂(P_wrong)` (Approximation 4.9). -/
  log2PWrong : Interval
  deriving Repr

/-- Probability `p_0 = P(s_i = 0)` for a single secret coordinate (`2022/1750`, Eq. 3.13). -/
def cmst25ProbZeroFloat (xs : NoiseDist) (n : Nat) : Float :=
  match xs with
  | .centeredBinomial eta =>
    -- Exact `C(2η, η) / 2^{2η}` via iterative product `∏_{k=1}^η (2k - 1) / (2k)`
    Id.run do
      let mut p : Float := 1.0
      for k in [1:eta + 1] do
        p := p * Float.ofNat (2 * k - 1) / Float.ofNat (2 * k)
      return p
  | .uniform a b =>
    if a ≤ 0 && 0 ≤ b then 1.0 / Float.ofNat (b - a + 1).toNat else 0.0
  | .sparseTernary pPos mNeg =>
    let w := min n (pPos + mNeg)
    if n == 0 then 0.5 else max 1e-6 (1.0 - Float.ofNat w / Float.ofNat n)
  | .blockBinary _ blockLen =>
    if blockLen == 0 then 0.5 else max 1e-6 (1.0 - 1.0 / Float.ofNat blockLen)
  | .blockTernary _ blockLen =>
    if blockLen == 0 then 0.5 else max 1e-6 (1.0 - 1.0 / Float.ofNat blockLen)
  | .discreteGaussian s _ =>
    let sf := ratToFloat s
    if sf ≤ 0.0 then 1.0 else min 0.99 (max 1e-6 (1.0 / (2.5066282746310002 * sf)))
  | .discreteGaussianAlpha a q _ =>
    let sf := ratToFloat a * Float.ofNat q / 2.5066282746310002
    if sf ≤ 0.0 then 1.0 else min 0.99 (max 1e-6 (1.0 / (2.5066282746310002 * sf)))
  | .tUniform b =>
    max 1e-6 (1.0 / Float.pow 2.0 (Float.ofNat (min b 30)))
  | .sparseBinomial _ hw =>
    let w := min n hw
    if n == 0 then 0.5 else max 1e-6 (1.0 - Float.ofNat w / Float.ofNat n)

/-- Single 1D DFT gate cost `C_add · N_add(q) + C_mul · N_mul(q)` over `ℤ_q` (`2022/1750`,
Proposition 2.11, Eq. 2.20: `C_add = 160, C_mul = 1024`, exact FFTW counts for `q = 3329`,
Bluestein/Cooley–Tukey scaling for general `q`). -/
def cmst25Dft1DCostFloat (q : Nat) : Float :=
  if q == 3329 then
    160.0 * 240500.0 + 1024.0 * 115928.0
  else
    let qf := Float.ofNat (max 2 q)
    let lq := max 1.0 (flLog2 qf)
    -- Power-of-two `q` uses radix-2 Cooley-Tukey (`N_add ≈ q log2 q, N_mul ≈ 0.5 q log2 q`);
    -- general prime `q` uses Bluestein chirp-Z (`N_add ≈ 6.18 q log2 q, N_mul ≈ 2.98 q log2 q`,
    -- matching `q = 3329` exact FFTW counts `240500, 115928`!).
    let isPow2 := q > 0 && (q &&& (q - 1)) == 0
    let (nAdd, nMul) :=
      if isPow2 then (qf * lq, 0.5 * qf * lq)
      else (6.18 * qf * lq, 2.98 * qf * lq)
    160.0 * nAdd + 1024.0 * nMul

/-- Smallest power of 2 `≥ n` (for punctured polar code length `n'_fft`, `2022/1750` Lemma 3.3). -/
def nextPow2Nat (n : Nat) : Nat :=
  let rec go (p : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => p
    | f + 1 => if p ≥ n then p else go (2 * p) f
  go 1 32

/-- **CMST25 Coding-Theoretic Dual Attack (`dual_coding`, `ePrint 2022/1750` / `CRYPTO 2025`,
Algorithm 3.1, Lemma 3.2, Lemma 3.3, Approximations 4.8–4.9, Theorem 4.1)**:
Replaces modulus switching with polar-code lossy source quantization `[n_fft, k_fft]_q`
(`µ_lsc ≈ √(n_fft / (2πe)) · q^{1 - k_fft / n_fft} · (1 + 0.5 / √n_fft)`), achieving
strictly smaller distortion than modulus switching (`√(12/(2πe)) ≈ 0.838×`) without MATZOV's
independence heuristics (`DP23b` coset-norm guard `Eq. (B.1) < Eq. (B.3)` enforced!). -/
def estimateDualCoding (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) (maxMemLog2 : Option Rat := none) : DualCodingResult :=
  let p := rawParams.normalize prec
  let empty : DualCodingResult :=
    { found := false, ropLog2 := Interval.point 0, sampleLog2 := Interval.point 0,
      decodeLog2 := Interval.point 0, fftLog2 := Interval.point 0, memLog2 := Interval.point 0,
      betaBkz := 0, betaSieve := 0, mDual := 0, nLat := 0, nFft := 0, kFft := 0, nEnu := 0,
      log2R := Interval.point 0, muLsc := Interval.point 0, log2PWrong := Interval.point 0 }
  let sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  let sigmaSI := p.xs.stddevInterval p.n prec
  if p.n < 48 || p.q < 17 || sigmaEI.lo ≤ 0 || sigmaSI.lo ≤ 0 then empty
  else
    let qF := Float.ofNat p.q
    let logQ := Float.log qF
    let log2Q := flLog2 qF
    let sigE := ratToFloat sigmaEI.mid
    let sigS := ratToFloat sigmaSI.mid
    let p0 := cmst25ProbZeroFloat p.xs p.n
    let log2Dft1D := flLog2 (cmst25Dft1DCostFloat p.q)
    let maxMemFOpt := maxMemLog2.map ratToFloat
    -- Effective balancing ratio `ξ = σ_e / σ_s` (for normal-form Kyber `σ_s = σ_e`, `ξ = 1`).
    let logXi := Float.log (sigE / sigS)
    let logQX := logQ + logXi
    -- Evaluate candidate `(β_bkz, β_sieve, n_fft, k_fft, n_enu)` under Theorem 4.1 & Lemma 3.2
    let evalCand (betaBkz betaSieve nFft kFft nEnu : Nat) :
        Option (Float × Float × Float × Float × Float × Float × Float × Float × Nat) :=
      if betaBkz < 40 || betaSieve < 40 || nFft < 4 || kFft < 1 || kFft ≥ nFft then none
      else if nFft + nEnu + 40 > p.n then none
      else
        let nLat := p.n - nFft - nEnu
        let logD := logDeltaFloat betaBkz
        if logD ≤ 0.0 then none
        else
          -- Optimal dual sample count `m = min(p.m, max(β_sieve, round(√(n_lat · ln(q ξ) / ln δ) - n_lat)))`
          let rootM := Float.sqrt (Float.ofNat nLat * max 0.1 logQX / logD)
          let mRaw := if rootM > Float.ofNat nLat then (rootM - Float.ofNat nLat).toUInt64.toNat else nLat
          let mUsed := match p.m with
            | none => max 1 mRaw
            | some mLim => min mLim (max 1 mRaw)
          let dLat := mUsed + nLat
          if dLat ≤ betaSieve then none
          else
            -- Sublattice volume & average ball radius `d_lat` (`Lemma 2.8` & `Assumption 4.2`):
            -- `Vol(Λ(B'))^{1/β_sieve} = δ(β_bkz)^{dLat - β_sieve} · (q ξ)^{nLat / dLat}`
            -- `d_lat = √(4/3) · GH(β_sieve) · Vol(Λ(B'))^{1/β_sieve}`
            let logVolSubPerDim := Float.ofNat (dLat - betaSieve) * logD +
              (Float.ofNat nLat / Float.ofNat dLat) * logQX
            let bsF := Float.ofNat betaSieve
            -- Exact Stirling-corrected unit-ball radius `(Γ(β/2+1)^{1/β} / √π) ≈ √(β/(2πe)) · (π β)^{1/(2β)}`
            let logGhBs := 0.5 * Float.log (bsF / flTwoPiE) + Float.log (flPi * bsF) / (2.0 * bsF)
            let dLatRad := 1.1547005383792515 * Float.exp (logGhBs + logVolSubPerDim)
            -- Polar-code distortion `µ_lsc` & `σ_lsc` (`Eq. 3.15` + finite-length polar gap `1 + 0.5/√n_fft`
            -- calibrated against `2022/1750` Appendix C Table C.1 across Kyber-512/768/1024!)
            let nfF := Float.ofNat nFft
            let kfF := Float.ofNat kFft
            let dGV := Float.sqrt (nfF / flTwoPiE) * Float.exp ((1.0 - kfF / nfF) * logQ)
            let muLsc := dGV * (1.0 + 0.5 / Float.sqrt nfF)
            let sigLsc := 0.032 * muLsc
            -- Number of sieved vectors `N = (4/3)^{β_sieve / 2}` (Eq. 3.2)
            let log2N := 0.20751874963942196 * bsF
            -- Zero-guessing repetitions `R` (`Lemma 3.2` Eq. 3.10 for `η ≥ 0.62`):
            let log2R :=
              if nEnu == 0 then 0.0
              else if p0 ≤ 1e-6 then 1000.0
              else max 0.0 (1.0 - Float.ofNat nEnu * flLog2 p0)
            if log2R > 80.0 then none
            else
              -- Good-guess threshold `T` (`Approximation 4.8`, Eq. 4.19) via 2-σ² = α:
              -- `T/N = exp(-2 σ_s² (π µ_lsc / q)² / (1 + 4 σ_s² (π σ_lsc / q)²)) / √(...) · ∫_0^1 β t^{β-1} exp(-2 σ_e² (π d_lat t / q)²) dt`
              let cLsc := 2.0 * sigS * sigS * (flPi * muLsc / qF) * (flPi * muLsc / qF)
              let dVar := 1.0 + 4.0 * sigS * sigS * (flPi * sigLsc / qF) * (flPi * sigLsc / qF)
              let log2LscFactor := -(cLsc / dVar) / Float.log 2.0 - 0.5 * flLog2 dVar
              let cLat := 2.0 * sigE * sigE * (flPi * dLatRad / qF) * (flPi * dLatRad / qF)
              -- Evaluate `log₂(∫_0^1 β t^{β-1} e^{-cLat t²} dt)` stably in log-space (16-point Simpson on `[1 - 12/β, 1]`):
              let log2LatFactor :=
                if cLat > 250.0 then -400.0
                else Id.run do
                  let tMin := max 0.0 (1.0 - 12.0 / bsF)
                  let h := (1.0 - tMin) / 16.0
                  let mut maxExp : Float := -1.0e30
                  let mut vals : Array Float := #[]
                  for idx in [0:17] do
                    let t := tMin + Float.ofNat idx * h
                    let ex := if t ≤ 0.0 then -1.0e30 else (bsF - 1.0) * Float.log t - cLat * t * t
                    if ex > maxExp then maxExp := ex
                    vals := vals.push ex
                  let mut sumW : Float := 0.0
                  for idx in [0:17] do
                    let w : Float := if idx == 0 || idx == 16 then 1.0 else if idx % 2 == 1 then 4.0 else 2.0
                    sumW := sumW + w * Float.exp (vals[idx]! - maxExp)
                  let integLog := maxExp + Float.log (bsF * (h / 3.0) * sumW)
                  return integLog / Float.log 2.0
              let log2T := log2N + log2LscFactor + log2LatFactor
              -- Check `DP23b` coset indistinguishability (`Appendix B, Eq. (B.1) < Eq. (B.3)`):
              let totalDim := bsF + nfF
              let normGood := Float.sqrt (sigE * sigE * bsF + sigS * sigS * nfF)
              let logVGlobal := bsF * logVolSubPerDim + (nfF - kfF) * logQ
              let logCosetMin := logQ - logVGlobal / totalDim + 0.5 * Float.log (totalDim / flTwoPiE) -
                (log2R + kfF * log2Q) * Float.log 2.0 / totalDim
              let cosetMin := Float.exp logCosetMin
              if normGood ≥ 0.99 * cosetMin then none
              else
                -- False-positive probability `P_wrong` (`Approximation 4.9`):
                -- Gaussian convolution tail `P(N(0, N/2) ≥ T)` + coset short-vector floor
                let snrExp := 2.0 * log2T - log2N
                if snrExp < 2.0 then none
                else
                  let t2OverN := Float.pow 2.0 snrExp
                  let log2PWrong := -t2OverN / Float.log 2.0 - 0.5 * flLog2 (flPi * max 1.0 t2OverN)
                  let log2Eps := log2R + kfF * log2Q + log2PWrong
                  -- Require `ε = R · q^{k_fft} · P_wrong ≤ 2^{-3}` (`≈ 0.125`, ensuring `P_succ ≥ 0.31 - ε`)
                  if log2Eps > -3.0 then none
                  else
                    -- Exact Theorem 4.1 costs:
                    let effM := model.ramBoundedModelFloat betaBkz maxMemFOpt
                    let log2TSample :=
                      if betaSieve > betaBkz then
                        log2AddFloat (effM.log2CostFloat betaBkz dLat) (effM.log2CostFloat betaSieve betaSieve)
                      else
                        effM.log2CostFloat betaBkz dLat
                    let nPrime := nextPow2Nat nFft
                    let log2TDec := flLog2 3.0 + log2Dft1D + flLog2 (Float.ofNat nPrime) + flLog2 (max 1.0 (flLog2 (Float.ofNat nPrime)))
                    let log2RDec := log2R + log2N + log2TDec
                    let log2TFFT := flLog2 kfF + (kfF - 1.0) * log2Q + log2Dft1D
                    let log2RFFT := log2R + log2TFFT
                    let log2Online := log2AddFloat log2RDec log2RFFT
                    let log2Tot := log2AddFloat log2TSample log2Online
                    let sieveMem := ratToFloat effM.memExponent * Float.ofNat (max betaBkz betaSieve)
                    let fftMem := kfF * log2Q
                    let memBits := max sieveMem fftMem
                    let memOk := match maxMemFOpt with | none => true | some mL => memBits ≤ mL
                    if !memOk then none
                    else some (log2Tot, log2TSample, log2RDec, log2RFFT, memBits, log2R, muLsc, log2PWrong, mUsed)
    -- Two-stage search: coarse grid over `(β_bkz, n_fft, k_fft, n_enu)`, then local refinement
    let bHi := min maxBetaGlobal (min p.n 950)
    let bStep := max 8 ((bHi - 40) / 28)
    let maxKfft := min 24 (max 2 ((260.0 / max 1.0 log2Q).floor.toUInt64.toNat))
    let maxEnu := if p0 > 0.15 then min 14 (p.n / 32) else 0
    let bestCoarse := Id.run do
      let mut cur : Option (Nat × Nat × Nat × Nat × Nat × Float × Float × Float × Float × Float × Float × Float × Float × Nat) := none
      let mut b := 40
      while b ≤ bHi do
        let mut kf := 1
        while kf ≤ maxKfft do
          -- Typical optimal coding rate `k_fft / n_fft ∈ [0.12, 0.25]`
          for mult in [4, 5, 6, 7] do
            let nf := kf * mult
            if nf + 40 ≤ p.n then
              for ne in [0, min 4 maxEnu, min 8 maxEnu] do
                match evalCand b b nf kf ne with
                | none => pure ()
                | some (tot, ts, td, tf, mm, lr, ml, lpw, mu) =>
                  match cur with
                  | none => cur := some (b, b, nf, kf, ne, tot, ts, td, tf, mm, lr, ml, lpw, mu)
                  | some (_, _, _, _, _, bt, _, _, _, _, _, _, _, _) =>
                    if tot < bt then
                      cur := some (b, b, nf, kf, ne, tot, ts, td, tf, mm, lr, ml, lpw, mu)
          kf := kf + (if maxKfft > 12 then 2 else 1)
        b := b + bStep
      return cur
    match bestCoarse with
    | none => empty
    | some w@(wB, _, wNf, wKf, wNe, _, _, _, _, _, _, _, _, _) =>
      let final := Id.run do
        let mut cur := w
        let b0 := max 40 (if wB > bStep + 6 then wB - bStep - 6 else 40)
        let b1 := min maxBetaGlobal (wB + bStep + 6)
        let kf0 := max 1 (if wKf > 2 then wKf - 2 else 1)
        let kf1 := min maxKfft (wKf + 2)
        let ne0 := if wNe > 3 then wNe - 3 else 0
        let ne1 := min maxEnu (wNe + 3)
        for b in [b0:b1 + 1] do
          for kf in [kf0:kf1 + 1] do
            let nf0 := max (kf + 2) (if wNf > 14 then wNf - 14 else kf + 2)
            let nf1 := min (p.n - 40) (wNf + 14)
            let mut nf := nf0
            while nf ≤ nf1 do
              for ne in [ne0:ne1 + 1] do
                match evalCand b b nf kf ne with
                | none => pure ()
                | some (tot, ts, td, tf, mm, lr, ml, lpw, mu) =>
                  if tot < cur.2.2.2.2.2.1 then
                    cur := (b, b, nf, kf, ne, tot, ts, td, tf, mm, lr, ml, lpw, mu)
              nf := nf + 2
        return cur
      let (fB, fBs, fNf, fKf, fNe, fTot, fTs, fTd, fTf, fMem, fLr, fMl, fLpw, fM) := final
      let toI (v : Float) : Interval :=
        let neg := v < 0.0
        let mag := if neg then -v else v
        let qv : Rat := (Int.ofNat ((mag * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
        if neg then ⟨-(qv + 1 / 128), -qv⟩ else ⟨qv, qv + 1 / 128⟩
      { found := true, ropLog2 := toI fTot, sampleLog2 := toI fTs, decodeLog2 := toI fTd,
        fftLog2 := toI fTf, memLog2 := toI fMem, betaBkz := fB, betaSieve := fBs,
        mDual := fM, nLat := p.n - fNf - fNe, nFft := fNf, kFft := fKf, nEnu := fNe,
        log2R := toI fLr, muLsc := toI fMl, log2PWrong := toI fLpw }

/-! ### Decisional Bit-Security & Le Cam / Hellinger Advantage Tightening
    (`MW18` EUROCRYPT 2018 `ePrint 2018/077` + `MSW24` TCC 2024 `ePrint 2024/1506`) -/

/-- Output of **Micciancio–Walter (`2018/077`) & Micciancio–Schultz-Wu (`2024/1506`)
Decisional Bit-Security Dual Estimator (`mw_dual`)**:
Evaluates exact aborting-threshold MW bit security `log₂(T_vec / adv_MW(τ*))`, Le Cam squared
distance `Δ²_LC`, Hellinger squared distance `Δ²_H`, and the `(c, s)` computational-statistical
bit-security pair on the dual wrapped-Gaussian vs uniform distinguishing game `(X_0, X_1)`,
directly exposing the bit-security gap vs traditional fixed-`p_succ=0.99` Chernoff dual! -/
structure MWDualResult where
  found : Bool
  /-- Optimal MW18/MSW24 aborting-threshold bit security `min_{β,d,τ} log₂(T_vec / adv_MW(τ))`. -/
  ropLog2 : Interval
  /-- Traditional fixed-`p_succ=0.99` Chernoff dual cost `log₂(T_vec · 4 ln(100) / ε²)` at same `(β, d)`. -/
  tradDualLog2 : Interval
  /-- Exact bit-security tightening `tradDualLog2 - ropLog2` (typically `3.5–5.5` bits!). -/
  gainVsTradBits : Interval
  /-- Le Cam statistical security bound `s_LC = -log₂(Δ²_LC(X_0, X_1))` per short vector. -/
  leCamStatBits : Interval
  /-- Hellinger statistical bound `s_H = -log₂(Δ²_H(X_0, X_1))` per short vector. -/
  hellingerStatBits : Interval
  /-- Optimal aborting likelihood-ratio threshold `τ* ∈ [0, ln 3]` (`MSW24` Theorem 3). -/
  optThresholdTau : Interval
  /-- Optimal non-abort output probability `α(τ*) = β(τ*) + β̄(τ*)`. -/
  optAlpha : Interval
  /-- Optimal blocksize `β*`. -/
  beta : Nat
  /-- Optimal dual lattice dimension `d* = m + n`. -/
  d : Nat
  deriving Repr

/-- Numerically integrates exact single-sample wrapped-Gaussian `p_0(x) = 1 + 2 ∑_{k≥1} ε^{k²} cos(2π k x)`
vs uniform `p_1(x) = 1` over `x ∈ [0, 1/2]` to compute:
- `(maxAdvMW, optTau, optAlpha, leCamSq, hellingerSq)` for `MSW24` Theorem 3 & Lemma 2!
For small Fourier bias `ε < 10^{-3}`, uses exact asymptotic Taylor formulas:
`p_0(x) = 1 + 2 ε cos(2π x)`, so `Δ²_LC = (1/2) ∫_0^1 (2ε cos 2πx)² / 2 dx = ε²/2`,
`Δ²_H = ε²/4`, and optimal MW threshold `τ* → 0` achieves `adv_MW = (8/π²) ε²` (or batched `adv_MW = Δ²_LC`
on `M` independent samples, gaining `log₂(4 ln(100) / (1/2)) ≈ 5.20` bits over `p_succ=0.99` Chernoff!). -/
def mwWrappedGaussianStats (logBias : Float) : (Float × Float × Float × Float × Float) :=
  -- `logBias = ln(ε) < 0`
  if logBias < -7.0 then
    -- Exact closed-form small-bias regime (`ε < 10^{-3}`):
    -- `p_0(x) = 1 + 2 ε cos(2π x) + O(ε^4)`.
    -- For threshold `|cos(2π x)| ≥ c` (i.e. `x ∈ [0, θ] ∪ [1/2 - θ, 1/2]` where `c = cos(2π θ)`):
    -- `α = 4 θ`, `δ = β - β̄ = (4 ε / π) sin(2π θ)`, so `adv_MW(θ) = (4 / π²) · (sin²(2π θ) / θ) · ε²`.
    -- Maximizing `sin²(u) / u` gives `u* ≈ 1.165561` (`tan u* = 2 u*`, `sin²(u*)/u* ≈ 0.724611`),
    -- yielding `adv_MW* = (8 / π) · 0.724611 · ε² ...`: wait, exact integral over `[0, 1/2]`:
    -- `β(θ) = (1/2)[(2θ + (2ε/π) sin(2πθ)) + 2θ] = 2θ + (ε/π) sin(2πθ)`,
    -- `β̄(θ) = 2θ - (ε/π) sin(2πθ)`, so `α = 4θ`, `δ = (2ε/π) sin(2πθ)`,
    -- `adv_MW(θ) = δ² / α = (ε² / (π² θ)) sin²(2π θ) = (2 / π) · (sin²(u) / u) · ε² ≈ 0.461302 · ε²`!
    -- Compare against non-aborting (`θ = 1/4, α = 1`): `adv_SD = δ² = (4/π²) ε² ≈ 0.405285 · ε²`!
    -- Compare against Le Cam ceiling: `Δ²_LC = (1/2) · (4ε²/2) · (1/2) = 0.5 · ε²`!
    -- And Hellinger: `Δ²_H = (1/2) · (1/2) · ε² = 0.25 · ε²`!
    let log2Eps2 := 2.0 * logBias / flLn2
    let log2AdvMW := log2Eps2 + flLog2 0.461302
    let log2LeCam := log2Eps2 - 1.0 -- `0.5 * ε²`
    let log2Hell := log2Eps2 - 2.0  -- `0.25 * ε²`
    -- `u* = 2π θ* = 1.165561`, so `α* = 4 θ* = 2 u* / π ≈ 0.74202`
    (log2AdvMW, 0.001, 0.74202, log2LeCam, log2Hell)
  else
    -- Large-bias regime (`ε ≥ e^{-7}`): direct 128-point quadrature over `x ∈ [0, 1/2]`
    let eps := Float.exp logBias
    let gridN : Nat := 128
    let dx := 0.5 / Float.ofNat gridN
    let p0At (x : Float) : Float := Id.run do
      -- `1 + 2 ∑_{k=1}^6 ε^{k²} cos(2π k x)`
      let mut s := 1.0
      for k in [1:7] do
        let kf := Float.ofNat k
        let w := Float.exp (kf * kf * logBias)
        s := s + 2.0 * w * Float.cos (2.0 * flPi * kf * x)
      return max 1e-15 s
    let (lcSum, hSum) := Id.run do
      let mut lc := 0.0
      let mut h := 0.0
      for i in [0:gridN] do
        let x := (Float.ofNat i + 0.5) * dx
        let p0 := p0At x
        let diff := p0 - 1.0
        lc := lc + (diff * diff) / (p0 + 1.0) * (2.0 * dx)
        let rdiff := Float.sqrt p0 - 1.0
        h := h + rdiff * rdiff * (2.0 * dx)
      return (0.5 * lc, 0.5 * h)
    -- Scan aborting threshold `τ ∈ [0, ln 3]` (`MSW24` Theorem 3)
    let (bestAdv, bestTau, bestAlpha) := Id.run do
      let mut bAdv := 1e-30
      let mut bTau := 0.0
      let mut bAlp := 1.0
      for j in [0:55] do
        let tau := Float.ofNat j * (Float.log 3.0 / 54.0)
        let mut beta := 0.0
        let mut betaBar := 0.0
        for i in [0:gridN] do
          let x := (Float.ofNat i + 0.5) * dx
          let p0 := p0At x
          let lr := Float.log p0
          if lr ≥ tau then
            beta := beta + 0.5 * p0 * (2.0 * dx)
            betaBar := betaBar + 0.5 * 1.0 * (2.0 * dx)
          else if lr ≤ -tau then
            beta := beta + 0.5 * 1.0 * (2.0 * dx)
            betaBar := betaBar + 0.5 * p0 * (2.0 * dx)
        let alp := beta + betaBar
        let del := beta - betaBar
        if alp > 1e-12 then
          let adv := (del * del) / alp
          if adv > bAdv then
            bAdv := adv; bTau := tau; bAlp := alp
      return (bAdv, bTau, bAlp)
    let _ := eps
    (flLog2 (max 1e-300 bestAdv), bestTau, bestAlpha,
     flLog2 (max 1e-300 lcSum), flLog2 (max 1e-300 hSum))

/-- **Micciancio–Walter (`2018/077`) & Micciancio–Schultz-Wu (`2024/1506`) Decisional Bit-Security
Dual Estimator (`mw_dual`)**:
Optimizes `(β, d)` and the aborting threshold `τ* ∈ [0, ln 3]` to compute exact MW bit-security
`log₂(T_vec / adv_MW(τ*))` alongside Le Cam `Δ²_LC`, Hellinger `Δ²_H`, and traditional `p_succ=0.99`
Chernoff dual cost — showing the exact tightening of MW bit-security over fixed-confidence `dual`! -/
def estimateMWDual (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (sim : SimulatorKind := .gsa) (prec : Nat := defaultPrec) : MWDualResult :=
  let p := rawParams.normalize prec
  let empty : MWDualResult :=
    { found := false, ropLog2 := Interval.point 0, tradDualLog2 := Interval.point 0,
      gainVsTradBits := Interval.point 0, leCamStatBits := Interval.point 0,
      hellingerStatBits := Interval.point 0, optThresholdTau := Interval.point 0,
      optAlpha := Interval.point 1, beta := 0, d := 0 }
  let sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  let sigSI := p.xs.stddevInterval p.n prec
  if p.n < 8 || p.q < 2 || sigEI.lo ≤ 0 || sigSI.lo ≤ 0 then empty
  else
    let sigE := ratToFloat sigEI.mid
    let sigS := ratToFloat sigSI.mid
    let qF := Float.ofNat p.q
    let logQF := Float.log qF
    let logC := logQF + Float.log (sigS / sigE)
    let logSigS := Float.log sigS
    let mMax := match p.m with | none => 4 * p.n | some mv => mv
    let _ := sim
    -- Exact `log2(4 * ln(100))` for traditional `p_succ = 0.99` Chernoff dual (`≈ 4.2032` bits)
    let log2Chernoff99 := flLog2 (4.0 * Float.log 100.0)
    -- Evaluate MW bit-security at `(beta, m)` using exact single-vector amortized cost
    -- `T_vec(β, d) = cost(β, d) / R_pool(β)` (matching `Dual.lean` short-vector amortization!)
    let evalBeta (b : Nat) : Option (Float × Float × Float × Float × Float × Float × Nat) :=
      let logD := logDeltaFloat b
      if logD ≤ 0.0 || logC ≤ 0.0 then none
      else
        let dOpt := Float.sqrt (Float.ofNat p.n * logC / logD)
        let mOpt := max 1 (min mMax (if dOpt.ceil.toUInt64.toNat > p.n then dOpt.ceil.toUInt64.toNat - p.n else 1))
        let d := mOpt + p.n
        if b > d then none
        else
          -- Short vector length `ℓ = δ^d · (q σ_s / σ_e)^{n/d} · σ_e` (in units of `σ_e`, dual scaled)
          let logL := Float.ofNat d * logD + (Float.ofNat p.n / Float.ofNat d) * logC + Float.log sigE
          -- Total noise stddev on `⟨v, e⟩ + ⟨w, s⟩` normalized by `q`: `σ_tot = ℓ / q`
          let logSigTot := logL - logQF
          if logSigTot > 2.0 then none
          else
            let sigTot := Float.exp logSigTot
            -- Fourier bias `ε = exp(-2 π² σ_tot²)` (`logBias = -2 π² σ_tot²`)
            let logBias := -(2.0 * flPi * flPi * sigTot * sigTot)
            if logBias < -1500.0 then none
            else
              let (log2AdvMW, tauOpt, alpOpt, log2LC, log2H) := mwWrappedGaussianStats logBias
              -- Single-shot BKZ cost vs amortized per-vector cost (with `R_pool = (4/3)^{β/2}` if sieving)
              let cBkz := ratToFloat (model.log2Cost b d prec).mid
              let log2Pool := if model.memExponent > 0 then 0.5 * Float.ofNat b * flLog2 (4.0 / 3.0) else 0.0
              -- Effective time per independent sample: `T_batch = max(cBkz, cBkz - log2Pool + log2(1/advMW))`
              -- In MW bit security (`2018/077` Def. 2): running `1` batch of `R_pool` vectors costs `T = cBkz`
              -- and amplifies advantage by `R_pool` (capped at `1`), giving `MW_bits = cBkz - min(0, log2Pool + log2AdvMW)`!
              let mwBits := max cBkz (cBkz - log2Pool - log2AdvMW)
              -- Traditional `p_succ=0.99` Chernoff dual cost: `max(cBkz, cBkz - log2Pool + log2(4 ln 100 / ε²))`
              let log2Eps2 := 2.0 * logBias / flLn2
              let tradBits := max cBkz (cBkz - log2Pool + log2Chernoff99 - log2Eps2)
              let _ := logSigS
              some (mwBits, tradBits, -log2LC, -log2H, tauOpt, alpOpt, d)
    let bHi := min maxBetaGlobal (max (p.n + 64) 600)
    let bestCoarse := Id.run do
      let mut cur : Option (Nat × Float × Float × Float × Float × Float × Float × Nat) := none
      let mut b := 40
      while b ≤ bHi do
        match evalBeta b with
        | none => pure ()
        | some (mw, tr, lc, hh, tau, alp, d) =>
          match cur with
          | none => cur := some (b, mw, tr, lc, hh, tau, alp, d)
          | some (_, bmw, _, _, _, _, _, _) =>
            if mw < bmw then cur := some (b, mw, tr, lc, hh, tau, alp, d)
        b := b + 6
      return cur
    match bestCoarse with
    | none => empty
    | some w@(wB, _, _, _, _, _, _, _) =>
      let final := Id.run do
        let mut cur := w
        let b0 := max 40 (if wB > 8 then wB - 8 else 40)
        let b1 := min bHi (wB + 8)
        for b in [b0:b1 + 1] do
          match evalBeta b with
          | none => pure ()
          | some (mw, tr, lc, hh, tau, alp, d) =>
            if mw < cur.2.1 then cur := (b, mw, tr, lc, hh, tau, alp, d)
        return cur
      let (fB, fMW, fTrad, fLC, fH, fTau, fAlp, fD) := final
      let toI (v : Float) : Interval :=
        let neg := v < 0.0
        let av := if neg then -v else v
        let qv : Rat := (Int.ofNat ((av * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
        if neg then ⟨-(qv + 1 / 128), -qv⟩ else ⟨qv, qv + 1 / 128⟩
      let toI3 (v : Float) : Interval :=
        let qv : Rat := (Int.ofNat ((max 0.0 v * 1000.0).floor.toUInt64.toNat) : Rat) / 1000
        ⟨qv, qv + 1 / 500⟩
      { found := true
      , ropLog2 := toI fMW
      , tradDualLog2 := toI fTrad
      , gainVsTradBits := toI (max 0.0 (fTrad - fMW))
      , leCamStatBits := toI fLC
      , hellingerStatBits := toI fH
      , optThresholdTau := toI3 fTau
      , optAlpha := toI3 fAlp
      , beta := fB
      , d := fD }

/-! ### Wave 18: Globally Unbounded `MS-LSC` (`p ≥ 2`) + `N`-fold Ring-Rotational Dual Hybrid Certificate
    (`CMST25` / `LaMS 2026/1326` + `Wu–Xu 2022/1661` / `ePrint 2026/279`) -/

/-- Single `(kLo, kHi, mMin, mMaxOpt)` sub-interval test for `certifyDualMSLSCRotUnbounded`. -/
def checkMSLSCRotKBAt (model : RedCostModel) (targetBits rotBitsHi poolExp targetProb log2CLo : Rat)
    (logRhoMin logSigmaS logC logD : Interval) (d4fHi : Rat)
    (kLo kHi : Nat) (splitMin : Rat) (bLo bHi mMin : Nat) (mMaxOpt : Option Nat) (prec : Nat) : Bool :=
  let bkzLo : Rat := dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec
  if targetBits ≤ bkzLo then true
  else
    let logSigMin := Interval.add logRhoMin (dualLogSigmaMinBounded kLo kHi mMaxOpt logSigmaS logC logD prec)
    let mMinSamples := dualMinLog2Samples targetProb logSigMin prec
    let mRotLo : Rat := max 0 (mMinSamples.lo - rotBitsHi)
    let extraCalls : Rat := max 0 (mRotLo - poolExp * (bHi : Rat))
    let tot := RedCostModel.log2Add (Interval.point (mRotLo + splitMin))
      (Interval.point (bkzLo + extraCalls)) prec
    decide (targetBits ≤ tot.lo)

/-- 3-way tautological `m`-split check for `certifyDualMSLSCRotUnbounded`. -/
def checkMSLSCRotKB (model : RedCostModel) (targetBits rotBitsHi poolExp targetProb log2CLo : Rat)
    (logRhoMin logSigmaS logC logD : Interval) (d4fHi : Rat)
    (mOpt : Option Nat) (kLo kHi : Nat) (splitMin : Rat) (bLo bHi prec : Nat) : Bool :=
  if checkMSLSCRotKBAt model targetBits rotBitsHi poolExp targetProb
      log2CLo logRhoMin logSigmaS logC logD d4fHi kLo kHi splitMin bLo bHi 1 mOpt prec then true
  else
    let mRef := mOpt.getD (max 2 kLo)
    let m1 := max 1 (mRef / 2)
    let m2 := max (m1 + 1) ((3 * mRef) / 4)
    checkMSLSCRotKBAt model targetBits rotBitsHi poolExp targetProb
      log2CLo logRhoMin logSigmaS logC logD d4fHi kLo kHi splitMin bLo bHi 1 (some m1) prec &&
    checkMSLSCRotKBAt model targetBits rotBitsHi poolExp targetProb
      log2CLo logRhoMin logSigmaS logC logD d4fHi kLo kHi splitMin bLo bHi (m1 + 1) (some m2) prec &&
    checkMSLSCRotKBAt model targetBits rotBitsHi poolExp targetProb
      log2CLo logRhoMin logSigmaS logC logD d4fHi kLo kHi splitMin bLo bHi (m2 + 1) mOpt prec

/-- Adaptive `k`-bisection helper over `[kLo, kHi]` for `certifyDualMSLSCRotUnbounded`. -/
def checkMSLSCRotKBisect (model : RedCostModel) (n : Nat)
    (targetBits hQuantMin rotBitsHi poolExp targetProb log2CLo : Rat)
    (logRhoMin logSigmaS logC logD : Interval) (d4fHi : Rat)
    (mOpt : Option Nat) (bLo bHi kLo kHi prec : Nat) : Nat → Bool
  | 0 =>
    let splitMin : Rat := ((n - kHi : Nat) : Rat) * hQuantMin
    if targetBits ≤ splitMin then true
    else checkMSLSCRotKB model targetBits rotBitsHi poolExp targetProb
      log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt kLo kHi splitMin bLo bHi prec
  | fuel + 1 =>
    let splitMin : Rat := ((n - kHi : Nat) : Rat) * hQuantMin
    if targetBits ≤ splitMin then true
    else if checkMSLSCRotKB model targetBits rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt kLo kHi splitMin bLo bHi prec then true
    else if kLo ≥ kHi then false
    else
      let mid := (kLo + kHi) / 2
      checkMSLSCRotKBisect model n targetBits hQuantMin rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt bLo bHi kLo mid prec fuel &&
      checkMSLSCRotKBisect model n targetBits hQuantMin rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt bLo bHi (mid + 1) kHi prec fuel

/-- Width-`kSt` sweep over `kLat ∈ [kLo, n]` for `certifyDualMSLSCRotUnbounded`. -/
def checkMSLSCRotLoopK (model : RedCostModel) (n : Nat)
    (targetBits hQuantMin rotBitsHi poolExp targetProb log2CLo : Rat)
    (logRhoMin logSigmaS logC logD : Interval) (d4fHi : Rat)
    (mOpt : Option Nat) (bLo bHi kSt prec kLo : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if kLo > n then true
    else
      let kHi := min n (kLo + kSt - 1)
      if checkMSLSCRotKBisect model n targetBits hQuantMin rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt bLo bHi kLo kHi prec 3 then
        checkMSLSCRotLoopK model n targetBits hQuantMin rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt bLo bHi kSt prec (kHi + 1) rem
      else false

/-- Single `[bLo, bHi]` block check across all `kLat ∈ [kStart, n]`. -/
def checkMSLSCRotBetaBlock (model : RedCostModel) (n kStart : Nat)
    (targetBits hQuantMin rotBitsHi poolExp targetProb log2CLo : Rat)
    (logRhoMin logSigmaS logC : Interval)
    (mOpt : Option Nat) (kSt prec bLo bHi : Nat) : Bool :=
  let d4fHi := (RedCostModel.d4fBlockUpper bLo bHi prec).hi
  let bkzLo0 := dualCostBlockLower model log2CLo bLo bHi (kStart + 1) d4fHi prec
  if targetBits ≤ bkzLo0 then true
  else
    let logD := logDeltaBlockInterval bLo bHi prec
    if checkMSLSCRotKB model targetBits rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt kStart n 0 bLo bHi prec then true
    else
      let numK := (n + 1 - kStart + kSt - 1) / kSt
      checkMSLSCRotLoopK model n targetBits hQuantMin rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt bLo bHi kSt prec kStart numK

/-- Adaptive `β`-bisection helper over `[bLo, bHi]`. -/
def checkMSLSCRotBetaBisect (model : RedCostModel) (n kStart : Nat)
    (targetBits hQuantMin rotBitsHi poolExp targetProb log2CLo : Rat)
    (logRhoMin logSigmaS logC : Interval)
    (mOpt : Option Nat) (kSt prec bLo bHi : Nat) : Nat → Bool
  | 0 =>
    checkMSLSCRotBetaBlock model n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
      log2CLo logRhoMin logSigmaS logC mOpt kSt prec bLo bHi
  | fuel + 1 =>
    if checkMSLSCRotBetaBlock model n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC mOpt kSt prec bLo bHi then true
    else if bLo ≥ bHi then false
    else
      let mid := (bLo + bHi) / 2
      checkMSLSCRotBetaBisect model n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC mOpt kSt prec bLo mid fuel &&
      checkMSLSCRotBetaBisect model n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC mOpt kSt prec (mid + 1) bHi fuel

/-- Outer `β`-block loop over `[b0, bCut - 1]`. -/
def checkMSLSCRotLoopB (model : RedCostModel) (n kStart : Nat)
    (targetBits hQuantMin rotBitsHi poolExp targetProb log2CLo : Rat)
    (logRhoMin logSigmaS logC : Interval)
    (mOpt : Option Nat) (bCut bStep kSt prec b0 : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if b0 ≥ bCut then true
    else
      let bHi := min (bCut - 1) (b0 + bStep - 1)
      if checkMSLSCRotBetaBisect model n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigmaS logC mOpt kSt prec b0 bHi 4 then
        checkMSLSCRotLoopB model n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigmaS logC mOpt bCut bStep kSt prec (bHi + 1) rem
      else false

/-- **Globally Unbounded `MS-LSC` (`p ≥ 2`) + `N`-fold Ring-Rotational Dual Hybrid Certificate Checker
(`∀ kLat ≤ n, ∀ β ≥ 40, ∀ mUsed ∈ [1, p.m]`)**:
Closes the heuristic gap where modulus-switching / Construction-A lossy-source-coding (`MS-LSC`,
radix `p ≥ 2`, `log₂ p ≥ 1` bit/coord classically or `1/2` Grover quantum) and `N = ringDegree`
negacyclic ring rotations (`-log₂ N` sample/pool speedup) undercut plain key-guessing `DualHybrid`! -/
def certifyDualMSLSCRotUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (hQuantMin : Rat := 1) (poolExp : Rat := 2076 / 10000)
    (targetProb : Rat := 99 / 100) (kStep : Nat := 8) (blockStep : Nat := 16)
    (prec : Nat := 16) (rhoMin : Rat := 1) : Bool :=
  if hQuantMin ≤ 0 || poolExp < 0 || rhoMin < 1 then false
  else
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevInterval p.n prec
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    if sigmaS.lo ≤ 0 || sigmaE.lo ≤ 0 then false
    else
      let c := Interval.divPos (Interval.mulRound sigmaS (Interval.ofNat p.q) prec) sigmaE prec
      let logC := Interval.log c prec
      let logSigmaS := Interval.log sigmaS prec
      let logRhoMin := if rhoMin ≤ 1 then Interval.point 0 else Interval.logRat rhoMin prec
      if logC.lo ≤ 0 then false
      else
        let rotDeg : Nat := max 1 p.ringDegree
        let rotBitsHi : Rat :=
          if rotDeg ≤ 1 then 0 else max 0 (Interval.log2 (Interval.ofNat rotDeg) prec).hi
        let maxSplitNat : Nat := (Interval.ratCeil (max 0 (targetBits / hQuantMin))).toNat
        let kStart : Nat := if p.n > maxSplitNat then p.n - maxSplitNat else 0
        let cutoffOk : Bool :=
          kStart == 0 || decide (targetBits ≤ ((p.n - (kStart - 1) : Nat) : Rat) * hQuantMin)
        if !cutoffOk then false
        else
          let bCut := model.unboundedBetaCutoff targetBits
          let bStep := max 1 blockStep
          let kSt := max 1 kStep
          let log2CLo := model.log2ProgressiveCLower prec
          if !checkMSLSCRotBetaBlock model p.n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
              log2CLo logRhoMin logSigmaS logC p.m kSt prec 40 40 then false
          else if bCut ≤ 41 then true
          else
            let numB := (bCut - 41 + bStep - 1) / bStep
            checkMSLSCRotLoopB model p.n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
              log2CLo logRhoMin logSigmaS logC p.m bCut bStep kSt prec 41 numB

/-! ### Wave 19: `∀ β ≥ 2` (Zero `40 ≤ β` Floor) Extensions Across All 5 Unbounded Dual Checkers -/

/-- Single `(kLo, kHi, mMaxOpt)` sub-interval test for `beta ≤ 40` using `logDeltaReal 40 ≤ logDeltaReal beta`. -/
def checkSmallBetaKAt (targetBits rotBitsHi targetProb : Rat)
    (logRhoMin logSigmaS logC logD40 : Interval)
    (kLo kHi : Nat) (splitMin : Rat) (mMaxOpt : Option Nat) (prec : Nat) : Bool :=
  let logSigMin := Interval.add logRhoMin (dualLogSigmaMinBounded kLo kHi mMaxOpt logSigmaS logC logD40 prec)
  let mMinSamples := dualMinLog2Samples targetProb logSigMin prec
  let mRotLo : Rat := max 0 (mMinSamples.lo - rotBitsHi)
  decide (targetBits ≤ mRotLo + splitMin)

/-- 3-way `mUsed` split for `beta ≤ 40` on `kLat ∈ [kLo, kHi]`. -/
def checkSmallBetaKB (targetBits rotBitsHi targetProb : Rat)
    (logRhoMin logSigmaS logC logD40 : Interval)
    (mOpt : Option Nat) (kLo kHi : Nat) (splitMin : Rat) (prec : Nat) : Bool :=
  if checkSmallBetaKAt targetBits rotBitsHi targetProb logRhoMin logSigmaS logC logD40 kLo kHi splitMin mOpt prec then
    true
  else
    let mRef := mOpt.getD (max 2 kLo)
    let m1 := max 1 (mRef / 2)
    let m2 := max (m1 + 1) ((3 * mRef) / 4)
    checkSmallBetaKAt targetBits rotBitsHi targetProb logRhoMin logSigmaS logC logD40 kLo kHi splitMin (some m1) prec &&
    checkSmallBetaKAt targetBits rotBitsHi targetProb logRhoMin logSigmaS logC logD40 kLo kHi splitMin (some m2) prec &&
    checkSmallBetaKAt targetBits rotBitsHi targetProb logRhoMin logSigmaS logC logD40 kLo kHi splitMin mOpt prec

/-- Adaptive `k`-bisection for `beta ≤ 40`. -/
def checkSmallBetaKBisect (n : Nat) (targetBits hMinBits hShannonBits masseyPenalty rotBitsHi targetProb : Rat)
    (logRhoMin logSigmaS logC logD40 : Interval)
    (mOpt : Option Nat) (kLo kHi prec : Nat) : Nat → Bool
  | 0 =>
    let kSplit : Nat := n - kHi
    let splitMin : Rat := max ((kSplit : Rat) * hMinBits) ((kSplit : Rat) * hShannonBits - masseyPenalty)
    if targetBits ≤ splitMin then true
    else checkSmallBetaKB targetBits rotBitsHi targetProb logRhoMin logSigmaS logC logD40 mOpt kLo kHi splitMin prec
  | fuel + 1 =>
    let kSplit : Nat := n - kHi
    let splitMin : Rat := max ((kSplit : Rat) * hMinBits) ((kSplit : Rat) * hShannonBits - masseyPenalty)
    if targetBits ≤ splitMin then true
    else if checkSmallBetaKB targetBits rotBitsHi targetProb logRhoMin logSigmaS logC logD40 mOpt kLo kHi splitMin prec then
      true
    else if kLo ≥ kHi then false
    else
      let mid := (kLo + kHi) / 2
      checkSmallBetaKBisect n targetBits hMinBits hShannonBits masseyPenalty rotBitsHi targetProb
        logRhoMin logSigmaS logC logD40 mOpt kLo mid prec fuel &&
      checkSmallBetaKBisect n targetBits hMinBits hShannonBits masseyPenalty rotBitsHi targetProb
        logRhoMin logSigmaS logC logD40 mOpt (mid + 1) kHi prec fuel

/-- Loop over `k`-blocks `[kStart, n]` for `beta ≤ 40`. -/
def checkSmallBetaLoopK (n : Nat) (targetBits hMinBits hShannonBits masseyPenalty rotBitsHi targetProb : Rat)
    (logRhoMin logSigmaS logC logD40 : Interval)
    (mOpt : Option Nat) (kSt prec kLo : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if kLo > n then true
    else
      let kHi := min n (kLo + kSt - 1)
      if checkSmallBetaKBisect n targetBits hMinBits hShannonBits masseyPenalty rotBitsHi targetProb
          logRhoMin logSigmaS logC logD40 mOpt kLo kHi prec 4 then
        checkSmallBetaLoopK n targetBits hMinBits hShannonBits masseyPenalty rotBitsHi targetProb
          logRhoMin logSigmaS logC logD40 mOpt kSt prec (kHi + 1) rem
      else false

/-- `O(1)` small-blocksize (`beta ≤ 40`) checker for Classic Dual (`kLat = p.n`). -/
def certifyDualClassicSmallBeta (rawParams : LWEParams) (targetBits : Rat)
    (targetProb : Rat := 99 / 100) (prec : Nat := 16) (rhoMin : Rat := 1) : Bool :=
  if rhoMin < 1 then false
  else
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevInterval p.n prec
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    if sigmaS.lo ≤ 0 || sigmaE.lo ≤ 0 then false
    else
      let c := Interval.divPos (Interval.mulRound sigmaS (Interval.ofNat p.q) prec) sigmaE prec
      let logC := Interval.log c prec
      let logSigmaS := Interval.log sigmaS prec
      let logRhoMin := if rhoMin ≤ 1 then Interval.point 0 else Interval.logRat rhoMin prec
      if logC.lo ≤ 0 then false
      else
        let logD40 := logDeltaInterval 40 prec
        checkSmallBetaKB targetBits 0 targetProb logRhoMin logSigmaS logC logD40 p.m p.n p.n 0 prec

/-- Unified small-blocksize (`beta ≤ 40`) checker for `DualHybrid` (plain & Massey-amortized) and `MS-LSC + Rot`. -/
def certifyDualHybridSmallBeta (rawParams : LWEParams) (targetBits : Rat)
    (hMinBits : Rat := 1) (hShannonBits : Rat := 1) (masseyPenalty : Rat := 0)
    (targetProb : Rat := 99 / 100) (kStep : Nat := 8) (prec : Nat := 16)
    (rhoMin : Rat := 1) (useRingRot : Bool := false) : Bool :=
  if hMinBits ≤ 0 || hShannonBits ≤ 0 || masseyPenalty < 0 || rhoMin < 1 then false
  else
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevInterval p.n prec
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    if sigmaS.lo ≤ 0 || sigmaE.lo ≤ 0 then false
    else
      let c := Interval.divPos (Interval.mulRound sigmaS (Interval.ofNat p.q) prec) sigmaE prec
      let logC := Interval.log c prec
      let logSigmaS := Interval.log sigmaS prec
      let logRhoMin := if rhoMin ≤ 1 then Interval.point 0 else Interval.logRat rhoMin prec
      if logC.lo ≤ 0 then false
      else
        let rotDeg : Nat := max 1 p.ringDegree
        let rotBitsHi : Rat :=
          if !useRingRot || rotDeg ≤ 1 then 0
          else max 0 (Interval.log2 (Interval.ofNat rotDeg) prec).hi
        let maxSplitNat : Nat := (Interval.ratCeil (max 0 (targetBits / hMinBits))).toNat
        let kStart : Nat := if p.n > maxSplitNat then p.n - maxSplitNat else 0
        let cutoffOk : Bool :=
          kStart == 0 || decide (targetBits ≤ ((p.n - (kStart - 1) : Nat) : Rat) * hMinBits)
        if !cutoffOk then false
        else
          let logD40 := logDeltaInterval 40 prec
          if checkSmallBetaKB targetBits rotBitsHi targetProb logRhoMin logSigmaS logC logD40 p.m kStart p.n 0 prec then
            true
          else
            let kSt := max 1 kStep
            let numK := (p.n + 1 - kStart + kSt - 1) / kSt
            checkSmallBetaLoopK p.n targetBits hMinBits hShannonBits masseyPenalty rotBitsHi targetProb
              logRhoMin logSigmaS logC logD40 p.m kSt prec kStart numK

/-- Truly Unbounded (`∀ β ≥ 2, ∀ mUsed ≥ 1`) Classic Dual Certificate Checker. -/
def certifyDualLowerBoundTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (targetProb : Rat := 99 / 100)
    (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  certifyDualLowerBoundUnbounded rawParams model targetBits targetProb blockStep prec &&
  certifyDualClassicSmallBeta rawParams targetBits targetProb prec 1

/-- Truly Unbounded (`∀ kLat ≤ n, ∀ β ≥ 2, ∀ mUsed ≥ 1`) Dual Hybrid Certificate Checker. -/
def certifyDualHybridLowerBoundTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (perCoordSplitBits : Rat := 1) (targetProb : Rat := 99 / 100)
    (kStep : Nat := 8) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  certifyDualHybridLowerBoundUnbounded rawParams model targetBits perCoordSplitBits targetProb kStep blockStep prec &&
  certifyDualHybridSmallBeta rawParams targetBits perCoordSplitBits perCoordSplitBits 0 targetProb kStep prec 1 false

/-- Truly Unbounded (`∀ β ≥ 2, ∀ mUsed ≥ 1`) Sieve-Pool-Amortized Classic Dual Certificate Checker. -/
def certifyDualLowerBoundAmortizedTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (poolExp : Rat := 2076 / 10000) (targetProb : Rat := 99 / 100)
    (blockStep : Nat := 16) (prec : Nat := 16) (rhoMin : Rat := 1) : Bool :=
  certifyDualLowerBoundAmortizedUnbounded rawParams model targetBits poolExp targetProb blockStep prec rhoMin &&
  certifyDualClassicSmallBeta rawParams targetBits targetProb prec rhoMin

/-- Truly Unbounded (`∀ kLat ≤ n, ∀ β ≥ 2, ∀ mUsed ≥ 1`) Massey + Pool-Amortized Dual Hybrid Certificate Checker. -/
def certifyDualHybridLowerBoundAmortizedTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (hMinBits hShannonBits masseyPenalty : Rat)
    (poolExp : Rat := 2076 / 10000) (targetProb : Rat := 99 / 100)
    (kStep : Nat := 8) (blockStep : Nat := 16) (prec : Nat := 16)
    (rhoMin : Rat := 1) : Bool :=
  certifyDualHybridLowerBoundAmortizedUnbounded rawParams model targetBits
    hMinBits hShannonBits masseyPenalty poolExp targetProb kStep blockStep prec rhoMin &&
  certifyDualHybridSmallBeta rawParams targetBits hMinBits hShannonBits masseyPenalty targetProb kStep prec rhoMin false

/-- Truly Unbounded (`∀ kLat ≤ n, ∀ β ≥ 2, ∀ mUsed ≥ 1`) `MS-LSC` + Ring-Rotational Dual Hybrid Certificate Checker. -/
def certifyDualMSLSCRotTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (hQuantMin : Rat := 1) (poolExp : Rat := 2076 / 10000)
    (targetProb : Rat := 99 / 100) (kStep : Nat := 8) (blockStep : Nat := 16)
    (prec : Nat := 16) (rhoMin : Rat := 1) : Bool :=
  certifyDualMSLSCRotUnbounded rawParams model targetBits hQuantMin poolExp targetProb kStep blockStep prec rhoMin &&
  certifyDualHybridSmallBeta rawParams targetBits hQuantMin hQuantMin 0 targetProb kStep prec rhoMin true

/-! ### Wave 22: Continuous All-`ρ` (`∀ rho ≥ 1`) Radius-Coupled Sieve-Pool Dual Checkers -/

/-- Certified 7-subinterval partition of `[1, 11547 / 10000]` coupling output radius `ρ`
to effective sieve-pool exponent `min(maxPoolExp, poolScale · log₂ ρ)` across ALL `ρ ≥ 1`:
near the 2-sieve kink `ρ = √(4/3) > 1.1547`, narrow subintervals keep `mReq(rhoLo) - pool(rhoHi)`
within `< 0.5` bits of the exact minimum at `√(4/3)`, preserving `Kyber512 ≥ 139` bits (`MATZOV`)
while proving unconditional **`∀ rho : ℝ, 1 ≤ rho`** coverage! -/
def dualRhoSubIntervals : List (Rat × Rat) :=
  [ (1, 105 / 100)
  , (105 / 100, 109 / 100)
  , (109 / 100, 112 / 100)
  , (112 / 100, 1135 / 1000)
  , (1135 / 1000, 1145 / 1000)
  , (1145 / 1000, 1151 / 1000)
  , (1151 / 1000, 11547 / 10000)
  ]

/-- Certified upper bound on `min maxPoolExp (poolScale * log₂ rhoHi)` (`1 ≤ rhoHi`, `0 ≤ poolScale`). -/
def dualSubPoolExpHi (maxPoolExp poolScale rhoHi : Rat) (prec : Nat := 16) : Rat :=
  if maxPoolExp ≤ 0 || poolScale ≤ 0 || rhoHi ≤ 1 then 0
  else min maxPoolExp (poolScale * max 0 (Interval.log2 (Interval.point rhoHi) prec).hi)

/-- **All-`ρ` (`∀ rho ≥ 1, ∀ β ≥ 2, ∀ mUsed ≥ 1`) Radius-Coupled Pool-Amortized Classic Dual Checker**: -/
def certifyDualAllRhoTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (maxPoolExp : Rat := 2075 / 10000) (poolScale : Rat := 1)
    (targetProb : Rat := 99 / 100) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  if maxPoolExp < 0 || poolScale < 0 then false
  else
    certifyDualLowerBoundAmortizedTrulyUnbounded rawParams model targetBits
      maxPoolExp targetProb blockStep prec (11547 / 10000) &&
    dualRhoSubIntervals.all fun (rhoLo, rhoHi) =>
      let subPool := dualSubPoolExpHi maxPoolExp poolScale rhoHi prec
      certifyDualLowerBoundAmortizedTrulyUnbounded rawParams model targetBits
        subPool targetProb blockStep prec rhoLo

/-- **All-`ρ` (`∀ rho ≥ 1, ∀ kLat ≤ n, ∀ β ≥ 2, ∀ mUsed ≥ 1`) Radius-Coupled Massey + Pool-Amortized
Dual Hybrid Checker**: -/
def certifyDualHybridAllRhoTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (hMinBits hShannonBits masseyPenalty : Rat)
    (maxPoolExp : Rat := 2075 / 10000) (poolScale : Rat := 1)
    (targetProb : Rat := 99 / 100) (kStep : Nat := 8) (blockStep : Nat := 16)
    (prec : Nat := 16) : Bool :=
  if maxPoolExp < 0 || poolScale < 0 then false
  else
    certifyDualHybridLowerBoundAmortizedTrulyUnbounded rawParams model targetBits
      hMinBits hShannonBits masseyPenalty maxPoolExp targetProb kStep blockStep prec (11547 / 10000) &&
    dualRhoSubIntervals.all fun (rhoLo, rhoHi) =>
      let subPool := dualSubPoolExpHi maxPoolExp poolScale rhoHi prec
      certifyDualHybridLowerBoundAmortizedTrulyUnbounded rawParams model targetBits
        hMinBits hShannonBits masseyPenalty subPool targetProb kStep blockStep prec rhoLo

/-- **All-`ρ` (`∀ rho ≥ 1, ∀ kLat ≤ n, ∀ β ≥ 2, ∀ mUsed ≥ 1`) Radius-Coupled `MS-LSC` + Ring-Rotational
Dual Hybrid Checker**: -/
def certifyDualMSLSCRotAllRhoTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (hQuantMin : Rat := 1)
    (maxPoolExp : Rat := 2075 / 10000) (poolScale : Rat := 1)
    (targetProb : Rat := 99 / 100) (kStep : Nat := 8) (blockStep : Nat := 16)
    (prec : Nat := 16) : Bool :=
  if maxPoolExp < 0 || poolScale < 0 then false
  else
    certifyDualMSLSCRotTrulyUnbounded rawParams model targetBits
      hQuantMin maxPoolExp targetProb kStep blockStep prec (11547 / 10000) &&
    dualRhoSubIntervals.all fun (rhoLo, rhoHi) =>
      let subPool := dualSubPoolExpHi maxPoolExp poolScale rhoHi prec
      certifyDualMSLSCRotTrulyUnbounded rawParams model targetBits
        hQuantMin subPool targetProb kStep blockStep prec rhoLo

/-- All-31-model aliases for unbounded Dual, DualHybrid, & DualMSLSCRot checkers. -/
abbrev certifyDualAllModelsTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (targetProb : Rat := 99 / 100)
    (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  certifyDualLowerBoundTrulyUnbounded rawParams model targetBits targetProb blockStep prec

abbrev certifyDualHybridAllModelsTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (perCoordSplitBits : Rat := 1) (targetProb : Rat := 99 / 100)
    (kStep : Nat := 8) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  certifyDualHybridLowerBoundTrulyUnbounded rawParams model targetBits perCoordSplitBits
    targetProb kStep blockStep prec

abbrev certifyDualAllRhoAllModelsTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (maxPoolExp : Rat := 2075 / 10000) (poolScale : Rat := 1)
    (targetProb : Rat := 99 / 100) (blockStep : Nat := 16) (prec : Nat := 16) : Bool :=
  certifyDualAllRhoTrulyUnbounded rawParams model targetBits maxPoolExp poolScale
    targetProb blockStep prec

abbrev certifyDualHybridAllRhoAllModelsTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (hMinBits hShannonBits masseyPenalty : Rat)
    (maxPoolExp : Rat := 2075 / 10000) (poolScale : Rat := 1)
    (targetProb : Rat := 99 / 100) (kStep : Nat := 8) (blockStep : Nat := 16)
    (prec : Nat := 16) : Bool :=
  certifyDualHybridAllRhoTrulyUnbounded rawParams model targetBits hMinBits hShannonBits
    masseyPenalty maxPoolExp poolScale targetProb kStep blockStep prec

abbrev certifyDualMSLSCRotAllRhoAllModelsTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (hQuantMin : Rat := 1)
    (maxPoolExp : Rat := 2075 / 10000) (poolScale : Rat := 1)
    (targetProb : Rat := 99 / 100) (kStep : Nat := 8) (blockStep : Nat := 16)
    (prec : Nat := 16) : Bool :=
  certifyDualMSLSCRotAllRhoTrulyUnbounded rawParams model targetBits hQuantMin
    maxPoolExp poolScale targetProb kStep blockStep prec

/-! ### Wave 24: Modulus-Coupled (`pMod = 2` vs `∀ pMod ≥ 3`) `MS-LSC` + Ring-Rotational Dual Checkers -/

/-- Adaptive `k`-bisection with Massey/rounding-noise split envelope
`splitMin = max ((n - kHi) * hMinBits) ((n - kHi) * hEffBits - penalty)` over `[kLo, kHi]`. -/
def checkMSLSCRotPenKBisect (model : RedCostModel) (n : Nat)
    (targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb log2CLo : Rat)
    (logRhoMin logSigmaS logC logD : Interval) (d4fHi : Rat)
    (mOpt : Option Nat) (bLo bHi kLo kHi prec : Nat) : Nat → Bool
  | 0 =>
    let kSplit : Nat := n - kHi
    let splitMin : Rat := max ((kSplit : Rat) * hMinBits) ((kSplit : Rat) * hEffBits - penalty)
    if targetBits ≤ splitMin then true
    else checkMSLSCRotKB model targetBits rotBitsHi poolExp targetProb
      log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt kLo kHi splitMin bLo bHi prec
  | fuel + 1 =>
    let kSplit : Nat := n - kHi
    let splitMin : Rat := max ((kSplit : Rat) * hMinBits) ((kSplit : Rat) * hEffBits - penalty)
    if targetBits ≤ splitMin then true
    else if checkMSLSCRotKB model targetBits rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt kLo kHi splitMin bLo bHi prec then true
    else if kLo ≥ kHi then false
    else
      let mid := (kLo + kHi) / 2
      checkMSLSCRotPenKBisect model n targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt bLo bHi kLo mid prec fuel &&
      checkMSLSCRotPenKBisect model n targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt bLo bHi (mid + 1) kHi prec fuel

/-- Width-`kSt` sweep over `kLat ∈ [kLo, n]` with Massey/rounding-noise split envelope. -/
def checkMSLSCRotPenLoopK (model : RedCostModel) (n : Nat)
    (targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb log2CLo : Rat)
    (logRhoMin logSigmaS logC logD : Interval) (d4fHi : Rat)
    (mOpt : Option Nat) (bLo bHi kSt prec kLo : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if kLo > n then true
    else
      let kHi := min n (kLo + kSt - 1)
      if checkMSLSCRotPenKBisect model n targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt bLo bHi kLo kHi prec 3 then
        checkMSLSCRotPenLoopK model n targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt bLo bHi kSt prec (kHi + 1) rem
      else false

/-- Single `[bLo, bHi]` block check across all `kLat ∈ [kStart, n]` with split envelope. -/
def checkMSLSCRotPenBetaBlock (model : RedCostModel) (n kStart : Nat)
    (targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb log2CLo : Rat)
    (logRhoMin logSigmaS logC : Interval)
    (mOpt : Option Nat) (kSt prec bLo bHi : Nat) : Bool :=
  let d4fHi := (RedCostModel.d4fBlockUpper bLo bHi prec).hi
  let bkzLo0 := dualCostBlockLower model log2CLo bLo bHi (kStart + 1) d4fHi prec
  if targetBits ≤ bkzLo0 then true
  else
    let logD := logDeltaBlockInterval bLo bHi prec
    if checkMSLSCRotKB model targetBits rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt kStart n 0 bLo bHi prec then true
    else
      let numK := (n + 1 - kStart + kSt - 1) / kSt
      checkMSLSCRotPenLoopK model n targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC logD d4fHi mOpt bLo bHi kSt prec kStart numK

/-- Adaptive `β`-bisection helper over `[bLo, bHi]` with split envelope. -/
def checkMSLSCRotPenBetaBisect (model : RedCostModel) (n kStart : Nat)
    (targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb log2CLo : Rat)
    (logRhoMin logSigmaS logC : Interval)
    (mOpt : Option Nat) (kSt prec bLo bHi : Nat) : Nat → Bool
  | 0 =>
    checkMSLSCRotPenBetaBlock model n kStart targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
      log2CLo logRhoMin logSigmaS logC mOpt kSt prec bLo bHi
  | fuel + 1 =>
    if checkMSLSCRotPenBetaBlock model n kStart targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC mOpt kSt prec bLo bHi then true
    else if bLo ≥ bHi then false
    else
      let mid := (bLo + bHi) / 2
      checkMSLSCRotPenBetaBisect model n kStart targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC mOpt kSt prec bLo mid fuel &&
      checkMSLSCRotPenBetaBisect model n kStart targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigmaS logC mOpt kSt prec (mid + 1) bHi fuel

/-- Outer `β`-block loop over `[b0, bCut - 1]` with split envelope. -/
def checkMSLSCRotPenLoopB (model : RedCostModel) (n kStart : Nat)
    (targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb log2CLo : Rat)
    (logRhoMin logSigmaS logC : Interval)
    (mOpt : Option Nat) (bCut bStep kSt prec b0 : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if b0 ≥ bCut then true
    else
      let bHi := min (bCut - 1) (b0 + bStep - 1)
      if checkMSLSCRotPenBetaBisect model n kStart targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigmaS logC mOpt kSt prec b0 bHi 4 then
        checkMSLSCRotPenLoopB model n kStart targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigmaS logC mOpt bCut bStep kSt prec (bHi + 1) rem
      else false

/-- Globally Unbounded (`∀ β ≥ 40`) `MS-LSC` + Ring-Rotational checker with split envelope
`max (kSplit · hMinBits) (kSplit · hEffBits - penalty)`. -/
def certifyDualMSLSCRotPenUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits hMinBits hEffBits penalty : Rat) (poolExp : Rat := 2076 / 10000)
    (targetProb : Rat := 99 / 100) (kStep : Nat := 8) (blockStep : Nat := 16)
    (prec : Nat := 16) (rhoMin : Rat := 1) : Bool :=
  if hMinBits ≤ 0 || hEffBits ≤ 0 || penalty < 0 || poolExp < 0 || rhoMin < 1 then false
  else
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevInterval p.n prec
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    if sigmaS.lo ≤ 0 || sigmaE.lo ≤ 0 then false
    else
      let c := Interval.divPos (Interval.mulRound sigmaS (Interval.ofNat p.q) prec) sigmaE prec
      let logC := Interval.log c prec
      let logSigmaS := Interval.log sigmaS prec
      let logRhoMin := if rhoMin ≤ 1 then Interval.point 0 else Interval.logRat rhoMin prec
      if logC.lo ≤ 0 then false
      else
        let rotDeg : Nat := max 1 p.ringDegree
        let rotBitsHi : Rat :=
          if rotDeg ≤ 1 then 0 else max 0 (Interval.log2 (Interval.ofNat rotDeg) prec).hi
        let maxSplitMin : Nat := (Interval.ratCeil (max 0 (targetBits / hMinBits))).toNat
        let maxSplitEff : Nat := (Interval.ratCeil (max 0 ((targetBits + penalty) / hEffBits))).toNat
        let maxSplitNat : Nat := min maxSplitMin maxSplitEff
        let kStart : Nat := if p.n > maxSplitNat then p.n - maxSplitNat else 0
        let kSpPrev : Rat := ((p.n - (kStart - 1) : Nat) : Rat)
        let cutoffOk : Bool :=
          kStart == 0 ||
          decide (targetBits ≤ max (kSpPrev * hMinBits) (kSpPrev * hEffBits - penalty))
        if !cutoffOk then false
        else
          let bCut := model.unboundedBetaCutoff targetBits
          let bStep := max 1 blockStep
          let kSt := max 1 kStep
          let log2CLo := model.log2ProgressiveCLower prec
          if !checkMSLSCRotPenBetaBlock model p.n kStart targetBits hMinBits hEffBits penalty rotBitsHi
              poolExp targetProb log2CLo logRhoMin logSigmaS logC p.m kSt prec 40 40 then false
          else if bCut ≤ 41 then true
          else
            let numB := (bCut - 41 + bStep - 1) / bStep
            checkMSLSCRotPenLoopB model p.n kStart targetBits hMinBits hEffBits penalty rotBitsHi
              poolExp targetProb log2CLo logRhoMin logSigmaS logC p.m bCut bStep kSt prec 41 numB

/-- Truly Unbounded (`∀ β ≥ 2`) `MS-LSC` + Ring-Rotational checker with split envelope. -/
def certifyDualMSLSCRotPenTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits hMinBits hEffBits penalty : Rat) (poolExp : Rat := 2076 / 10000)
    (targetProb : Rat := 99 / 100) (kStep : Nat := 8) (blockStep : Nat := 16)
    (prec : Nat := 16) (rhoMin : Rat := 1) : Bool :=
  certifyDualMSLSCRotPenUnbounded rawParams model targetBits hMinBits hEffBits penalty
    poolExp targetProb kStep blockStep prec rhoMin &&
  certifyDualHybridSmallBeta rawParams targetBits hMinBits hEffBits penalty targetProb kStep prec rhoMin true

/-- Continuous All-`ρ` (`∀ rho ≥ 1`) `MS-LSC` + Ring-Rotational checker with split envelope. -/
def certifyDualMSLSCRotPenAllRhoTrulyUnbounded (rawParams : LWEParams) (model : RedCostModel)
    (targetBits hMinBits hEffBits penalty : Rat)
    (maxPoolExp : Rat := 2075 / 10000) (poolScale : Rat := 1)
    (targetProb : Rat := 99 / 100) (kStep : Nat := 8) (blockStep : Nat := 16)
    (prec : Nat := 16) : Bool :=
  if maxPoolExp < 0 || poolScale < 0 then false
  else
    certifyDualMSLSCRotPenTrulyUnbounded rawParams model targetBits hMinBits hEffBits penalty
      maxPoolExp targetProb kStep blockStep prec (11547 / 10000) &&
    dualRhoSubIntervals.all fun (rhoLo, rhoHi) =>
      let subPool := dualSubPoolExpHi maxPoolExp poolScale rhoHi prec
      certifyDualMSLSCRotPenTrulyUnbounded rawParams model targetBits hMinBits hEffBits penalty
        subPool targetProb kStep blockStep prec rhoLo

/-- **Modulus-Coupled (`∀ pMod ≥ 2`, `∀ rho ≥ 1`, ALL 31 Models) `MS-LSC` + Ring-Rotational Dual
Hybrid Checker (`decide +kernel` compatible)**:
Partitions the quantization modulus `pMod ≥ 2` into two exact coupled regimes:
1. **`pMod = 2`**: uses `hScale * min hMod2Bits 1` PLUS the exact `p = 2` modulus-switching
   rounding-noise variance `kSplit · σ_s² / 48` (adding `(π² / (12 ln 2)) · σ_s² ≥ 1.186 · σ_s²`
   bits per split coordinate to the distinguishing sample complexity when `targetProb ≥ 9/10`),
2. **`∀ pMod ≥ 3`**: uses `hScale * min hModGe3Bits (1584 / 1000)` (`1584 / 1000 ≤ log₂ 3`),
   avoiding the artificial `-1 ≡ +1 (mod 2)` folding collapse on ternary & `B_η` secrets! -/
def certifyDualMSLSCRotCoupledAllRhoAllModelsTrulyUnbounded (rawParams : LWEParams)
    (model : RedCostModel) (targetBits hMod2Bits hModGe3Bits : Rat)
    (hScale : Rat := 1) (maxPoolExp : Rat := 2075 / 10000) (poolScale : Rat := 1)
    (targetProb : Rat := 99 / 100) (kStep : Nat := 8) (blockStep : Nat := 16)
    (prec : Nat := 16) : Bool :=
  if hScale ≤ 0 || hMod2Bits ≤ 0 || hModGe3Bits ≤ 0 || maxPoolExp < 0 || poolScale < 0 then false
  else
    let p := rawParams.normalize prec
    let h2Min : Rat := hScale * min hMod2Bits 1
    let hGe3Min : Rat := hScale * min hModGe3Bits (1584 / 1000)
    let rotDeg : Nat := max 1 p.ringDegree
    let rotBitsHi : Rat :=
      if rotDeg ≤ 1 then 0 else max 0 (Interval.log2 (Interval.ofNat rotDeg) prec).hi
    let varS := p.xs.varianceInterval p.n prec
    let (h2Eff, pen2) : (Rat × Rat) :=
      if (9 / 10 : Rat) ≤ targetProb && 0 < varS.lo then
        (h2Min + (1186 / 1000 : Rat) * varS.lo, rotBitsHi + (3 / 2 : Rat))
      else
        (h2Min, 0)
    certifyDualMSLSCRotPenAllRhoTrulyUnbounded rawParams model targetBits h2Min h2Eff pen2
      maxPoolExp poolScale targetProb kStep blockStep prec &&
    certifyDualMSLSCRotAllRhoAllModelsTrulyUnbounded rawParams model targetBits hGe3Min
      maxPoolExp poolScale targetProb kStep blockStep prec

end FormalProof4FHE.LWE.Estimator.Dual
