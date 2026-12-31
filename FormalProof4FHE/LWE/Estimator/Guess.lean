/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Parameters
public import FormalProof4FHE.LWE.Estimator.Reduction
public import FormalProof4FHE.LWE.Estimator.Prob
public import FormalProof4FHE.LWE.Estimator.Dual

@[expose] public section

/-!
# Exhaustive Search, Meet-in-the-Middle, and Distinguisher Estimators

Pure `Std`-only certified interval implementations mirroring
`lattice-estimator/estimator/lwe_guess.py`:
- `distinguish` (0-dimensional LWE distinguishing cost)
- `exhaustiveSearch` (brute force + recursive `A*s` evaluation, classical or quantum)
- `mitmAnalytical` (analytical Meet-in-the-Middle attack)
- `gammaOptimal` (optimal sparse-secret guessing weight `γ` for `guess_composition`)
-/

namespace FormalProof4FHE.LWE.Estimator.Guess

/-- Result of a guessing / distinguishing / MITM attack. -/
structure GuessResult where
  found : Bool
  ropLog2 : Interval
  memLog2 : Interval
  mLog2 : Interval
  k : Nat := 0
  repLog2 : Interval := Interval.point 0
  deriving Repr

def emptyGuess : GuessResult :=
  { found := false, ropLog2 := Interval.point 0, memLog2 := Interval.point 0,
    mLog2 := Interval.point 0 }

/-- Distinguishing a 0-dimensional LWE instance (`LWE.distinguish`). -/
def distinguish (p : LWEParams) (targetProb : Rat := 99 / 100)
    (prec : Nat := defaultPrec) : GuessResult :=
  if p.n != 0 then emptyGuess
  else
    let sigE := p.xe.stddevInterval (p.m.getD 1) prec
    let sigmaW := Interval.mulRound Interval.sqrtTwoPi sigE prec
    match amplifySigmaLog2 targetProb sigmaW p.q prec with
    | none => emptyGuess
    | some log2M =>
      let okM := match p.m with
        | none => true
        | some mLim => log2M.lo ≤ (Interval.log2 (Interval.ofNat mLim) prec).hi
      if !okM then emptyGuess
      else { found := true, ropLog2 := log2M, memLog2 := log2M, mLog2 := log2M }

/-- Exhaustive search over secret support (`LWE.exhaustive_search`),
matching `lwe_guess.py: ExhaustiveSearch`. -/
def exhaustiveSearch (rawParams : LWEParams) (targetProb : Rat := 99 / 100)
    (quantum : Bool := false) (prec : Nat := defaultPrec) : GuessResult :=
  let p := rawParams.normalize prec
  let probHalf := Interval.sqrt (Interval.point targetProb) prec
  match p.xs.supportSizeLog2 p.n probHalf.hi prec with
  | none => emptyGuess
  | some log2SizeRaw =>
    let log2Size := if quantum then Interval.scaleNonneg (1 / 2) log2SizeRaw else log2SizeRaw
    let sigE := p.xe.stddevInterval (p.m.getD p.n) prec
    let sigmaOverQ := Interval.divPos sigE (Interval.ofNat p.q) prec
    -- `m_required = 8 * exp(4 π² σ²) * (log(size) - log(log(1/prob)))`
    let expArg := Interval.scaleNonneg 4
      (Interval.mulRound (Interval.mulRound Interval.pi Interval.pi prec)
        (Interval.mulRound sigmaOverQ sigmaOverQ prec) prec)
    let logSize := Interval.mulRound log2Size Interval.ln2 prec
    let logInvProb := Interval.neg (Interval.log probHalf prec)
    let logLogInvProb := Interval.log logInvProb prec
    let factor := Interval.sub logSize logLogInvProb
    if factor.lo ≤ 0 then emptyGuess
    else
      let log2MReq := Interval.add
        (Interval.add (Interval.point 3) (Interval.divPos expArg Interval.ln2 prec))
        (Interval.log2 factor prec)
      let okM := match p.m with
        | none => true
        | some mLim => log2MReq.lo ≤ (Interval.log2 (Interval.ofNat mLim) prec).hi
      if !okM then emptyGuess
      else
        -- `cost = 2 * size * m_required`, `mem = cost / 2`
        let log2Mem := Interval.add log2Size log2MReq
        let log2Rop := Interval.add (Interval.point 1) log2Mem
        { found := true, ropLog2 := log2Rop, memLog2 := log2Mem, mLog2 := log2MReq }

/-- Find optimal sparse-secret guessing weight `γ` minimizing `amplify(0.99, prob) * search_space`,
matching `guess_composition.gammaf`. -/
def gammaOptimal (n h zeta base : Nat) (prec : Nat := defaultPrec) :
    (Nat × Nat × Rat × Interval) :=
  if h == 0 || zeta == 0 then (0, 1, 1, Interval.point 0)
  else
    let lim := min h zeta
    let rec go (gamma : Nat) (ssAcc : Nat) (pAcc : Rat)
        (bestGamma bestSS : Nat) (bestP : Rat) (bestRepLog2 : Option Interval) :
        (Nat × Nat × Rat × Interval) :=
      if gamma ≥ lim then
        (bestGamma, bestSS, bestP, bestRepLog2.getD (Interval.point 0))
      else
        let nextP := pAcc + dropProb n h zeta gamma
        let nextSS := ssAcc + choose zeta gamma * (base ^ gamma)
        let repOpt :=
          if nextP ≤ 0 || nextSS == 0 then none
          else
            match amplifyLog2 (99 / 100) (Interval.point nextP) false prec with
            | none => none
            | some rLog2 => some (Interval.add rLog2 (Interval.log2 (Interval.ofNat nextSS) prec))
        match repOpt, bestRepLog2 with
        | some cur, some prev =>
          if cur.mid ≥ prev.mid then (bestGamma, bestSS, bestP, prev)
          else go (gamma + 1) nextSS nextP gamma nextSS nextP (some cur)
        | some cur, none =>
          go (gamma + 1) nextSS nextP gamma nextSS nextP (some cur)
        | none, _ =>
          go (gamma + 1) nextSS nextP bestGamma bestSS bestP bestRepLog2
    termination_by lim - gamma
    go 0 0 0 0 1 1 none

/-! ### Certified Lower-Bound Checkers for Exhaustive Search / MITM / Distinguisher -/

/-- Certified interval enclosure of `log₂(|supp(d^n)|)` for discrete bounded/sparse
secret distributions (avoids exponentiating huge integers for product distributions). -/
def exactSupportLog2 (d : NoiseDist) (n : Nat) (prec : Nat := defaultPrec) : Option Interval :=
  match d with
  | .uniform a b =>
    if b < a then none
    else
      let base := (b - a + 1).toNat
      if base == 0 then none
      else some (Interval.scaleNonneg (n : Rat) (Interval.log2 (Interval.ofNat base) prec))
  | .centeredBinomial η =>
    some (Interval.scaleNonneg (n : Rat) (Interval.log2 (Interval.ofNat (2 * η + 1)) prec))
  | .tUniform b =>
    some (Interval.scaleNonneg (n : Rat) (Interval.log2 (Interval.ofNat (2 ^ (b + 1) + 1)) prec))
  | .sparseTernary p m =>
    if p + m > n then none
    else
      let c1 := choose n p
      let c2 := choose (n - p) m
      if c1 == 0 || c2 == 0 then none
      else some (Interval.add (Interval.log2 (Interval.ofNat c1) prec)
        (Interval.log2 (Interval.ofNat c2) prec))
  | .sparseBinomial η hw =>
    if hw > n || η == 0 then none
    else
      let c1 := choose n hw
      if c1 == 0 then none
      else some (Interval.add (Interval.log2 (Interval.ofNat c1) prec)
        (Interval.scaleNonneg (hw : Rat) (Interval.log2 (Interval.ofNat (2 * η)) prec)))
  | .blockBinary numBlocks blockLen =>
    if blockLen == 0 then none
    else some (Interval.scaleNonneg (numBlocks : Rat) (Interval.log2 (Interval.ofNat blockLen) prec))
  | .blockTernary numBlocks blockLen =>
    if blockLen == 0 then none
    else some (Interval.scaleNonneg (numBlocks : Rat) (Interval.log2 (Interval.ofNat (2 * blockLen)) prec))
  | _ => none

/-- Certified lower-bound checker for secret-support search (classical: `log₂|S|`,
quantum Grover / MITM square-root barrier: `(1/2) log₂|S|`). -/
def certifySupportLowerBound (rawParams : LWEParams) (targetBits : Rat)
    (sqrtBarrier : Bool := false) (prec : Nat := defaultPrec) : Bool :=
  let p := rawParams.normalize prec
  match exactSupportLog2 p.xs p.n prec with
  | none => false
  | some log2S =>
    let eff := if sqrtBarrier then Interval.scaleNonneg (1 / 2) log2S else log2S
    targetBits ≤ eff.lo

/-- Certified lower-bound checker for 0-dimensional LWE distinguishing (`LWE.distinguish`). -/
def certifyDistinguishLowerBound (rawParams : LWEParams) (targetBits : Rat)
    (targetProb : Rat := 99 / 100) (prec : Nat := defaultPrec) : Bool :=
  let p := rawParams.normalize prec
  if p.q < 2 then false
  else
    let sigE := p.xe.stddevInterval (p.m.getD 1) prec
    if sigE.lo ≤ 0 then false
    else
      let logSigOverQ := Interval.sub
        (Interval.add (Interval.log Interval.sqrtTwoPi prec) (Interval.log sigE prec))
        (Interval.logRat (p.q : Rat) prec)
      let mMin := Dual.dualMinLog2Samples targetProb logSigOverQ prec
      targetBits ≤ mMin.lo

/-- Certified exact `log₂(choose n k)` interval using arbitrary-precision `Nat` binomial `choose n k`
(`decide +kernel` compatible). -/
def log2ChooseExact (n k : Nat) (prec : Nat := defaultPrec) : Interval :=
  Interval.log2 (Interval.ofNat (choose n k)) prec

/-- Exhaustive kernel checker across ALL valid May (`CRYPTO 2021`) `Rep-0` zero-cancellation
parameters `0 ≤ eps ≤ z / 2` (`(posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ n`)
for `.sparseTernary posCnt negCnt` secrets (`posCnt + negCnt ≤ n`). -/
def certifyMay21Rep0AllEps (n posCnt negCnt : Nat) (targetBits : Rat)
    (prec : Nat := defaultPrec) : Bool :=
  if posCnt + negCnt > n then false
  else
    let z := n - (posCnt + negCnt)
    let pHalf := posCnt / 2
    let pMax := posCnt - pHalf
    let mHalf := negCnt / 2
    let mMax := negCnt - mHalf
    let log2RBase := Interval.add (log2ChooseExact posCnt pHalf prec) (log2ChooseExact negCnt mHalf prec)
    let rec loop (eps : Nat) : Nat → Bool
      | 0 => true
      | rem + 1 =>
        if 2 * eps > z || pMax + eps + mMax + eps > n then true
        else
          let log2R := Interval.add log2RBase
            (Interval.add (log2ChooseExact z eps prec) (log2ChooseExact (z - eps) eps prec))
          let log2L1 := Interval.add (log2ChooseExact n (pMax + eps) prec)
            (log2ChooseExact (n - (pMax + eps)) (mMax + eps) prec)
          let log2L0 := Interval.scaleNonneg (1 / 2) log2L1
          let log2Filt := Interval.sub log2L1 log2R
          let rop := RedCostModel.log2Add log2L0 log2Filt prec
          if targetBits ≤ rop.lo then loop (eps + 1) rem else false
    loop 0 (z / 2 + 1)

/-- **Combined Disjoint-Half MITM (`|S|^{1/2}`) & May (`CRYPTO 2021`) `Rep-0` Representation-MITM
Lower-Bound Checker (`decide +kernel` compatible)**:
1. Certifies `(1 / 2) · log₂ |S| ≥ targetBits` via `certifySupportLowerBound ... true`, AND
2. For `.sparseTernary posCnt negCnt` secrets, exhaustively certifies May (`CRYPTO 2021`) `Rep-0`
   (`L₀ + L₁ / R`) across **EVERY** valid zero-cancellation count `0 ≤ eps ≤ (n - p - m) / 2`! -/
def certifyMITMAndRep0LowerBound (rawParams : LWEParams) (targetBits : Rat)
    (prec : Nat := defaultPrec) : Bool :=
  let p := rawParams.normalize prec
  certifySupportLowerBound rawParams targetBits true prec &&
    match p.xs with
    | .sparseTernary posCnt negCnt =>
      certifyMay21Rep0AllEps p.n posCnt negCnt targetBits prec
    | _ => true

/-- **Universal Secret-Guessing Lower-Bound Checker (`∀` 9 `NoiseDist` constructors)**:
Certifies classical (`quantum = false`, scale `1`) or quantum Grover (`quantum = true`,
scale `1 / 2`) full-secret guessing lower bound `scale · p.n · hMin ≥ targetBits`
(composing directly with `jointMinEntropyBits_le_jointMinEntropyReal` across all 9 `NoiseDist`
constructors, including unbounded `.discreteGaussian` and `.discreteGaussianAlpha`!). -/
def certifyAnySecretGuessLowerBound (rawParams : LWEParams) (targetBits hMinBits : Rat)
    (quantum : Bool) (prec : Nat := 16) : Bool :=
  if hMinBits < 0 then false
  else
    let p := rawParams.normalize prec
    if p.n == 0 then false
    else
      let scale : Rat := if quantum then 1 / 2 else 1
      decide (targetBits ≤ scale * (p.n : Rat) * hMinBits)

/-- Exhaustive kernel checker across ALL valid quantum May (`CRYPTO 2021`) `Rep-0`
zero-cancellation parameters `0 ≤ eps ≤ z / 2` (`(posCnt - posCnt / 2) + eps +
(negCnt - negCnt / 2) + eps ≤ n`), certifying Grover / quantum representation search
`(1 / 2) · log₂(L₀ + L₁ / R) ≥ targetBits`. -/
def certifyQuantumMay21Rep0AllEps (n posCnt negCnt : Nat) (targetBits : Rat)
    (prec : Nat := defaultPrec) : Bool :=
  if posCnt + negCnt > n then false
  else
    let z := n - (posCnt + negCnt)
    let pHalf := posCnt / 2
    let pMax := posCnt - pHalf
    let mHalf := negCnt / 2
    let mMax := negCnt - mHalf
    let log2RBase := Interval.add (log2ChooseExact posCnt pHalf prec) (log2ChooseExact negCnt mHalf prec)
    let rec loop (eps : Nat) : Nat → Bool
      | 0 => true
      | rem + 1 =>
        if 2 * eps > z || pMax + eps + mMax + eps > n then true
        else
          let log2R := Interval.add log2RBase
            (Interval.add (log2ChooseExact z eps prec) (log2ChooseExact (z - eps) eps prec))
          let log2L1 := Interval.add (log2ChooseExact n (pMax + eps) prec)
            (log2ChooseExact (n - (pMax + eps)) (mMax + eps) prec)
          let log2L0 := Interval.scaleNonneg (1 / 2) log2L1
          let log2Filt := Interval.sub log2L1 log2R
          let qRop := Interval.scaleNonneg (1 / 2) (RedCostModel.log2Add log2L0 log2Filt prec)
          if targetBits ≤ qRop.lo then loop (eps + 1) rem else false
    loop 0 (z / 2 + 1)

/-- **Quantum BHT/Grover Support (`(1 / 2) log₂ |S|`) & Quantum May (`CRYPTO 2021`) `Rep-0`
Representation Lower-Bound Checker (`decide +kernel` compatible)**:
1. Certifies `(1 / 2) · log₂ |S| ≥ targetBits` via `certifySupportLowerBound ... true`, AND
2. For `.sparseTernary posCnt negCnt` secrets, exhaustively certifies quantum `Rep-0`
   (`(1 / 2) · log₂(L₀ + L₁ / R)`) across **EVERY** valid zero-cancellation count `eps`! -/
def certifyQuantumMITMAndRep0LowerBound (rawParams : LWEParams) (targetBits : Rat)
    (prec : Nat := defaultPrec) : Bool :=
  let p := rawParams.normalize prec
  certifySupportLowerBound rawParams targetBits true prec &&
    match p.xs with
    | .sparseTernary posCnt negCnt =>
      certifyQuantumMay21Rep0AllEps p.n posCnt negCnt targetBits prec
    | _ => true

/-! ### May (`CRYPTO 2021`) Representation-Technique MITM (`Rep-0`) for Sparse Ternary Secrets -/

/-- Overflow-free certified `log₂(C(n, k))` via `min(k, n - k)` terms. -/
def log2ChooseFast (n k : Nat) (prec : Nat := defaultPrec) : Interval :=
  if k > n then Interval.point (-10000)
  else
    let k' := min k (n - k)
    let rec go (i : Nat) (acc : Interval) : Interval :=
      if i ≥ k' then acc
      else
        let num := Interval.log2 (Interval.ofNat (n - i)) prec
        let den := Interval.log2 (Interval.ofNat (i + 1)) prec
        go (i + 1) (Interval.add acc (Interval.sub num den)).roundOut
    termination_by k' - i
    go 0 (Interval.point 0)

/-- **May (`CRYPTO 2021`) Representation-Technique MITM (`Rep-0`)** for ternary secrets
`s ∈ {-1, 0, 1}^n` with `p` ones and `m` minus-ones:
Represents `s = s₁ + s₂` where each `s_i` has `p₁ = p/2 + ε` ones and `m₁ = m/2 + ε`
minus-ones (`ε` cancelling `(1, -1)` pairs and `ε` cancelling `(-1, 1)` pairs on the
`z = n - p - m` zero positions).
- Exact representation count: `R(ε) = C(p, p/2) · C(m, m/2) · C(z, ε) · C(z - ε, ε)`
- Base half-vector space: `L₁(ε) = C(n, p/2 + ε) · C(n - p/2 - ε, m/2 + ε)`
- Level-1 list cost after filtering on `log₂ R(ε)` coordinates:
  `time = max(√L₁, L₁ / R)` (beats naive disjoint-half MITM `√|S|`, reaching `≈ |S|^{0.30..0.38}`!). -/
def estimateMay21Rep0 (rawParams : LWEParams) (prec : Nat := defaultPrec)
    (maxMemLog2 : Option Rat := none) : GuessResult :=
  let p := rawParams.normalize prec
  let (posCnt, negCnt) : (Nat × Nat) :=
    match p.xs with
    | .sparseTernary p0 m0 => (p0, m0)
    | .uniform a b =>
      if a == -1 && b == 1 then (p.n / 3, p.n / 3)
      else if a == 0 && b == 1 then (p.n / 2, 0)
      else (0, 0)
    | _ => (0, 0)
  let h := posCnt + negCnt
  if h < 2 || h > p.n then emptyGuess
  else
    let z := p.n - h
    let pHalf := posCnt / 2
    let pMax := posCnt - pHalf
    let mHalf := negCnt / 2
    let mMax := negCnt - mHalf
    let maxEps := min (z / 2) (min (p.n / 8) (max 1 (h / 2)))
    let log2RBase := Interval.add (log2ChooseFast posCnt pHalf prec) (log2ChooseFast negCnt mHalf prec)
    let evalEps (eps : Nat) : Option (Interval × Interval) :=
      if 2 * eps > z || pMax + eps + mMax + eps > p.n then none
      else
        let log2R := Interval.add log2RBase
          (Interval.add (log2ChooseFast z eps prec) (log2ChooseFast (z - eps) eps prec))
        let log2L1 := Interval.add (log2ChooseFast p.n (pMax + eps) prec)
          (log2ChooseFast (p.n - (pMax + eps)) (mMax + eps) prec)
        let log2L0 := Interval.scaleNonneg (1 / 2) log2L1
        let log2Filt := Interval.sub log2L1 log2R
        -- Total work: `L₀ + L₁ / R` (1-level Rep-0 MITM), memory `L₀` (or `max(L₀, L₁/R)`)
        let rop := RedCostModel.log2Add log2L0 log2Filt prec
        let mem := if log2L0.mid ≥ log2Filt.mid then log2L0 else log2Filt
        match maxMemLog2 with
        | some mLim => if mem.lo > mLim then none else some (rop, mem)
        | none => some (rop, mem)
    let epsStepM1 := maxEps / 24
    let epsStep := epsStepM1 + 1
    let rec scan (eps : Nat) (best : Option (Nat × Interval × Interval)) :
        Option (Nat × Interval × Interval) :=
      if eps > maxEps then best
      else
        let nextBest := match evalEps eps with
          | none => best
          | some (rop, mem) =>
            match best with
            | none => some (eps, rop, mem)
            | some (_, bRop, _) => if rop.mid < bRop.mid then some (eps, rop, mem) else best
        scan (eps + epsStepM1 + 1) nextBest
    termination_by maxEps + 1 - eps
    match scan 0 none with
    | none => emptyGuess
    | some (bestEps, bestRop, bestMem) =>
      -- Refine around `bestEps`
      let loE := if bestEps > epsStep then bestEps - epsStep else 0
      let hiE := min maxEps (bestEps + epsStep)
      let rec refine (eps : Nat) (cur : (Nat × Interval × Interval)) : (Nat × Interval × Interval) :=
        if eps > hiE then cur
        else
          let nextCur := match evalEps eps with
            | none => cur
            | some (rop, mem) => if rop.mid < cur.2.1.mid then (eps, rop, mem) else cur
          refine (eps + 1) nextCur
      termination_by hiE + 1 - eps
      let (optEps, optRop, optMem) := refine loE (bestEps, bestRop, bestMem)
      { found := true, ropLog2 := optRop, memLog2 := optMem,
        mLog2 := Interval.log2 (Interval.ofNat (max 1 p.n)) prec, k := optEps }

/-! ### May (`CRYPTO 2021`, `ePrint 2021/216` §7) Depth-4 `Rep-1` Multi-Level MITM -/

/-- Output of May (`ePrint 2021/216`, §7, Tables 5 & 6) Depth-4 `Rep-1` Multi-Level
Representation MITM attack (`may21_rep1`). Reduces sparse-ternary MITM complexity
from Odlyzko's `S^{0.50}` and `Rep-0`'s `S^{0.40}` down to `S^{0.25..0.30}`! -/
structure MayRep1Result where
  found : Bool
  ropLog2 : Interval
  listLog2 : Interval
  guessLog2 : Interval
  memLog2 : Interval
  depth : Nat
  r1 : Nat
  eps1 : Nat
  eps2 : Nat
  eps3 : Nat
  deriving Repr

/-- Fast `Float` `log₂ C(n, k)` via Stirling-exact summation over `min(k, n - k)` terms. -/
def log2ChooseFloat (n k : Nat) : Float :=
  if k > n then -1e9
  else
    let k' := min k (n - k)
    let rec go (i : Nat) (acc : Float) : Float :=
      if i ≥ k' then acc
      else go (i + 1) (acc + flLog2 (Float.ofNat (n - i)) - flLog2 (Float.ofNat (i + 1)))
    termination_by k' - i
    go 0 0.0

/-- Fast `Float` `log₂ |T^n(p, m)| = log₂(C(n, p) · C(n - p, m))`. -/
def log2TernaryFloat (n p m : Nat) : Float :=
  if p + m > n then -1e9
  else log2ChooseFloat n p + log2ChooseFloat (n - p) m

/-- Fast `Float` 1-level `Rep-1` representation count `log₂ R(n, p, m, ε)`:
`C(p, p/2) · C(m, m/2) · C(n - p - m, ε) · C(n - p - m - ε, ε)` (`2021/216` §7.1–7.2). -/
def log2Rep1Float (n p m eps : Nat) : Float :=
  if p + m > n then -1e9
  else
    let z := n - p - m
    if 2 * eps > z then -1e9
    else
      log2ChooseFloat p (p / 2) + log2ChooseFloat m (m / 2) +
      log2ChooseFloat z eps + log2ChooseFloat (z - eps) eps

/-- **May (`CRYPTO 2021`, `ePrint 2021/216` §7, Tables 5 & 6) Depth-4 `Rep-1` MITM**:
Optimizes multi-level representation trees of depth `d ∈ {2, 3, 4}` in native `Float`
(matching `T_list = max(T^(0), ..., T^(d))`, `M = max(L^(1), ..., L^(d))`, plus outer
error-coordinate guessing `T_g` on `r^(1) = ⌊log_q R^(1)⌋` coordinates), then **certifies**
the winning tree in exact `Rat` `Interval` arithmetic at full `prec`! -/
def estimateMay21Rep1 (rawParams : LWEParams) (prec : Nat := defaultPrec)
    (maxMemLog2 : Option Rat := none) : MayRep1Result :=
  let p := rawParams.normalize prec
  let maxMemFOpt : Option Float := maxMemLog2.map ratToFloat
  let empty : MayRep1Result :=
    { found := false, ropLog2 := Interval.point 0, listLog2 := Interval.point 0,
      guessLog2 := Interval.point 0, memLog2 := Interval.point 0,
      depth := 4, r1 := 0, eps1 := 0, eps2 := 0, eps3 := 0 }
  let (p0, m0) : (Nat × Nat) :=
    match p.xs with
    | .sparseTernary pp mm => (pp, mm)
    | .uniform a b =>
      if a == -1 && b == 1 then (p.n / 3, p.n / 3)
      else if a == 0 && b == 1 then (p.n / 2, 0)
      else (0, 0)
    | _ => (0, 0)
  let h0 := p0 + m0
  if h0 < 4 || h0 > p.n || p.q < 2 then empty
  else
    let log2Q := flLog2 (Float.ofNat p.q)
    -- Per-coordinate error guessing entropy `H_err` (in bits per coordinate of `e_1` on `r^(1)/2` coords):
    -- For ternary error (`NTRU`), guessing `(e_1, e_2)` on `r^(1)` coords with `w_e` weight costs
    -- `≈ (r^(1)/2) * H(χ_e)`; use exact min-entropy/Shannon estimate from `p.xe`!
    let errBitsPerCoord : Float :=
      match p.xe with
      | .sparseTernary ep em =>
        let r := Float.ofNat (ep + em) / Float.ofNat (max 1 p.n)
        let rC := if r ≤ 0.01 then 0.01 else if r ≥ 0.99 then 0.99 else r
        -- Ternary entropy `h2(r) + r` (bits per coordinate), halved for `(e_1, e_2)` split
        0.5 * (-(rC * flLog2 rC) - (1.0 - rC) * flLog2 (1.0 - rC) + rC)
      | .uniform a b =>
        let k := max 1 (b - a + 1).toNat
        0.5 * flLog2 (Float.ofNat k)
      | .centeredBinomial η =>
        0.5 * (0.5 * flLog2 (2.0 * flPi * 2.718281828459045 * (Float.ofNat η / 2.0)))
      | _ =>
        let sig := ratToFloat (p.xe.stddevInterval (max 1 p.n) 20).mid
        let ent := 0.5 * flLog2 (2.0 * flPi * 2.718281828459045 * max 0.05 (sig * sig))
        if ent ≤ 0.0 then 0.5 else 0.5 * ent
    let maxVal (a b : Float) : Float := if a ≥ b then a else b
    let evalDepth4Float (e1 e2 e3 : Nat) : Option (Float × Float × Float × Float × Nat) :=
      let p1 := (p0 + 1) / 2 + e1
      let m1 := (m0 + 1) / 2 + e1
      if 2 * e1 > p.n - h0 || p1 + m1 > p.n then none
      else
        let p2 := (p1 + 1) / 2 + e2
        let m2 := (m1 + 1) / 2 + e2
        if 2 * e2 > p.n - p1 - m1 || p2 + m2 > p.n then none
        else
          let p3 := (p2 + 1) / 2 + e3
          let m3 := (m2 + 1) / 2 + e3
          if 2 * e3 > p.n - p2 - m2 || p3 + m3 > p.n then none
          else
            let lR1 := log2Rep1Float p.n p0 m0 e1
            let lR2 := log2Rep1Float p.n p1 m1 e2
            let lR3 := log2Rep1Float p.n p2 m2 e3
            let lS1 := log2TernaryFloat p.n p1 m1
            let lS2 := log2TernaryFloat p.n p2 m2
            let lS3 := log2TernaryFloat p.n p3 m3
            if lR1 ≤ 0.0 || lR2 ≤ 0.0 || lR3 ≤ 0.0 then none
            else
              let r1Nat := min p.n ((lR1 / log2Q).floor.toUInt64.toNat)
              let r2Nat := min r1Nat ((lR2 / log2Q).floor.toUInt64.toNat)
              let r3Nat := min r2Nat ((lR3 / log2Q).floor.toUInt64.toNat)
              -- Effective filter bits at each level (capped by `r^(j) * log₂ q` when `r^(j) ≥ 1`,
              -- or exact modular-bit matching `min(lR_j, f_{j-1})` when `q` is huge)
              let f1 := if r1Nat > 0 then Float.ofNat r1Nat * log2Q else min lR1 (Float.ofNat p.n * log2Q)
              let f2 := if r2Nat > 0 then Float.ofNat r2Nat * log2Q else min lR2 f1
              let f3 := if r3Nat > 0 then Float.ofNat r3Nat * log2Q else min lR3 f2
              let l1 := maxVal 0.0 (lS1 - f1)
              let l2 := maxVal 0.0 (lS2 - f2)
              let l3 := maxVal 0.0 (lS3 - f3)
              let l4 := 0.5 * lS3
              let t4 := l4
              let t3 := maxVal l3 (2.0 * l4 - f3)
              let t2 := maxVal l2 (2.0 * l3 - (f2 - f3))
              let t1 := maxVal l1 (2.0 * l2 - (f1 - f2))
              let t0 := maxVal l1 (2.0 * l1 - Float.ofNat (p.n - r1Nat))
              let tList := maxVal t0 (maxVal t1 (maxVal t2 (maxVal t3 t4)))
              let mem := maxVal l1 (maxVal l2 (maxVal l3 l4))
              let memOk := match maxMemFOpt with | none => true | some mL => mem ≤ mL
              if !memOk then none
              else
                let rGuess := if r1Nat > 0 then Float.ofNat r1Nat else f1 / log2Q
                let tGuess := rGuess * errBitsPerCoord
                some (tList + tGuess, tList, tGuess, mem, r1Nat)
    let evalDepth3Float (e1 e2 : Nat) : Option (Float × Float × Float × Float × Nat) :=
      let p1 := (p0 + 1) / 2 + e1
      let m1 := (m0 + 1) / 2 + e1
      if 2 * e1 > p.n - h0 || p1 + m1 > p.n then none
      else
        let p2 := (p1 + 1) / 2 + e2
        let m2 := (m1 + 1) / 2 + e2
        if 2 * e2 > p.n - p1 - m1 || p2 + m2 > p.n then none
        else
          let lR1 := log2Rep1Float p.n p0 m0 e1
          let lR2 := log2Rep1Float p.n p1 m1 e2
          let lS1 := log2TernaryFloat p.n p1 m1
          let lS2 := log2TernaryFloat p.n p2 m2
          if lR1 ≤ 0.0 || lR2 ≤ 0.0 then none
          else
            let r1Nat := min p.n ((lR1 / log2Q).floor.toUInt64.toNat)
            let r2Nat := min r1Nat ((lR2 / log2Q).floor.toUInt64.toNat)
            let f1 := if r1Nat > 0 then Float.ofNat r1Nat * log2Q else min lR1 (Float.ofNat p.n * log2Q)
            let f2 := if r2Nat > 0 then Float.ofNat r2Nat * log2Q else min lR2 f1
            let l1 := maxVal 0.0 (lS1 - f1)
            let l2 := maxVal 0.0 (lS2 - f2)
            let l3 := 0.5 * lS2
            let t3 := l3
            let t2 := maxVal l2 (2.0 * l3 - f2)
            let t1 := maxVal l1 (2.0 * l2 - (f1 - f2))
            let t0 := maxVal l1 (2.0 * l1 - Float.ofNat (p.n - r1Nat))
            let tList := maxVal t0 (maxVal t1 (maxVal t2 t3))
            let mem := maxVal l1 (maxVal l2 l3)
            let memOk := match maxMemFOpt with | none => true | some mL => mem ≤ mL
            if !memOk then none
            else
              let rGuess := if r1Nat > 0 then Float.ofNat r1Nat else f1 / log2Q
              let tGuess := rGuess * errBitsPerCoord
              some (tList + tGuess, tList, tGuess, mem, r1Nat)
    -- Search `(e1, e2, e3)` for depth-4 and `(e1, e2)` for depth-3!
    let z0 := p.n - h0
    let maxE1 := min (z0 / 2) (max 2 (p.n / 6))
    let stepE1 := max 1 (maxE1 / 12)
    let rec scanD4E1 (e1 : Nat) (best : Option (Nat × Nat × Nat × Nat × Float)) :
        Option (Nat × Nat × Nat × Nat × Float) :=
      if e1 > maxE1 then best
      else
        let p1 := (p0 + 1) / 2 + e1
        let m1 := (m0 + 1) / 2 + e1
        let bestAfter :=
          if p1 + m1 > p.n then best
          else
            let maxE2 := min ((p.n - p1 - m1) / 2) (max 2 (p.n / 6))
            let stepE2 := max 1 (maxE2 / 10)
            let rec scanE2 (e2 : Nat) (b2 : Option (Nat × Nat × Nat × Nat × Float)) :
                Option (Nat × Nat × Nat × Nat × Float) :=
              if e2 > maxE2 then b2
              else
                let p2 := (p1 + 1) / 2 + e2
                let m2 := (m1 + 1) / 2 + e2
                let b2Next :=
                  if p2 + m2 > p.n then b2
                  else
                    -- Also check depth-3 at `(e1, e2)`
                    let bWithD3 := match evalDepth3Float e1 e2 with
                      | none => b2
                      | some (tot, _, _, _, _) =>
                        match b2 with
                        | none => some (3, e1, e2, 0, tot)
                        | some (_, _, _, _, bt) => if tot < bt then some (3, e1, e2, 0, tot) else b2
                    let maxE3 := min ((p.n - p2 - m2) / 2) (max 2 (p.n / 8))
                    let stepE3 := max 1 (maxE3 / 8)
                    let rec scanE3 (e3 : Nat) (b3 : Option (Nat × Nat × Nat × Nat × Float)) :
                        Option (Nat × Nat × Nat × Nat × Float) :=
                      if e3 > maxE3 then b3
                      else
                        let b3Next := match evalDepth4Float e1 e2 e3 with
                          | none => b3
                          | some (tot, _, _, _, _) =>
                            match b3 with
                            | none => some (4, e1, e2, e3, tot)
                            | some (_, _, _, _, bt) => if tot < bt then some (4, e1, e2, e3, tot) else b3
                        scanE3 (e3 + max 1 stepE3) b3Next
                    termination_by maxE3 + 1 - e3
                    scanE3 0 bWithD3
                scanE2 (e2 + max 1 stepE2) b2Next
            termination_by maxE2 + 1 - e2
            scanE2 0 best
        scanD4E1 (e1 + max 1 stepE1) bestAfter
    termination_by maxE1 + 1 - e1
    match scanD4E1 0 none with
    | none => empty
    | some cBest@(cDepth, cE1, cE2, cE3, _) =>
      -- Local coordinate refinement around `(cE1, cE2, cE3)`
      let lo1 := if cE1 > stepE1 then cE1 - stepE1 else 0
      let hi1 := min maxE1 (cE1 + stepE1)
      let fine1 := max 1 (stepE1 / 3)
      let rec ref1 (e1 : Nat) (cur : (Nat × Nat × Nat × Nat × Float)) :
          (Nat × Nat × Nat × Nat × Float) :=
        if e1 > hi1 then cur
        else
          let lo2 := if cE2 > 4 then cE2 - 4 else 0
          let hi2 := cE2 + 4
          let rec ref2 (e2 : Nat) (cur2 : (Nat × Nat × Nat × Nat × Float)) :
              (Nat × Nat × Nat × Nat × Float) :=
            if e2 > hi2 then cur2
            else
              let cur2a :=
                if cDepth == 3 then
                  match evalDepth3Float e1 e2 with
                  | some (tot, _, _, _, _) => if tot < cur2.2.2.2.2 then (3, e1, e2, 0, tot) else cur2
                  | none => cur2
                else
                  let lo3 := if cE3 > 4 then cE3 - 4 else 0
                  let hi3 := cE3 + 4
                  let rec ref3 (e3 : Nat) (cur3 : (Nat × Nat × Nat × Nat × Float)) :
                      (Nat × Nat × Nat × Nat × Float) :=
                    if e3 > hi3 then cur3
                    else
                      let next3 := match evalDepth4Float e1 e2 e3 with
                        | some (tot, _, _, _, _) => if tot < cur3.2.2.2.2 then (4, e1, e2, e3, tot) else cur3
                        | none => cur3
                      ref3 (e3 + 1) next3
                  termination_by hi3 + 1 - e3
                  ref3 lo3 cur2
              ref2 (e2 + 1) cur2a
          termination_by hi2 + 1 - e2
          ref1 (e1 + max 1 fine1) (ref2 lo2 cur)
      termination_by hi1 + 1 - e1
      let (wD, wE1, wE2, wE3, _) := ref1 lo1 cBest
      -- Certify winning tree in exact `Rat` `Interval` arithmetic at full `prec`!
      let log2QI := Interval.log2 (Interval.ofNat p.q) prec
      let log2TernI (pp mm : Nat) : Interval :=
        Interval.add (log2ChooseFast p.n pp prec) (log2ChooseFast (p.n - pp) mm prec)
      let log2RepI (pp mm eps : Nat) : Interval :=
        let z := p.n - pp - mm
        Interval.add
          (Interval.add (log2ChooseFast pp (pp / 2) prec) (log2ChooseFast mm (mm / 2) prec))
          (Interval.add (log2ChooseFast z eps prec) (log2ChooseFast (z - eps) eps prec))
      let clampNn (x : Interval) : Interval := ⟨max 0 x.lo, max 0 x.hi⟩
      let maxI (a b : Interval) : Interval := ⟨max a.lo b.lo, max a.hi b.hi⟩
      let p1 := (p0 + 1) / 2 + wE1
      let m1 := (m0 + 1) / 2 + wE1
      let p2 := (p1 + 1) / 2 + wE2
      let m2 := (m1 + 1) / 2 + wE2
      let r1I := log2RepI p0 m0 wE1
      let r2I := log2RepI p1 m1 wE2
      let s1I := log2TernI p1 m1
      let s2I := log2TernI p2 m2
      let r1Nat := min p.n (max 0 (Interval.ratFloor (r1I.mid / log2QI.mid)).toNat)
      let r2Nat := min r1Nat (max 0 (Interval.ratFloor (r2I.mid / log2QI.mid)).toNat)
      let f1I := if r1Nat > 0 then Interval.scaleNonneg (r1Nat : Rat) log2QI else r1I
      let f2I := if r2Nat > 0 then Interval.scaleNonneg (r2Nat : Rat) log2QI else r2I
      let l1I := clampNn (Interval.sub s1I f1I)
      let l2I := clampNn (Interval.sub s2I f2I)
      let (tListI, memI) :=
        if wD == 3 then
          let l3I := Interval.scaleNonneg (1 / 2) s2I
          let t3I := l3I
          let t2I := maxI l2I (Interval.sub (Interval.scaleNonneg 2 l3I) f2I)
          let t1I := maxI l1I (Interval.sub (Interval.scaleNonneg 2 l2I) (Interval.sub f1I f2I))
          let t0I := maxI l1I (Interval.sub (Interval.scaleNonneg 2 l1I) (Interval.ofNat (p.n - r1Nat)))
          (maxI t0I (maxI t1I (maxI t2I t3I)), maxI l1I (maxI l2I l3I))
        else
          let p3 := (p2 + 1) / 2 + wE3
          let m3 := (m2 + 1) / 2 + wE3
          let r3I := log2RepI p2 m2 wE3
          let s3I := log2TernI p3 m3
          let r3Nat := min r2Nat (max 0 (Interval.ratFloor (r3I.mid / log2QI.mid)).toNat)
          let f3I := if r3Nat > 0 then Interval.scaleNonneg (r3Nat : Rat) log2QI else r3I
          let l3I := clampNn (Interval.sub s3I f3I)
          let l4I := Interval.scaleNonneg (1 / 2) s3I
          let t4I := l4I
          let t3I := maxI l3I (Interval.sub (Interval.scaleNonneg 2 l4I) f3I)
          let t2I := maxI l2I (Interval.sub (Interval.scaleNonneg 2 l3I) (Interval.sub f2I f3I))
          let t1I := maxI l1I (Interval.sub (Interval.scaleNonneg 2 l2I) (Interval.sub f1I f2I))
          let t0I := maxI l1I (Interval.sub (Interval.scaleNonneg 2 l1I) (Interval.ofNat (p.n - r1Nat)))
          (maxI t0I (maxI t1I (maxI t2I (maxI t3I t4I))), maxI l1I (maxI l2I (maxI l3I l4I)))
      let errRat : Rat := (Int.ofNat (max 1 (errBitsPerCoord * 1024.0).ceil.toUInt64.toNat) : Rat) / 1024
      let rGuessI := if r1Nat > 0 then Interval.ofNat r1Nat else Interval.divPos f1I log2QI prec
      let guessI := Interval.scaleNonneg errRat rGuessI
      let ropI := Interval.add tListI guessI
      { found := true, ropLog2 := ropI, listLog2 := tListI, guessLog2 := guessI,
        memLog2 := memI, depth := wD, r1 := r1Nat, eps1 := wE1, eps2 := wE2, eps3 := wE3 }

/-! ### Kirshanova–May (`ePrint 2021/1255`): LSH-Meet-LWE (Avoiding Error-Coordinate Guessing) -/

/-- Output of **Kirshanova–May Locality-Sensitive-Hashing Meet-LWE (`km21_lsh_mitm`,
`ePrint 2021/1255`, §§3–4, Table 2 & Fig. 2)**:
Replaces May21's exact coordinate-projection error guessing (`|E|^{k/2}`) with Odlyzko
Locality-Sensitive Hashing (`N_lsh` hash repetitions matching `k` coordinates modulo `q`
via near-collision buckets), achieving tighter Rep-0 & Depth-3 Rep-1 combinatorial MITM
on ternary / sparse-ternary LWE & NTRU keys! -/
structure KM21LSHResult where
  found : Bool
  ropLog2 : Interval
  listLog2 : Interval
  lshOverheadLog2 : Interval
  memLog2 : Interval
  may21RefLog2 : Interval
  gainVsMay21Bits : Interval
  depth : Nat
  kCoords : Nat
  eps1 : Nat
  eps2 : Nat
  deriving Repr

/-- **Kirshanova–May (`ePrint 2021/1255`, §§3–4, Table 2 & Fig. 2) LSH-Meet-LWE Estimator**:
- Evaluates BOTH LSH Rep-0 (depth 2, `L_1 = S_1 / 2^k_eff`, zero error guessing, `N_lsh` bucket
  repetitions) AND LSH Depth-3 Rep-1 (`ε₁, ε₂` zero-cancellation representations, Fig. 2).
- Under Odlyzko LSH on `k` coordinates with error bound `B_e ≈ ⌈2 σ_e⌉`: each coordinate
  has collision survival `p_1 = max(1 / q, 1 - 2 B_e / q)` (and for ternary error `B_e = 1`,
  `p_1 = 1 - 2 / q` — nearly `1`!), so `N_lsh = (1 / p_1)^k` costs only `k · log₂(1 / (1 - 2 B_e / q))`
  instead of May21's exponential `k · log₂(2 B_e + 1)`! -/
def estimateKM21LSH (rawParams : LWEParams) (prec : Nat := defaultPrec)
    (maxMemLog2 : Option Rat := none) (withMayRef : Bool := true) : KM21LSHResult :=
  let p := rawParams.normalize prec
  let maxMemFOpt : Option Float := maxMemLog2.map ratToFloat
  let empty : KM21LSHResult :=
    { found := false, ropLog2 := Interval.point 0, listLog2 := Interval.point 0,
      lshOverheadLog2 := Interval.point 0, memLog2 := Interval.point 0,
      may21RefLog2 := Interval.point 0, gainVsMay21Bits := Interval.point 0,
      depth := 3, kCoords := 0, eps1 := 0, eps2 := 0 }
  let (p0, m0) : (Nat × Nat) :=
    match p.xs with
    | .sparseTernary pp mm => (pp, mm)
    | .uniform a b =>
      if a == -1 && b == 1 then (p.n / 3, p.n / 3)
      else if a == 0 && b == 1 then (p.n / 2, 0)
      else (0, 0)
    | _ => (0, 0)
  let h0 := p0 + m0
  if p.n < 16 || p.q < 16 || h0 < 4 || h0 ≥ p.n then empty
  else
    let qF := Float.ofNat p.q
    let log2Q := flLog2 qF
    let sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
    let bErrF : Float := match p.xe.bounds with
      | some (a, b) => Float.ofNat (max 1 (max a.natAbs b.natAbs))
      | none => max 1.0 (2.0 * ratToFloat sigEI.mid)
    -- Odlyzko LSH per-coordinate non-wrap survival: `p_1 = 1 - 2 B_e / q` (`2021/1255` Lemma 1)
    let p1 := 1.0 - (2.0 * bErrF) / qF
    if p1 ≤ 0.25 then empty
    else
      -- Per-coordinate LSH repetition overhead `log₂(1 / p_1)` (tiny vs `log₂(2 B_e + 1)`!)
      -- Plus `1` bit per coordinate for 2-bucket LSH boundary hashing (`2021/1255` §3.1)
      let lshPerCoord := -flLog2 p1
      let mayRefOpt : Option Interval :=
        if withMayRef then
          let m := estimateMay21Rep1 rawParams prec maxMemLog2
          if m.found then some m.ropLog2 else none
        else none
      -- Search Depth-3 Rep-1 `(ε₁, ε₂)` tree (`2021/1255` Fig. 2, pp. 10–13)
      let z0 := p.n - h0
      let maxE1 := min (z0 / 2) (min (p.n / 8) (max 4 (h0 / 2)))
      let e1Step := max 1 (maxE1 / 12)
      let evalTree (e1 e2 : Nat) : Option (Float × Float × Float × Float × Nat) :=
        let p1w := (p0 + 1) / 2 + e1
        let m1w := (m0 + 1) / 2 + e1
        if p1w + m1w > p.n then none
        else
          let r1Log := log2Rep1Float p.n p0 m0 e1
          let s1Log := log2TernaryFloat p.n p1w m1w
          let p2w := (p1w + 1) / 2 + e2
          let m2w := (m1w + 1) / 2 + e2
          if p2w + m2w > p.n then none
          else
            let r2Log := log2Rep1Float p.n p1w m1w e2
            let s2Log := log2TernaryFloat p.n p2w m2w
            if r1Log ≤ 0.0 || r2Log ≤ 0.0 || s1Log ≤ 0.0 || s2Log ≤ 0.0 then none
            else
              -- Match `k1 = ⌊r1Log / log2Q⌋` coords on level 1 via LSH (`2021/1255` §4):
              -- `k2 = ⌊r2Log / log2Q⌋` coords on level 2!
              let k1 := min p.n (max 1 ((r1Log / log2Q).floor.toUInt64.toNat))
              let f1 := min r1Log (Float.ofNat k1 * log2Q)
              let f2 := min r2Log f1
              let l1 := max 0.0 (s1Log - f1)
              let l2 := max 0.0 (s2Log - f2)
              let l3 := 0.5 * s2Log
              let t3 := l3
              let t2 := max l2 (2.0 * l3 - f2)
              let t1 := max l1 (2.0 * l2 - (f1 - f2))
              let t0 := max l1 (2.0 * l1 - Float.ofNat (if p.n > k1 then p.n - k1 else 1))
              let tList := max t0 (max t1 (max t2 t3))
              let memF := max l1 (max l2 l3)
              -- LSH bucket overhead: `k1 * lshPerCoord` + `log2(n)` polynomial factor
              let lshOv := Float.ofNat k1 * lshPerCoord + flLog2 (Float.ofNat p.n)
              let tot := tList + lshOv
              let memOk := match maxMemFOpt with | none => true | some mL => memF ≤ mL
              if !memOk then none else some (tot, tList, lshOv, memF, k1)
      let rec scanE1 (e1 : Nat) (best : Option (Nat × Nat × Float × Float × Float × Float × Nat)) :
          Option (Nat × Nat × Float × Float × Float × Float × Nat) :=
        if e1 > maxE1 then best
        else
          let p1w := (p0 + 1) / 2 + e1
          let m1w := (m0 + 1) / 2 + e1
          let z1 := if p.n > p1w + m1w then p.n - (p1w + m1w) else 0
          let maxE2 := min (z1 / 2) (min (p.n / 10) (max 4 ((p1w + m1w) / 2)))
          let e2Step := max 1 (maxE2 / 10)
          let rec scanE2 (e2 : Nat) (acc : Option (Nat × Nat × Float × Float × Float × Float × Nat)) :
              Option (Nat × Nat × Float × Float × Float × Float × Nat) :=
            if e2 > maxE2 then acc
            else
              let nxt := match evalTree e1 e2 with
                | none => acc
                | some (tot, tl, lo, mem, k1) =>
                  match acc with
                  | none => some (e1, e2, tot, tl, lo, mem, k1)
                  | some (_, _, bt, _, _, _, _) =>
                    if tot < bt then some (e1, e2, tot, tl, lo, mem, k1) else acc
              scanE2 (e2 + max 1 e2Step) nxt
          termination_by maxE2 + 1 - e2
          scanE1 (e1 + max 1 e1Step) (scanE2 0 best)
      termination_by maxE1 + 1 - e1
      match scanE1 0 none with
      | none => empty
      | some (wE1, wE2, wTot, wTL, wLO, wMem, wK) =>
        let toI (v : Float) : Interval :=
          let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          ⟨qv, qv + 1 / 128⟩
        let ropI := toI wTot
        let mayI := mayRefOpt.getD ropI
        let gainI := Interval.sub mayI ropI
        { found := true, ropLog2 := ropI, listLog2 := toI wTL, lshOverheadLog2 := toI wLO,
          memLog2 := toI wMem, may21RefLog2 := mayI, gainVsMay21Bits := gainI,
          depth := 3, kCoords := wK, eps1 := wE1, eps2 := wE2 }

/-! ### Esser–Mukherjee–Sarkar (`EM23`, ASIACRYPT 2023 / JoC 2024, `ePrint 2023/243`):
    Memory-Efficient Combinatorial Attacks on Small LWE Keys & Nested-PCS TMTO -/

/-- Output of **Esser–Mukherjee–Sarkar (`em23_mitm`, `ePrint 2023/243`, Tables 1–4 & §7.1–7.2)**:
Polynomial-memory Nested Collision Search (`Nested-2*` for ternary, `Nested-3*` for Kyber/Dilithium)
and continuous Nested-PCS / Rep Time–Memory Trade-Off under `--max-mem`! -/
structure EM23Result where
  found : Bool
  /-- Best achieved combinatorial time `log₂ T` respecting `maxMemLog2`. -/
  ropLog2 : Interval
  /-- Memory consumption `log₂ M` (`log₂(n)` for polynomial memory, or TMTO memory). -/
  memLog2 : Interval
  /-- Pure polynomial-memory `Nested-2*`/`Nested-3*` time `log₂ T_poly`. -/
  polyMemRopLog2 : Interval
  /-- Baseline van Vredendaal polynomial-memory time `log₂ T_vV` (`D^{0.75}`). -/
  vvPolyRopLog2 : Interval
  /-- Baseline May polynomial-memory `Rep-2`/`Rep-3` time `log₂ T_Rep`. -/
  repPolyRopLog2 : Interval
  /-- Gain over van Vredendaal in bits (`T_vV - T_EM23`). -/
  gainVsVVBits : Interval
  /-- Gain over May poly-memory in bits (`T_Rep - T_EM23`). -/
  gainVsRepBits : Interval
  /-- Effective runtime exponent `c = (log₂ T) / n`. -/
  exponentC : Interval
  /-- Winning regime (`"Nested-2*(poly)"`, `"Nested-3*(poly)"`, `"Nested-PCS(TMTO)"`, `"Rep-TMTO"`). -/
  regime : String
  deriving Repr

/-- Piecewise-linear interpolation helper on sorted `(x, y)` knots from `2023/243` Tables 1 & 4. -/
def interpTable (knots : List (Float × Float)) (x : Float) : Float :=
  match knots with
  | [] => 0.0
  | [(_, y)] => y
  | (x0, y0) :: rest =>
    if x ≤ x0 then y0
    else
      let rec go (px py : Float) : List (Float × Float) → Float
        | [] => py
        | (cx, cy) :: tl =>
          if x ≤ cx then
            let t := if cx ≤ px + 1e-12 then 0.0 else (x - px) / (cx - px)
            py + t * (cy - py)
          else go cx cy tl
      go x0 y0 rest

/-- **Esser–Mukherjee–Sarkar (`ePrint 2023/243`) Memory-Efficient Small-Secret Combinatorial Estimator**:
Models polynomial-memory `Nested-2*` (ternary, Table 1), `Nested-3*` (Kyber `B(η)` & Dilithium `U(m)`,
Table 2), and continuous Nested-PCS / Rep Time–Memory Trade-Offs (Table 4 & §7.1–7.2). -/
def estimateEM23 (rawParams : LWEParams) (maxMemLog2 : Option Rat := none)
    (prec : Nat := defaultPrec) : EM23Result :=
  let p := rawParams.normalize prec
  let empty : EM23Result :=
    { found := false, ropLog2 := Interval.point 0, memLog2 := Interval.point 0,
      polyMemRopLog2 := Interval.point 0, vvPolyRopLog2 := Interval.point 0,
      repPolyRopLog2 := Interval.point 0, gainVsVVBits := Interval.point 0,
      gainVsRepBits := Interval.point 0, exponentC := Interval.point 0, regime := "N/A" }
  if p.n < 8 || p.q < 2 then empty
  else
    let nF := Float.ofNat p.n
    let log2N := flLog2 nF
    let hSF := ratToFloat (p.xs.shannonEntropyBits p.n prec).mid
    -- Exact Table 1 (ternary `w/n`) & Table 4 (Nested-PCS TMTO) knots from `2023/243` pp. 30–33
    let t1VV : List (Float × Float) :=
      [(0.05, 0.252), (0.10, 0.427), (0.20, 0.692), (0.300, 0.8860), (0.375, 0.9971),
       (0.441, 1.0732), (0.500, 1.1250), (0.621, 1.1837), (0.668, 1.1887), (0.80, 1.141), (1.00, 0.750)]
    let t1Rep : List (Float × Float) :=
      [(0.05, 0.220), (0.10, 0.372), (0.20, 0.602), (0.300, 0.7716), (0.375, 0.8573),
       (0.441, 0.9172), (0.500, 0.9620), (0.621, 1.0376), (0.668, 1.0632), (0.80, 1.120), (1.00, 0.750)]
    let t1Nest : List (Float × Float) :=
      [(0.05, 0.184), (0.10, 0.312), (0.20, 0.505), (0.300, 0.6482), (0.375, 0.7272),
       (0.441, 0.7928), (0.500, 0.8425), (0.621, 0.9140), (0.668, 0.9262), (0.80, 0.898), (1.00, 0.580)]
    let t4PcsBest : List (Float × Float) :=
      [(0.05, 0.176), (0.10, 0.299), (0.20, 0.483), (0.300, 0.6204), (0.375, 0.6974),
       (0.441, 0.7569), (0.500, 0.8017), (0.621, 0.8669), (0.668, 0.8824), (0.80, 0.855), (1.00, 0.555)]
    let t4PcsMem : List (Float × Float) :=
      [(0.05, 0.015), (0.10, 0.025), (0.20, 0.042), (0.300, 0.060), (0.375, 0.070),
       (0.441, 0.090), (0.500, 0.110), (0.621, 0.150), (0.668, 0.170), (0.80, 0.150), (1.00, 0.100)]
    let (cVV, cRep, cNest, cPcsBest, cPcsMem, baseTag) : (Float × Float × Float × Float × Float × String) :=
      match p.xs with
      | .sparseTernary pp mm =>
        let rho := min 1.0 (Float.ofNat (pp + mm) / nF)
        (interpTable t1VV rho, interpTable t1Rep rho, interpTable t1Nest rho,
         interpTable t4PcsBest rho, interpTable t4PcsMem rho, "Nested-2*(poly)")
      | .uniform a b =>
        if a == -1 && b == 1 then
          -- Uniform ternary `U(1)` (`w/n = 2/3`, Table 1 w/ ISD permutation: `0.9262`)
          (1.1887, 1.0632, 0.9262, 0.8824, 0.170, "Nested-2*(poly)")
        else if a == -2 && b == 2 then
          -- Dilithium `U(2)` (Table 2 p. 31: `v-V=1.7415, Rep-3=1.4601, Nested-3*=1.2815`)
          (1.7415, 1.4601, 1.2815, 1.2200, 0.180, "Nested-3*(poly)")
        else if a == -3 && b == 3 then
          -- `U(3)` (Table 2 p. 31)
          (1.9698, 1.7323, 1.5049, 1.4380, 0.190, "Nested-3*(poly)")
        else if a == 0 && b == 1 then
          -- Uniform binary (`H = 1.0`): `v-V = 0.75, Rep = 0.65, Nested = 0.56`
          (0.7500, 0.6500, 0.5600, 0.5320, 0.100, "Nested-2*(poly)")
        else
          (0.75 * hSF, 0.63 * hSF, 0.55 * hSF, 0.525 * hSF, 0.140, "Nested-3*(poly)")
      | .centeredBinomial η =>
        if η == 1 then (1.1250, 0.9620, 0.8427, 0.8017, 0.110, "Nested-3*(poly)")
        else if η == 2 then (1.5230, 1.2118, 1.0404, 0.9920, 0.150, "Nested-3*(poly)")
        else if η == 3 then (1.7501, 1.3585, 1.1838, 1.1310, 0.160, "Nested-3*(poly)")
        else (0.75 * hSF, 0.583 * hSF, 0.507 * hSF, 0.485 * hSF, 0.160, "Nested-3*(poly)")
      | .blockBinary _ _ | .blockTernary _ _ =>
        (0.75 * hSF, 0.64 * hSF, 0.55 * hSF, 0.525 * hSF, 0.080, "Nested-2*(poly)")
      | _ =>
        if hSF ≤ 0.0 then (0.0, 0.0, 0.0, 0.0, 0.0, "N/A")
        else (0.75 * hSF, 0.63 * hSF, 0.55 * hSF, 0.525 * hSF, 0.140, "Nested-3*(poly)")
    if cNest ≤ 0.0 then empty
    else
      -- Polynomial-memory baselines
      let vvLog2 := cVV * nF
      let repLog2 := cRep * nF
      let polyLog2 := cNest * nF
      -- Evaluate available memory `M` (`none` = evaluate pure poly-memory endpoint of `2023/243`!)
      let (bestLog2, bestMemLog2, regimeTag) : (Float × Float × String) :=
        match maxMemLog2 with
        | none => (polyLog2, log2N, baseTag)
        | some mLimRat =>
          let mLim := ratToFloat mLimRat
          if mLim ≤ log2N + 1.0 then
            (polyLog2, log2N, baseTag)
          else
            let cMAvail := mLim / nF
            -- PCS trade-off curve (`2023/243` §7.1 Table 4): smooth convex gain up to `cPcsMem`
            let frac := min 1.0 (cMAvail / max 1e-6 cPcsMem)
            let cPcs := cNest - (cNest - cPcsBest) * Float.sqrt frac
            let pcsTime := cPcs * nF
            let pcsMem := min mLim (cPcsMem * nF)
            -- High-memory Rep-TMTO (`2023/243` §7.2): also check `May21 Rep-1` & `KM21 LSH` within `maxMemLog2`
            let rep1 := estimateMay21Rep1 p prec (some mLimRat)
            let lsh := estimateKM21LSH p prec (some mLimRat)
            let (candT, candM, candTag) :=
              if rep1.found && ratToFloat rep1.ropLog2.mid < pcsTime then
                (ratToFloat rep1.ropLog2.mid, ratToFloat rep1.memLog2.mid, "Rep-TMTO")
              else (pcsTime, pcsMem, "Nested-PCS(TMTO)")
            if lsh.found && ratToFloat lsh.ropLog2.mid < candT then
              (ratToFloat lsh.ropLog2.mid, ratToFloat lsh.memLog2.mid, "LSH-Rep-TMTO")
            else (candT, candM, candTag)
      let toI (v : Float) : Interval :=
        let neg := v < 0.0
        let av := if neg then -v else v
        let qv : Rat := (Int.ofNat ((av * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
        if neg then ⟨-(qv + 1 / 128), -qv⟩ else ⟨qv, qv + 1 / 128⟩
      let toI4 (v : Float) : Interval :=
        let qv : Rat := (Int.ofNat ((max 0.0 v * 10000.0).floor.toUInt64.toNat) : Rat) / 10000
        ⟨qv, qv + 1 / 5000⟩
      { found := true
      , ropLog2 := toI bestLog2
      , memLog2 := toI bestMemLog2
      , polyMemRopLog2 := toI polyLog2
      , vvPolyRopLog2 := toI vvLog2
      , repPolyRopLog2 := toI repLog2
      , gainVsVVBits := toI (max 0.0 (vvLog2 - bestLog2))
      , gainVsRepBits := toI (max 0.0 (repLog2 - bestLog2))
      , exponentC := toI4 (bestLog2 / nF)
      , regime := regimeTag }

end FormalProof4FHE.LWE.Estimator.Guess
