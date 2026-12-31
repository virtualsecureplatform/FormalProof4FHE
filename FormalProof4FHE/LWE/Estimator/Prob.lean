/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Parameters

@[expose] public section

/-!
# Combinatorial and Probabilistic Primitives for LWE Attack Estimation

Pure `Std`-only exact rational / interval implementations mirroring
`lattice-estimator/estimator/prob.py`:
- Hypergeometric `dropProb(n, h, k, fail)`
- Sparse secret `guessingSetAndHitProb(zeta, dist, hw)`
- Computational and decisional probability amplification (`amplifyLog2`, `amplifySigmaLog2`)
- Son-Cheon MITM Babai admissibility (`mitmBabaiProbLog2`)
- Wunderer Babai lifting probability (`babaiProbLog2`) via certified monotone quadrature
  of the regularized incomplete beta distribution.
-/

namespace FormalProof4FHE.LWE.Estimator

/-- Exact hypergeometric probability that `k` randomly chosen coordinates out of `n`
(containing `h` nonzeros total) contain exactly `fail` nonzero coordinates:
`C(n - h, k - fail) * C(h, fail) / C(n, k)`. -/
def dropProb (n h k fail : Nat) : Rat :=
  if k > n || h > n || fail > k || fail > h || k - fail > n - h then 0
  else
    let num : Nat := choose (n - h) (k - fail) * choose h fail
    let den : Nat := choose n k
    if den == 0 then 0 else (num : Rat) / (den : Rat)

/-- Exact guessing set size and hit probability for guessing `zeta` coordinates
with Hamming weight at most `hw`, matching `prob.guessing_set_and_hit_probability`. -/
def guessingSetAndHitProb (zeta n h base hw : Nat) : (Nat × Rat) :=
  if zeta == 0 then (1, 1)
  else
    let minHw := if zeta + h > n then zeta + h - n else 0
    let maxHw := min zeta h
    if hw < minHw || hw > maxHw then (0, 0)
    else
      let rec go (j : Nat) (szAcc : Nat) (pAcc : Rat) : (Nat × Rat) :=
        if j > hw then (szAcc, pAcc)
        else
          let termSz := choose zeta j * (base ^ j)
          let termP := dropProb n h zeta j
          go (j + 1) (szAcc + termSz) (pAcc + termP)
      termination_by hw + 1 - j
      go minHw 0 0

/-- Certified `log₂` of the number of repetitions needed to amplify success probability `p`
to `target` (both in `(0, 1)`):
- `majority = false` (computational): `⌈log(1 - target) / log(1 - p)⌉`
- `majority = true` (decisional): `⌈2 * log(2 - 2 * target) / log(1 - p²)⌉`.
Returns `none` if `p` can be `≤ 0`. -/
def amplifyLog2 (target : Rat) (p : Interval) (majority : Bool := false)
    (prec : Nat := defaultPrec) : Option Interval :=
  if p.hi ≤ 0 then none
  else if target < p.lo then some (Interval.point 0)
  else if p.lo ≤ 0 then none
  else if 1 ≤ p.hi then
    -- If `p` overlaps `1`, repetitions could be as small as 1; compute upper bound from `p.lo`.
    if !majority then
      let oneMinusT := Interval.point (1 - target)
      let oneMinusPLo := Interval.point (1 - p.lo)
      if oneMinusPLo.hi ≤ 0 then some (Interval.point 0)
      else
        let num := Interval.neg (Interval.log oneMinusT prec)
        let den := Interval.neg (Interval.log oneMinusPLo prec)
        if den.lo ≤ 0 then none
        else
          let reps := Interval.divPos num den prec
          let repsCeilHi := max 1 (reps.hi + 1)
          some ⟨0, max 0 (Interval.log2 (Interval.point repsCeilHi) prec).hi⟩
    else
      -- Decisional majority upper bound from `p.lo`: `2 * (-log(2 - 2*target)) / (-log(1 - p.lo^2))`
      let pLo2 : Rat := p.lo * p.lo
      if 1 ≤ pLo2 then some (Interval.point 0)
      else
        let num := Interval.scaleNonneg 2 (Interval.neg (Interval.logRat (2 - 2 * target) prec))
        let den : Interval :=
          if pLo2 < 1 / 1000 then
            ⟨pLo2, pLo2 / (1 - pLo2)⟩
          else
            Interval.neg (Interval.logRat (1 - pLo2) prec)
        if den.lo ≤ 0 then none
        else
          let reps := Interval.divPos num den prec
          let repsCeilHi := max 1 (reps.hi + 1)
          some ⟨0, max 0 (Interval.log2 (Interval.point repsCeilHi) prec).hi⟩
  else if !majority then
    -- Both `log(1 - target) < 0` and `log(1 - p) < 0`, so ratio is `(-log(1-target))/(-log(1-p))`.
    let num := Interval.neg (Interval.logRat (1 - target) prec)
    -- For very small `p` (`p.hi < 1/1000`), use `p ≤ -log(1-p) ≤ p / (1 - p)` to avoid cancellation!
    let den : Interval :=
      if p.hi < 1 / 1000 then
        ⟨p.lo, p.hi / (1 - p.hi)⟩
      else
        Interval.neg (Interval.log (Interval.sub (Interval.point 1) p) prec)
    if den.lo ≤ 0 then none
    else
      let reps := Interval.divPos num den prec
      let lo := max 1 reps.lo
      let hi := max 1 (reps.hi + 1)
      some (Interval.log2 ⟨lo, hi⟩ prec)
  else
    -- Decisional majority: `2 * (-log(2 - 2*target)) / (-log(1 - p^2))`
    let num := Interval.scaleNonneg 2 (Interval.neg (Interval.logRat (2 - 2 * target) prec))
    let p2 := Interval.mulRound p p prec
    let den : Interval :=
      if p2.hi < 1 / 1000 then
        ⟨p2.lo, p2.hi / (1 - p2.hi)⟩
      else if p2.hi ≥ 1 then
        ⟨(Interval.neg (Interval.logRat (1 - p2.lo) prec)).lo, 1000000⟩
      else
        Interval.neg (Interval.log (Interval.sub (Interval.point 1) p2) prec)
    if den.lo ≤ 0 then none
    else
      let reps := Interval.divPos num den prec
      let lo := max 1 reps.lo
      let hi := max 1 (reps.hi + 1)
      some (Interval.log2 ⟨lo, hi⟩ prec)

/-- Certified `log₂(M)` for distinguishing Gaussian noise of width parameter `σ` mod `q`
with target advantage `target`, matching `prob.amplify_sigma`:
`adv = exp(-π (σ/q)²)` and `M = amplify(target, adv, majority=true)`.
Note: for small `adv = exp(-x)`, `-log(1 - adv²) ≈ adv² = exp(-2x)`, so
`log₂(M) ≈ log₂(2 * (-log(2 - 2*target))) + 2 * x / ln 2` (completely overflow-free!). -/
def amplifySigmaLog2 (target : Rat) (sigma : Interval) (q : Nat)
    (prec : Nat := defaultPrec) : Option Interval :=
  let qI := Interval.ofNat q
  let ratio := Interval.divPos sigma qI prec
  if ratio.lo > 16 then none
  else
    let x := Interval.mulRound Interval.pi (Interval.mulRound ratio ratio prec) prec
    -- If `x.lo ≥ 10`, `adv = exp(-x) < 10^{-4}`, use exact log-space formula!
    if x.lo ≥ 10 then
      -- `adv^2 = exp(-2x) ≤ -log(1 - adv^2) ≤ exp(-2x) / (1 - exp(-2x))`
      let num := Interval.scaleNonneg 2 (Interval.neg (Interval.logRat (2 - 2 * target) prec))
      let log2Num := Interval.log2 num prec
      let twoXLog2E := Interval.divPos (Interval.scaleNonneg 2 x) Interval.ln2 prec
      let log2RatioLo := (Interval.sub (Interval.add log2Num twoXLog2E)
        (Interval.point (1 / 1000000))).lo
      let log2RatioHi := (Interval.add log2Num twoXLog2E).hi
      -- Account for `ceil` (+1 is negligible when `reps > 2^20`, add tiny `2^{-20}` safety)
      some ⟨max 0 log2RatioLo, max 0 (log2RatioHi + 1 / 1000000)⟩
    else
      let adv := Interval.exp (Interval.neg x) prec
      amplifyLog2 target adv true prec

/-- Single-pass adaptive certified `erf(x)` for `x ≥ 0` reusing precomputed `twoOverSqrtPi = 2 / √π`:
computes both the even (`nEven`, lower bound) and odd (`nEven + 1`, upper bound) alternating
Taylor partial sums in ONE loop, choosing the smallest even `nEven` strictly past the peak
`x^2 < nEven` (`6` for `x ≤ 0.5`, `10` for `x ≤ 1`, `16` for `x ≤ 1.8`, `24` for `x ≤ 2.5`,
`28` for `x ≤ 3`), and Mills-ratio bounds for `x > 3`. -/
def erfRatFast (x : Rat) (twoOverSqrtPi sqrtPi : Interval) (prec : Nat := defaultPrec) : Interval :=
  if x ≤ 0 then Interval.point 0
  else if x ≤ 3 then
    let nEven : Nat :=
      if x ≤ 1 / 2 then 6
      else if x ≤ 1 then 10
      else if x ≤ 9 / 5 then 16
      else if x ≤ 5 / 2 then 24
      else 28
    let x2 := x * x
    let rec go (k : Nat) (xpow : Rat) (kf : Nat) (acc : Rat) : (Rat × Rat) :=
      if k ≥ nEven then
        let nextTerm := xpow / (((kf * (2 * k + 1)) : Nat) : Rat)
        (acc, acc + nextTerm)
      else
        let term := xpow / (((kf * (2 * k + 1)) : Nat) : Rat)
        let nextAcc := if k % 2 == 0 then acc + term else acc - term
        go (k + 1) (xpow * x2) (kf * (k + 1)) nextAcc
    termination_by nEven - k
    let (sLo, sHi) := go 0 x 1 0
    let raw := Interval.mulRound twoOverSqrtPi ⟨sLo, sHi⟩ prec
    ⟨max 0 raw.lo, min 1 raw.hi⟩
  else
    let eNeg := Interval.expRat (-(x * x)) prec
    let erfcHi := Interval.divPos eNeg (Interval.mulRound (Interval.point x) sqrtPi prec) prec
    let erfcLo := Interval.divPos
      (Interval.mulRound (Interval.point (2 * x / (2 * x * x + 1))) eNeg prec) sqrtPi prec
    (⟨max 0 (1 - erfcHi.hi), min 1 (1 - erfcLo.lo)⟩ : Interval).roundOut prec

/-- Son-Cheon MITM Babai admissibility probability in `log₂` space,
given natural logs `logNorms[i] = log ‖b_i*‖` and error `stddev`:
`p = ∏_i (erf(x_i) - (1 - exp(-x_i²)) / (x_i √π))` where `x_i = ‖b_i*‖ / (√2 · σ)`.
Precomputes `sqrtPi` and `2 / √π` once, uses single-pass adaptive `erfRatFast`,
O(1) log-domain cutoffs (`log x ≥ 1.6` and `log x ≥ 25`), and early short-circuiting. -/
def mitmBabaiLog2 (logNorms : List Interval) (stddev : Interval)
    (prec : Nat := defaultPrec) : Option Interval :=
  let fastPrec := min prec 16
  let denom := Interval.mulRound (Interval.sqrtRat 2 fastPrec) stddev fastPrec
  if denom.lo ≤ 0 then none
  else
    let logDenom := Interval.log denom fastPrec
    let sqrtPi := Interval.sqrt Interval.pi fastPrec
    let twoOverSqrtPi := Interval.divPos (Interval.ofNat 2) sqrtPi fastPrec
    let tinyLoss : Rat := -(1 / ((2 ^ 34 : Nat) : Rat))
    let rec go (xs : List Interval) (acc : Interval) : Option Interval :=
      if acc.hi < -2000 then none
      else
        match xs with
        | [] => some acc
        | logR :: rest =>
          let logX := Interval.sub logR logDenom
          if logX.lo ≥ 25 then
            go rest ⟨acc.lo + tinyLoss, acc.hi⟩
          else if logX.hi < -20 then
            none
          else if logX.lo ≥ 16 / 10 then
            let x := Interval.exp logX fastPrec
            let subTerm := Interval.invPos (Interval.mulRound x sqrtPi fastPrec) fastPrec
            let term : Interval := ⟨max 0 (1 - subTerm.hi - 1 / ((2 ^ 36 : Nat) : Rat)), 1⟩
            if term.lo ≤ 0 then none
            else go rest ((Interval.add acc (Interval.log2 term fastPrec)).roundOut fastPrec)
          else
            let x := Interval.exp logX fastPrec
            if x.lo ≤ 0 then none
            else
              let xShort := x.roundOut (min fastPrec 6)
              let erfLo := (erfRatFast xShort.lo twoOverSqrtPi sqrtPi fastPrec).lo
              let erfHi := (erfRatFast xShort.hi twoOverSqrtPi sqrtPi fastPrec).hi
              let x2 := Interval.mulRound x x fastPrec
              let oneMinusExp := Interval.sub (Interval.point 1) (Interval.exp (Interval.neg x2) fastPrec)
              let corr := Interval.divPos oneMinusExp (Interval.mulRound x sqrtPi fastPrec) fastPrec
              let term : Interval := ⟨max 0 (erfLo - corr.hi), min 1 (erfHi - corr.lo)⟩
              if term.lo ≤ 0 then none
              else go rest ((Interval.add acc (Interval.log2 term fastPrec)).roundOut fastPrec)
    go logNorms.reverse (Interval.point 0)

/-- Helper: precomputed normalization factor `2 * Γ(k/2) / (√π * Γ((k-1)/2))` for `betaUpperTail` (`k ≥ 4`). -/
def betaTailNormFactor (k : Nat) (prec : Nat := defaultPrec) : Interval :=
  if k < 4 then Interval.point 1
  else
    let logNorm := Interval.sub
      (Interval.add (Interval.logRat 2 prec) (Interval.logGammaHalfPlusOne (k - 2) prec))
      (Interval.add (Interval.scaleNonneg (1 / 2) (Interval.log Interval.pi prec))
        (Interval.logGammaHalfPlusOne (k - 3) prec))
    Interval.exp logNorm prec

/-- Fast `betaUpperTail` given precomputed `normFactor = betaTailNormFactor k prec`. -/
def betaUpperTailFast (k : Nat) (normFactor : Interval) (u : Interval) (steps : Nat := 24)
    (prec : Nat := defaultPrec) : Interval :=
  if k ≤ 1 then Interval.point 1
  else if u.hi ≤ 0 then Interval.point 0
  else if 1 ≤ u.lo then Interval.point 1
  else if k == 2 then
    let su := Interval.sqrt ⟨max 0 u.lo, min 1 u.hi⟩ prec
    let lo := (Interval.divPos (Interval.scaleNonneg 2 su) Interval.pi prec).lo
    ⟨max 0 lo, 1⟩
  else if k == 3 then
    Interval.sqrt ⟨max 0 u.lo, min 1 u.hi⟩ prec
  else
    -- Fast certified tail shortcut: for `k ≥ 4`, `1 - I_u(1/2, (k-1)/2) = normFactor * ∫_{√u}^1 (1-s²)^{(k-3)/2} ds`.
    -- Since `(1 - s²) ≤ exp(-s²)` and `s ≥ √u`, the tail is at most `normFactor * exp(-u * (k - 3) / 2)`.
    let exponentLo : Rat := u.lo * ((k - 3 : Nat) : Rat) / 2
    if exponentLo ≥ 36 then
      let tailHi := (Interval.mulRound normFactor (Interval.expRat (-exponentLo) prec) prec).hi
      ⟨max 0 (1 - tailHi), 1⟩
    else
      let evalF (s : Rat) : Interval :=
        if 1 ≤ s then Interval.point 0
        else
          let base := Interval.point (1 - s * s)
          if k % 2 == 1 then
            Interval.powNatNonneg base ((k - 3) / 2) prec
          else
            let sq := Interval.sqrt base prec
            Interval.mulRound (Interval.powNatNonneg base ((k - 4) / 2) prec) sq prec
      let integralBound (a : Rat) : Interval :=
        if a ≤ 0 then Interval.point 0
        else
          let aClamped := min 1 a
          let h := aClamped / (steps : Rat)
          let rec go (i : Nat) (loAcc hiAcc : Rat) : Interval :=
            if i ≥ steps then
              ⟨loAcc * h, hiAcc * h⟩
            else
              let fLeft := evalF ((i : Rat) * h)
              let fRight := evalF (((i + 1 : Nat) : Rat) * h)
              go (i + 1) (loAcc + fRight.lo) (hiAcc + fLeft.hi)
          termination_by steps - i
          go 0 0 0
      let su := Interval.sqrt ⟨max 0 u.lo, min 1 u.hi⟩ prec
      let intLo := (integralBound su.lo).lo
      let intHi := (integralBound su.hi).hi
      let res := Interval.mulRound normFactor ⟨intLo, intHi⟩ prec
      ⟨max 0 res.lo, min 1 res.hi⟩

/-- Regularized upper incomplete beta `1 - I_{1 - u}((k - 1)/2, 1/2) = I_u(1/2, (k - 1)/2)`. -/
def betaUpperTail (k : Nat) (u : Interval) (steps : Nat := 32)
    (prec : Nat := defaultPrec) : Interval :=
  betaUpperTailFast k (betaTailNormFactor k prec) u steps prec

/-- Fast `O(1)` Robbins-Stirling enclosure of `betaTailNormFactor k = 2 Γ(k/2) / (√π Γ((k-1)/2))`
for `k ≥ 64`, avoiding `O(k)` factorial loops on FHE dimensions `k = 8192..32768`. -/
def betaTailNormFactorFast (k : Nat) (prec : Nat := defaultPrec) : Interval :=
  if k < 64 then betaTailNormFactor k prec
  else
    let logGammaStirling (d : Nat) : Interval :=
      let xQ : Rat := (d : Rat) / 2
      let logX := Interval.logRat xQ prec
      let logTwoPi := Interval.scaleNonneg 2 (Interval.log Interval.sqrtTwoPi prec)
      let base := Interval.add
        (Interval.sub (Interval.scaleNonneg (xQ + 1 / 2) logX) (Interval.point xQ))
        (Interval.scaleNonneg (1 / 2) logTwoPi)
      Interval.add base ⟨1 / (6 * (d : Rat) + 1), 1 / (6 * (d : Rat))⟩
    let logNorm := Interval.sub
      (Interval.add (Interval.logRat 2 prec) (logGammaStirling (k - 2)))
      (Interval.add (Interval.scaleNonneg (1 / 2) (Interval.log Interval.pi prec))
        (logGammaStirling (k - 3)))
    Interval.exp logNorm prec

/-- Fast certified `I_u(1/2, (k-1)/2)` using:
1. Exact O(1) Gaussian-envelope bounds for `k ≥ 16` and `u.hi ≤ 1 / 4` (using the exact
   elementary inequalities `exp(-s² / (1 - u)) ≤ 1 - s² ≤ exp(-s²)` on `[0, √u]`, which gives
   `0.001`-bit tight bounds in O(1) time with ZERO integration loop!), and
2. Single-pass monotone Riemann sum on `[0, √u.lo]` + `(√u.hi - √u.lo) · f(√u.lo)` otherwise. -/
def betaUpperTailOnePass (k : Nat) (normFactor : Interval) (u : Interval) (steps : Nat)
    (prec : Nat := 16) : Interval :=
  if k ≤ 1 then Interval.point 1
  else if u.hi ≤ 0 then Interval.point 0
  else if 1 ≤ u.lo then Interval.point 1
  else if k == 2 then
    let su := Interval.sqrt ⟨max 0 u.lo, min 1 u.hi⟩ prec
    let lo := (Interval.divPos (Interval.scaleNonneg 2 su) Interval.pi prec).lo
    ⟨max 0 lo, 1⟩
  else if k == 3 then
    Interval.sqrt ⟨max 0 u.lo, min 1 u.hi⟩ prec
  else
    let exponentLo : Rat := u.lo * ((k - 3 : Nat) : Rat) / 2
    if exponentLo ≥ 36 then
      let tailHi := (Interval.mulRound normFactor (Interval.expRat (-exponentLo) prec) prec).hi
      ⟨max 0 (1 - tailHi), 1⟩
    else if k ≥ 16 && u.hi ≤ 1 / 4 && u.lo > 0 then
      -- Exact certified Gaussian envelope:
      -- `normFactor * (√π / 2) * √((1 - u) / m) * erf(√(m u / (1 - u))) ≤ I_u ≤ normFactor * (√π / 2) / √m * erf(√(m u))`
      let mQ : Rat := ((k - 3 : Nat) : Rat) / 2
      let sqrtPi := Interval.sqrt Interval.pi prec
      let twoOverSqrtPi := Interval.divPos (Interval.ofNat 2) sqrtPi prec
      let halfSqrtPi := Interval.scaleNonneg (1 / 2) sqrtPi
      let nfScaled := Interval.mulRound normFactor halfSqrtPi prec
      let sqrtM := Interval.sqrtRat mQ prec
      let oneMinusUHi : Rat := 1 - u.hi
      let argLo := Interval.sqrt (Interval.point (mQ * u.lo / oneMinusUHi)) prec
      let argHi := Interval.sqrt (Interval.point (mQ * u.hi)) prec
      let erfLo := (erfRatFast (argLo.lo) twoOverSqrtPi sqrtPi prec).lo
      let erfHi := (erfRatFast (argHi.hi) twoOverSqrtPi sqrtPi prec).hi
      let scaleLo := Interval.divPos (Interval.mulRound nfScaled (Interval.sqrtRat oneMinusUHi prec) prec) sqrtM prec
      let scaleHi := Interval.divPos nfScaled sqrtM prec
      let loVal := max 0 (scaleLo.lo * erfLo)
      let hiVal := min 1 (scaleHi.hi * erfHi)
      (⟨loVal, max loVal hiVal⟩ : Interval).roundOut prec
    else
      let evalF (s : Rat) : Interval :=
        if 1 ≤ s then Interval.point 0
        else
          let base := Interval.point (1 - s * s)
          if k % 2 == 1 then
            Interval.powNatNonneg base ((k - 3) / 2) prec
          else
            let sq := Interval.sqrt base prec
            Interval.mulRound (Interval.powNatNonneg base ((k - 4) / 2) prec) sq prec
      let su := (Interval.sqrt ⟨max 0 u.lo, min 1 u.hi⟩ prec).roundOut prec
      let a := min 1 su.lo
      let b := min 1 su.hi
      if a ≤ 0 then
        let res := Interval.mulRound normFactor ⟨0, b⟩ prec
        ⟨0, min 1 res.hi⟩
      else
        let h := a / (steps : Rat)
        let rec go (i : Nat) (fPrev : Interval) (loAcc hiAcc : Rat) : (Rat × Rat × Interval) :=
          if i ≥ steps then (loAcc * h, hiAcc * h, fPrev)
          else
            let fNext := evalF (((i + 1 : Nat) : Rat) * h)
            go (i + 1) fNext (loAcc + fNext.lo) (hiAcc + fPrev.hi)
        termination_by steps - i
        let (intLo, intHiBase, fEnd) := go 0 (Interval.point 1) 0 0
        let intHi := intHiBase + (b - a) * fEnd.hi
        let res := Interval.mulRound normFactor ⟨intLo, intHi⟩ prec
        ⟨max 0 res.lo, min 1 res.hi⟩

/-- Wunderer's Babai lifting probability in `log₂` space, given `logNorms[i] = log ‖b_i*‖`,
target norm `norm = √k · σ_e`. Precomputes `normFactor`, `logTwoNorm`, and the
`u · (k - 3) / 2 ≥ 36` exponential tail threshold once, using single-pass `betaUpperTailOnePass`
for fast evaluation even on FHE dimensions (`k = 64..32768`). -/
def babaiProbLog2 (logNorms : List Interval) (norm : Interval)
    (prec : Nat := defaultPrec) : Option Interval :=
  let k := logNorms.length
  if k ≤ 1 then some (Interval.point 0)
  else
    let fastPrec := min prec 20
    let twoNorm := Interval.scaleNonneg 2 norm
    let logTwoNorm := Interval.log twoNorm fastPrec
    let normFactor := betaTailNormFactorFast k fastPrec
    let fastThresh : Rat :=
      if k ≥ 4 then (Interval.logRat (72 / ((k - 3 : Nat) : Rat)) fastPrec).hi else 0
    let steps := if k > 128 then 12 else 16
    let rec go (xs : List Interval) (acc : Interval) : Option Interval :=
      if acc.hi < -2000 then none
      else
        match xs with
        | [] => some acc
        | logR :: rest =>
          let logRatio := Interval.scaleNonneg 2 (Interval.sub logR logTwoNorm)
          if logRatio.lo ≥ 0 then
            go rest acc
          else if k ≥ 4 && logRatio.lo ≥ fastThresh then
            go rest acc
          else if logRatio.hi < -120 then
            none
          else
            let u := Interval.exp logRatio fastPrec
            let p := betaUpperTailOnePass k normFactor u steps fastPrec
            if p.lo ≤ 0 then none
            else go rest ((Interval.add acc (Interval.log2 p fastPrec)).roundOut fastPrec)
    -- Scan smallest norms first so invalid `(beta, zeta)` abort in O(1) iterations!
    go logNorms.reverse (Interval.point 0)

end FormalProof4FHE.LWE.Estimator
