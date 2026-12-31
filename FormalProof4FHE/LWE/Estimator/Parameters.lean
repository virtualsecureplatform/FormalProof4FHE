/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Interval

@[expose] public section

/-!
# LWE Parameters, Noise Distributions, and Standard Schemes

Pure `Std`-only exact representation of `NoiseDistribution`, `LWEParameters`,
parameter normalization, sample amplification, modulus switching, and standard
cryptographic parameter sets matching `lattice-estimator/estimator/nd.py`,
`lwe_parameters.py`, and `schemes.py`.
-/

namespace FormalProof4FHE.LWE.Estimator

/-- Exact binomial coefficient `C(n, k)`. -/
def choose (n k : Nat) : Nat :=
  if k > n then 0
  else
    let k' := min k (n - k)
    let rec go (i acc : Nat) : Nat :=
      if i ≥ k' then acc
      else go (i + 1) (acc * (n - i) / (i + 1))
    termination_by k' - i
    go 0 1

/-- Supported LWE secret and error distributions, mirroring `estimator.nd`. -/
inductive NoiseDist where
  /-- Discrete Gaussian with standard deviation `stddev` and mean `mean`. -/
  | discreteGaussian (stddev : Rat) (mean : Rat := 0)
  /-- Discrete Gaussian specified via `alpha * q / √(2π)` (Regev parameter `alpha`). -/
  | discreteGaussianAlpha (alpha : Rat) (q : Nat) (mean : Rat := 0)
  /-- Centered binomial `∑_{i=1}^η (a_i - b_i)` with variance `η / 2`. -/
  | centeredBinomial (eta : Nat)
  /-- Uniform integer in `[a, b]` inclusive (`a ≤ b`). -/
  | uniform (a b : Int)
  /-- TUniform on `[-2^b, 2^b]` with endpoints half-weighted. -/
  | tUniform (b : Nat)
  /-- Fixed-weight sparse ternary with `p` entries `+1`, `m` entries `-1`, rest `0`. -/
  | sparseTernary (p m : Nat)
  /-- Fixed-weight sparse centered binomial with `hw` nonzero entries in `[-eta, eta] \ {0}`. -/
  | sparseBinomial (eta hw : Nat)
  /-- Block-binary FHE secret: `numBlocks` disjoint blocks of length `blockLen`,
  each containing exactly one `1` and `blockLen - 1` zeros (search space `blockLen^{numBlocks}`). -/
  | blockBinary (numBlocks blockLen : Nat)
  /-- Block-ternary FHE secret: `numBlocks` disjoint blocks of length `blockLen`,
  each containing exactly one `±1` and `blockLen - 1` zeros (search space `(2 · blockLen)^{numBlocks}`). -/
  | blockTernary (numBlocks blockLen : Nat)
  deriving Repr, BEq, DecidableEq

namespace NoiseDist

/-- Uniform modulo `q` in balanced representation `[-⌊q/2⌋, -⌊q/2⌋ + q - 1]`. -/
def uniformMod (q : Nat) : NoiseDist :=
  let a : Int := -((q / 2 : Nat) : Int)
  let b : Int := a + (q : Int) - 1
  .uniform a b

/-- Uniform binary `{0, 1}`. -/
def binary : NoiseDist := .uniform 0 1

/-- Uniform ternary `{-1, 0, 1}`. -/
def ternary : NoiseDist := .uniform (-1) 1

/-- Sparse binary with exactly `hw` entries equal to `1`. -/
def sparseBinary (hw : Nat) : NoiseDist := .sparseTernary hw 0

/-- Exact rational mean for a vector of length `n`. -/
def mean (d : NoiseDist) (n : Nat) : Rat :=
  match d with
  | .discreteGaussian _ μ => μ
  | .discreteGaussianAlpha _ _ μ => μ
  | .centeredBinomial _ => 0
  | .uniform a b => ((a + b : Int) : Rat) / 2
  | .tUniform _ => 0
  | .sparseTernary p m => if n == 0 then 0 else (((p : Int) - (m : Int)) : Rat) / (n : Rat)
  | .sparseBinomial _ _ => 0
  | .blockBinary numBlocks _ => if n == 0 then 0 else (numBlocks : Rat) / (n : Rat)
  | .blockTernary _ _ => 0

/-- Certified enclosure of the per-coordinate variance `σ²` for dimension `n`. -/
def varianceInterval (d : NoiseDist) (n : Nat) (prec : Nat := defaultPrec) : Interval :=
  match d with
  | .discreteGaussian s _ => Interval.point (s * s)
  | .discreteGaussianAlpha α q _ =>
    -- `σ = α * q / √(2π)`, so `σ² = (α * q)² / (2π)`.
    let num := (α * (q : Rat)) * (α * (q : Rat))
    Interval.divPos (Interval.point num) (Interval.mulRound (Interval.ofNat 2) Interval.pi prec) prec
  | .centeredBinomial η => Interval.point ((η : Rat) / 2)
  | .uniform a b =>
    if b < a then Interval.point 0
    else
      let len : Int := b - a + 1
      Interval.point (((len * len - 1 : Int) : Rat) / 12)
  | .tUniform b =>
    Interval.point ((((2 ^ (2 * b + 1) + 1 : Nat) : Rat)) / 6)
  | .sparseTernary p m =>
    if n == 0 then Interval.point 0
    else
      let dens : Rat := ((p + m : Nat) : Rat) / (n : Rat)
      let μ : Rat := (((p : Int) - (m : Int)) : Rat) / (n : Rat)
      Interval.point (dens - μ * μ)
  | .sparseBinomial η hw =>
    if n == 0 then Interval.point 0
    else
      let p0 : Rat := (choose (2 * η) η : Rat) / ((2 ^ (2 * η) : Nat) : Rat)
      let dens : Rat := (hw : Rat) / (n : Rat)
      Interval.point (dens * (η : Rat) / (2 * (1 - p0)))
  | .blockBinary numBlocks _ =>
    if n == 0 then Interval.point 0
    else
      let dens : Rat := (numBlocks : Rat) / (n : Rat)
      Interval.point (dens * (1 - dens))
  | .blockTernary numBlocks _ =>
    if n == 0 then Interval.point 0
    else Interval.point ((numBlocks : Rat) / (n : Rat))

/-- Certified enclosure of the per-coordinate standard deviation `σ`. -/
def stddevInterval (d : NoiseDist) (n : Nat) (prec : Nat := defaultPrec) : Interval :=
  Interval.sqrt (varianceInterval d n prec) prec

/-- Whether the distribution has finite support bounds `(a, b)`. -/
def bounds (d : NoiseDist) : Option (Int × Int) :=
  match d with
  | .discreteGaussian _ _ => none
  | .discreteGaussianAlpha _ _ _ => none
  | .centeredBinomial η => some (-(η : Int), (η : Int))
  | .uniform a b => some (a, b)
  | .tUniform b =>
    let lim : Int := (2 ^ b : Nat)
    some (-lim, lim)
  | .sparseTernary p m => some (if m == 0 then 0 else -1, if p == 0 then 0 else 1)
  | .sparseBinomial η _ => some (-(η : Int), (η : Int))
  | .blockBinary _ _ => some (0, 1)
  | .blockTernary _ _ => some (-1, 1)

def isBounded (d : NoiseDist) : Bool := d.bounds.isSome

def isGaussianLike : NoiseDist → Bool
  | .discreteGaussian _ _ => true
  | .discreteGaussianAlpha _ _ _ => true
  | .centeredBinomial _ => true
  | _ => false

/-- Certified lower bound on the per-coordinate min-entropy `H_∞(X) = -log₂(max_x Pr[X = x])`
in bits across ALL 9 `NoiseDist` constructors (with zero unsound `1`-bit fallback on sparse or
narrow distributions!):
- `uniform a b` (`a ≤ b`): `log₂(b - a + 1)` (`1.0` binary, `1.584` ternary, `2.321` `U[-2,2]`)
- `centeredBinomial η` (`η ≥ 1`): `-log₂(C(2η, η) / 4^η)` (`1.415` `cb:2`, `1.678` `cb:3`)
- `tUniform b`: `b + 1` (since peak mass is `2^{-(b+1)}`)
- `sparseTernary p m`: `-log₂(max(p, m, n - (p + m)) / n)`
- `sparseBinomial η hw`: `-log₂(max(n - hw, hw / 2) / n)`
- `blockBinary numBlocks blockLen`: `-log₂(max(numBlocks / n, 1 - numBlocks / n))`
- `blockTernary numBlocks blockLen`: `-log₂(max(1 - numBlocks / n, numBlocks / (2n)))`
- `discreteGaussian` / `discreteGaussianAlpha`: `max(0, log₂(√(2π) σ))` (via Poisson summation
  `ρ_σ(ℤ) ≥ max(1, √(2π) σ)` ⇒ `max_x D_{ℤ,σ}(x) ≤ min(1, 1 / (√(2π) σ))`). -/
def minEntropyBits (d : NoiseDist) (n : Nat) (prec : Nat := defaultPrec) : Rat :=
  match d with
  | .uniform a b =>
    if b < a then 0
    else
      let sz := (b - a + 1).toNat
      if sz ≤ 1 then 0
      else max 0 (Interval.log2 (Interval.ofNat sz) prec).lo
  | .centeredBinomial η =>
    if η == 0 then 0
    else
      let invPeak : Rat := ((4 ^ η : Nat) : Rat) / ((choose (2 * η) η : Nat) : Rat)
      max 0 (Interval.log2 (Interval.point invPeak) prec).lo
  | .tUniform b => ((b + 1 : Nat) : Rat)
  | .sparseTernary p m =>
    if n == 0 || p + m > n then 0
    else
      let maxCnt : Nat := max p (max m (n - (p + m)))
      let pMax : Rat := (maxCnt : Rat) / (n : Rat)
      if pMax ≤ 0 || pMax ≥ 1 then 0
      else max 0 (Interval.log2 (Interval.point (1 / pMax)) prec).lo
  | .sparseBinomial η hw =>
    if n == 0 || η == 0 || hw == 0 || hw > n then 0
    else
      let pMax : Rat := max (((n - hw : Nat) : Rat) / (n : Rat)) (((hw : Rat) / 2) / (n : Rat))
      if pMax ≤ 0 || pMax ≥ 1 then 0
      else max 0 (Interval.log2 (Interval.point (1 / pMax)) prec).lo
  | .blockBinary numBlocks blockLen =>
    if n == 0 || numBlocks == 0 || blockLen ≤ 1 then 0
    else
      let pOne : Rat := min 1 ((numBlocks : Rat) / (n : Rat))
      let pMax : Rat := max pOne (1 - pOne)
      if pMax ≤ 0 || pMax ≥ 1 then 0
      else max 0 (Interval.log2 (Interval.point (1 / pMax)) prec).lo
  | .blockTernary numBlocks blockLen =>
    if n == 0 || numBlocks == 0 || blockLen == 0 then 0
    else
      let pNz : Rat := min 1 ((numBlocks : Rat) / (n : Rat))
      let pMax : Rat := max (1 - pNz) (pNz / 2)
      if pMax ≤ 0 || pMax ≥ 1 then 0
      else max 0 (Interval.log2 (Interval.point (1 / pMax)) prec).lo
  | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
    let σ := stddevInterval d n prec
    let prod := Interval.mulRound Interval.sqrtTwoPi σ prec
    if prod.lo ≤ 1 then 0
    else max 0 (Interval.log2 prod prec).lo

/-- Certified outward-rounded interval enclosure of the exact Shannon entropy
`H(Bin_η) = -∑_{i=0}^{2η} (C(2η, i) / 4^η) log₂(C(2η, i) / 4^η)` in bits. -/
def centeredBinomialEntropyInterval (η : Nat) (prec : Nat := defaultPrec) : Interval :=
  if η == 0 then Interval.point 0
  else
    let denom : Rat := ((4 ^ η : Nat) : Rat)
    let rec go (i : Nat) (acc : Interval) : Interval :=
      if i > 2 * η then acc
      else
        let p : Rat := (choose (2 * η) i : Rat) / denom
        let next :=
          if p ≤ 0 then acc
          else
            let term := Interval.scaleNonneg p (Interval.neg (Interval.log2 (Interval.point p) prec))
            (Interval.add acc term).roundOut prec
        go (i + 1) next
    termination_by 2 * η + 1 - i
    go 0 (Interval.point 0)

/-- Certified lower/upper enclosure of per-coordinate **Shannon entropy** `H(X) = -∑ p(x) log₂ p(x)`
in bits, used by the Batch-CVP Randomized Slicer hybrid attack (`ePrint 2023/1892` +
`ePrint 2025/1910` ASIACRYPT 2025, where `H(B(3)) = 2.333 < 2.807 = log₂ 7`!). -/
def shannonEntropyBits (d : NoiseDist) (n : Nat) (prec : Nat := defaultPrec) : Interval :=
  let binaryEntropy (p : Rat) : Interval :=
    if p ≤ 0 || p ≥ 1 then Interval.point 0
    else
      let t1 := Interval.scaleNonneg p (Interval.neg (Interval.log2 (Interval.point p) prec))
      let t2 := Interval.scaleNonneg (1 - p) (Interval.neg (Interval.log2 (Interval.point (1 - p)) prec))
      Interval.add t1 t2
  match d with
  | .uniform a b =>
    if b < a then Interval.point 0
    else
      let sz := (b - a + 1).toNat
      if sz ≤ 1 then Interval.point 0
      else Interval.log2 (Interval.ofNat sz) prec
  | .centeredBinomial η =>
    centeredBinomialEntropyInterval η prec
  | .sparseTernary p m =>
    if n == 0 || p + m > n then Interval.point 0
    else
      let pPlus : Rat := (p : Rat) / (n : Rat)
      let pMinus : Rat := (m : Rat) / (n : Rat)
      let pZero : Rat := max 0 (1 - pPlus - pMinus)
      let term (pr : Rat) : Interval :=
        if pr ≤ 0 || pr ≥ 1 then Interval.point 0
        else Interval.scaleNonneg pr (Interval.neg (Interval.log2 (Interval.point pr) prec))
      Interval.add (term pPlus) (Interval.add (term pMinus) (term pZero))
  | .blockBinary numBlocks blockLen =>
    if n == 0 || numBlocks == 0 || blockLen ≤ 1 || numBlocks * blockLen != n then Interval.point 0
    else
      -- Exact entropy per coordinate of block-binary: `log₂(blockLen) / blockLen`!
      Interval.divPos (Interval.log2 (Interval.ofNat blockLen) prec) (Interval.ofNat blockLen) prec
  | .blockTernary numBlocks blockLen =>
    if n == 0 || numBlocks == 0 || blockLen == 0 || numBlocks * blockLen != n then Interval.point 0
    else
      Interval.divPos (Interval.log2 (Interval.ofNat (2 * blockLen)) prec) (Interval.ofNat blockLen) prec
  | .tUniform b =>
    -- `TUniform(b)` has `2^{b+1} - 1` interior points of weight `2^{-(b+1)}` and 2 endpoints of weight `2^{-(b+2)}`:
    -- exact Shannon entropy `H = (b + 1) + 2^{-(b+1)}` bits!
    let extra : Rat := 1 / ((2 ^ (b + 1) : Nat) : Rat)
    Interval.point (((b + 1 : Nat) : Rat) + extra)
  | .sparseBinomial η hw =>
    if n == 0 || η == 0 || hw == 0 || hw > n then Interval.point 0
    else
      let w : Rat := min 1 ((hw : Rat) / (n : Rat))
      let hb := binaryEntropy w
      -- Exact chain-rule conditional Shannon entropy:
      -- `H(Bin_η | Bin_η ≠ 0) = (H(Bin_η) - h₂(p₀)) / (1 - p₀)` where `p₀ = C(2η, η) / 4^η`!
      let p0 : Rat := ((choose (2 * η) η : Nat) : Rat) / ((4 ^ η : Nat) : Rat)
      if p0 ≤ 0 || p0 ≥ 1 then hb
      else
        let hBin := centeredBinomialEntropyInterval η prec
        let hCond := Interval.divPos (Interval.sub hBin (binaryEntropy p0)) (Interval.point (1 - p0)) prec
        Interval.add hb (Interval.scaleNonneg w ⟨max 0 hCond.lo, max 0 hCond.hi⟩)
  | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
    -- Differential / discrete Gaussian entropy `0.5 * log₂(2 π e σ²)`
    let varI := varianceInterval d n prec
    if varI.lo ≤ 0 then Interval.point 0
    else
      let prod := Interval.mulRound Interval.twoPiE varI prec
      if prod.lo ≤ 1 then Interval.point 0
      else Interval.scaleNonneg (1 / 2) (Interval.log2 prod prec)

/-- **Certified Discrete Shannon Entropy Lower Bound Across All 9 `NoiseDist` Constructors**:
Returns a non-negative rational lower bound guaranteed to be `≤ H(d)` over `ℤ`:
- For all discrete bounded/sparse constructors (`uniform`, `centeredBinomial`, `tUniform`,
  `sparseTernary`, `sparseBinomial`, `blockBinary`, `blockTernary`), uses the certified
  outward-rounded lower endpoint `max (d.minEntropyBits n prec) (d.shannonEntropyBits n prec).lo`.
- For `discreteGaussian` / `discreteGaussianAlpha`, uses the unconditional discrete lower bound
  `d.minEntropyBits n prec ≤ H_∞(D_{ℤ, σ}) ≤ H(D_{ℤ, σ})` (valid for ALL `σ > 0` without relying
  on continuous differential entropy at small `σ`!). -/
def certifiedShannonLowerBits (d : NoiseDist) (n : Nat) (prec : Nat := defaultPrec) : Rat :=
  match d with
  | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
    max 0 (d.minEntropyBits n prec)
  | _ =>
    max (max 0 (d.minEntropyBits n prec)) (d.shannonEntropyBits n prec).lo

/-- Negated distribution `-X` across all 9 `NoiseDist` constructors. -/
def neg : NoiseDist → NoiseDist
  | .discreteGaussian s μ => .discreteGaussian s (-μ)
  | .discreteGaussianAlpha α q μ => .discreteGaussianAlpha α q (-μ)
  | .centeredBinomial η => .centeredBinomial η
  | .uniform a b => .uniform (-b) (-a)
  | .tUniform b => .tUniform b
  | .sparseTernary p m => .sparseTernary m p
  | .sparseBinomial η hw => .sparseBinomial η hw
  | .blockBinary k b => .blockBinary k b
  | .blockTernary k b => .blockTernary k b

/-- One greedy falling-factorial step picking the largest remaining count among `(remP, remM, remZ)`. -/
def sparseTernaryGreedyNext (remP remM remZ : Nat) : (Nat × Nat × Nat × Nat) :=
  if remP ≥ remM && remP ≥ remZ then (remP, remP - 1, remM, remZ)
  else if remM ≥ remZ then (remM, remP, remM - 1, remZ)
  else (remZ, remP, remM, remZ - 1)

/-- `O(n)` outward-rounded dyadic accumulator computing `min_{1 ≤ r ≤ n} (H_∞(S_{1..r}) / r)`
for without-replacement `sparseTernary p m` on `n` coordinates. -/
def sparseTernaryJointMinLoop (prec : Nat) :
    Nat → Nat → Nat → Nat → Nat → Rat → Rat → Rat
  | 0, _, _, _, _, _, curMin => curMin
  | fuel + 1, r, remP, remM, remZ, accLo, curMin =>
    let remN := remP + remM + remZ
    let (best, nextP, nextM, nextZ) := sparseTernaryGreedyNext remP remM remZ
    let stepLo : Rat :=
      if best == 0 || best ≥ remN then 0
      else max 0 (Interval.log2 (Interval.point ((remN : Rat) / (best : Rat))) prec).lo
    let accLo' : Rat := max 0 (Interval.floorDyadic prec (accLo + stepLo))
    let slope : Rat := accLo' / ((r + 1 : Nat) : Rat)
    let nextMin : Rat := if r == 0 then slope else min curMin slope
    sparseTernaryJointMinLoop prec fuel (r + 1) nextP nextM nextZ accLo' nextMin

/-- `O(n)` outward-rounded dyadic accumulator computing `min_{1 ≤ r ≤ n} (H_∞(S_{1..r}) / r)`
for without-replacement `sparseBinomial η hw` on `n` coordinates. -/
def sparseBinomialJointMinLoop (prec : Nat) (pNzPeak : Rat) :
    Nat → Nat → Nat → Nat → Rat → Rat → Rat
  | 0, _, _, _, _, curMin => curMin
  | fuel + 1, r, remZ, remHw, accLo, curMin =>
    let remN : Rat := ((remZ + remHw : Nat) : Rat)
    let candZ : Rat := (remZ : Rat)
    let candHw : Rat := (remHw : Rat) * pNzPeak
    let (bestQ, nextZ, nextHw) : (Rat × Nat × Nat) :=
      if candZ ≥ candHw && remZ > 0 then (candZ, remZ - 1, remHw)
      else (candHw, remZ, remHw - 1)
    let stepLo : Rat :=
      if bestQ ≤ 0 || bestQ ≥ remN then 0
      else max 0 (Interval.log2 (Interval.point (remN / bestQ)) prec).lo
    let accLo' : Rat := max 0 (Interval.floorDyadic prec (accLo + stepLo))
    let slope : Rat := accLo' / ((r + 1 : Nat) : Rat)
    let nextMin : Rat := if r == 0 then slope else min curMin slope
    sparseBinomialJointMinLoop prec pNzPeak fuel (r + 1) nextZ nextHw accLo' nextMin

/-- **Subset-Sound Per-Coordinate Joint Min-Entropy Lower Bound `min_{1 ≤ |I| ≤ n} H_∞(S_I) / |I|`**:
- Identical to `minEntropyBits` on all 5 i.i.d. constructors (`uniform`, `centeredBinomial`,
  `tUniform`, `discreteGaussian`, `discreteGaussianAlpha`), where `H_∞(S_I) = |I| · H_∞(S₁)`.
- For `blockBinary k B` / `blockTernary k B`: returns `0` if zero-padded (`k · B < n`), otherwise
  `min (-log₂ pMax_1) (log₂ |block| / B)` (preventing the `B = 2, 3` marginal overestimate!).
- For without-replacement `sparseTernary p m` / `sparseBinomial η hw`: computes the exact
  worst-case hypergeometric subset min-entropy slope `min_{1 ≤ r ≤ n} (H_∞(S_{1..r}) / r)`! -/
def jointMinEntropyBits (d : NoiseDist) (n : Nat) (prec : Nat := defaultPrec) : Rat :=
  match d with
  | .uniform _ _ | .centeredBinomial _ | .tUniform _
  | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
    d.minEntropyBits n prec
  | .sparseTernary p m =>
    if n == 0 || p + m > n then 0
    else
      let z := n - (p + m)
      if max p (max m z) ≥ n then 0
      else sparseTernaryJointMinLoop prec n 0 p m z 0 0
  | .sparseBinomial η hw =>
    if n == 0 || η == 0 || hw == 0 || hw > n then 0
    else
      let c0 := choose (2 * η) η
      let tot := 4 ^ η
      if tot ≤ c0 then 0
      else
        let pNzPeak : Rat := ((choose (2 * η) (η - 1) : Nat) : Rat) / ((tot - c0 : Nat) : Rat)
        if hw == n && pNzPeak ≥ 1 then 0
        else sparseBinomialJointMinLoop prec pNzPeak n 0 (n - hw) hw 0 0
  | .blockBinary numBlocks blockLen =>
    if n == 0 || numBlocks == 0 || blockLen ≤ 1 || numBlocks * blockLen != n then 0
    else
      let pOne : Rat := 1 / (blockLen : Rat)
      let pMax1 : Rat := max pOne (1 - pOne)
      let h1 : Rat :=
        if pMax1 ≤ 0 || pMax1 ≥ 1 then 0
        else max 0 (Interval.log2 (Interval.point (1 / pMax1)) prec).lo
      let hBlk : Rat :=
        max 0 (Interval.divPos (Interval.log2 (Interval.ofNat blockLen) prec) (Interval.ofNat blockLen) prec).lo
      min h1 hBlk
  | .blockTernary numBlocks blockLen =>
    if n == 0 || numBlocks == 0 || blockLen == 0 || numBlocks * blockLen != n then 0
    else
      let pNz : Rat := 1 / (blockLen : Rat)
      let pMax1 : Rat := max (1 - pNz) (pNz / 2)
      let h1 : Rat :=
        if pMax1 ≤ 0 || pMax1 ≥ 1 then 0
        else max 0 (Interval.log2 (Interval.point (1 / pMax1)) prec).lo
      let hBlk : Rat :=
        max 0 (Interval.divPos (Interval.log2 (Interval.ofNat (2 * blockLen)) prec) (Interval.ofNat blockLen) prec).lo
      min h1 hBlk

/-- **Subset-Sound Per-Coordinate Joint Shannon Entropy Lower Bound `min_{1 ≤ |I| ≤ n} H(S_I) / |I|`**:
- Identical to `certifiedShannonLowerBits` on all 5 i.i.d. constructors.
- For `blockBinary` / `blockTernary`: `0` when malformed (`k · B ≠ n`), otherwise `log₂ |block| / B`.
- For exchangeable fixed-weight `sparseTernary` / `sparseBinomial`: applies **Han's inequality**
  `H(S_I) / |I| ≥ H(S₁, …, Sₙ) / n` (eliminating the without-replacement Stirling overestimate)! -/
def jointShannonLowerBits (d : NoiseDist) (n : Nat) (prec : Nat := defaultPrec) : Rat :=
  match d with
  | .uniform _ _ | .centeredBinomial _ | .tUniform _
  | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
    d.certifiedShannonLowerBits n prec
  | .blockBinary numBlocks blockLen =>
    if n == 0 || numBlocks == 0 || blockLen ≤ 1 || numBlocks * blockLen != n then 0
    else
      let hBlk : Rat :=
        max 0 (Interval.divPos (Interval.log2 (Interval.ofNat blockLen) prec) (Interval.ofNat blockLen) prec).lo
      max (d.jointMinEntropyBits n prec) hBlk
  | .blockTernary numBlocks blockLen =>
    if n == 0 || numBlocks == 0 || blockLen == 0 || numBlocks * blockLen != n then 0
    else
      let hBlk : Rat :=
        max 0 (Interval.divPos (Interval.log2 (Interval.ofNat (2 * blockLen)) prec) (Interval.ofNat blockLen) prec).lo
      max (d.jointMinEntropyBits n prec) hBlk
  | .sparseTernary p m =>
    if n == 0 || p + m > n then 0
    else
      let c1 := choose n p
      let c2 := choose (n - p) m
      if c1 == 0 || c2 == 0 then 0
      else
        let hanLo := (Interval.divPos
          (Interval.add (Interval.log2 (Interval.ofNat c1) prec) (Interval.log2 (Interval.ofNat c2) prec))
          (Interval.ofNat n) prec).lo
        max (d.jointMinEntropyBits n prec) (max 0 hanLo)
  | .sparseBinomial η hw =>
    if n == 0 || η == 0 || hw == 0 || hw > n then 0
    else
      let c1 := choose n hw
      let c0 := choose (2 * η) η
      let tot := 4 ^ η
      if c1 == 0 || tot ≤ c0 then 0
      else
        let p0 : Rat := (c0 : Rat) / (tot : Rat)
        let binEntP0 : Interval :=
          if p0 ≤ 0 || p0 ≥ 1 then Interval.point 0
          else
            Interval.add
              (Interval.scaleNonneg p0 (Interval.neg (Interval.log2 (Interval.point p0) prec)))
              (Interval.scaleNonneg (1 - p0) (Interval.neg (Interval.log2 (Interval.point (1 - p0)) prec)))
        let hCond := Interval.divPos
          (Interval.sub (centeredBinomialEntropyInterval η prec) binEntP0)
          (Interval.point (1 - p0)) prec
        let hCondClamp : Interval := ⟨max 0 hCond.lo, max 0 hCond.hi⟩
        let totEnt := Interval.add (Interval.log2 (Interval.ofNat c1) prec)
          (Interval.scaleNonneg (hw : Rat) hCondClamp)
        let hanLo := (Interval.divPos totEnt (Interval.ofNat n) prec).lo
        max (d.jointMinEntropyBits n prec) (max 0 hanLo)

/-- Sum `∑_{j < bound, j % p == r} C(2η, j)` of binomial weights in residue class `r mod p`. -/
def cbResidueWeightAux (η p r : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    cbResidueWeightAux η p r j + (if j % p == r then choose (2 * η) j else 0)

/-- Maximum folded binomial weight across residue classes `r < bound` modulo `p`. -/
def cbMaxFoldedWeightAux (η p : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => max (cbMaxFoldedWeightAux η p r) (cbResidueWeightAux η p r (2 * η + 1))

/-- Exact maximum mod-`p` folded binomial weight `max_{r < p} (∑_{j ≤ 2η, j % p == r} C(2η, j))`
for `p ≥ 2` (`0` when `p < 2`). -/
def cbMaxFoldedWeight (η p : Nat) : Nat :=
  if p < 2 then 0 else cbMaxFoldedWeightAux η p p

/-- Helper scanning `2 ≤ p < bound` for `max_{2 ≤ p < bound} (cbMaxFoldedWeight η p / denom)`. -/
def cbWorstFoldedPeakAux (η : Nat) (denom : Rat) : Nat → Rat
  | 0 => 0
  | p + 1 =>
    let prev := cbWorstFoldedPeakAux η denom p
    if p < 2 then prev else max prev (((cbMaxFoldedWeight η p : Nat) : Rat) / denom)

/-- Worst-case mod-`p` folded peak probability of `CenteredBinomial(η)` across all `p ≥ 2`:
`max (C(2η, η) / 4^η) (max_{2 ≤ p ≤ 2η} (cbMaxFoldedWeight η p / 4^η))`. -/
def cbWorstFoldedPeak (η : Nat) : Rat :=
  let denom : Rat := ((4 ^ η : Nat) : Rat)
  max (((choose (2 * η) η : Nat) : Rat) / denom)
    (cbWorstFoldedPeakAux η denom (2 * η + 1))

/-- Certified upper bound on the single-coordinate folded mod-`p` peak probability
`max_{r ∈ ZMod p} Pr[X_i ≡ r (mod p)]` of `.sparseBinomial η hw` (`η ≥ 1`, `0 < hw ≤ n`),
given an upper bound `cbPeak` on `max_r Pr[Bin_η ≡ r (mod p)]` (`cbWorstFoldedPeak η` for
`p ≥ 2` or `cbWorstFoldedPeakGe3 η` for `p ≥ 3`). -/
def sparseBinomialFoldedPeak (η hw n : Nat) (cbPeak : Rat) : Rat :=
  if n == 0 || η == 0 || hw == 0 || hw > n then 1
  else
    let tot : Rat := ((4 ^ η : Nat) : Rat)
    let p0 : Rat := ((choose (2 * η) η : Nat) : Rat) / tot
    if 1 ≤ p0 then 1
    else
      let pZ : Rat := ((n - hw : Nat) : Rat) / (n : Rat)
      let pNz : Rat := (hw : Rat) / (n : Rat)
      let atZero : Rat := pZ + pNz * ((cbPeak - p0) / (1 - p0))
      let atNonzero : Rat := pNz * (cbPeak / (1 - p0))
      min 1 (max atZero atNonzero)

/-- Certified **subset-sound** per-coordinate folded mod-`p` peak probability upper bound for
`.sparseBinomial η hw` (`η ≥ 1`, `0 < hw ≤ n`) across ALL subsets `I ⊆ Fin n` and ALL residue
vectors `r : Fin n → ZMod p`:
with `p₀ = C(2η, η) / 4^η` and `pNeq0 = min 1 (cbPeak / (1 - p₀))`, hypergeometric convex
dominance gives `Pr[X_I ≡ r_I (mod p)] ≤ E[pNeq0^{|S ∩ I|}] ≤ (1 - hw/n + (hw/n) · pNeq0)^{|I|}`! -/
def sparseBinomialSubsetFoldedPeak (η hw n : Nat) (cbPeak : Rat) : Rat :=
  if n == 0 || η == 0 || hw == 0 || hw > n then 1
  else
    let tot : Rat := ((4 ^ η : Nat) : Rat)
    let p0 : Rat := ((choose (2 * η) η : Nat) : Rat) / tot
    if 1 ≤ p0 then 1
    else
      let pNeq0 : Rat := min 1 (cbPeak / (1 - p0))
      let w : Rat := (hw : Rat) / (n : Rat)
      min 1 (1 - w + w * pNeq0)

/-- Certified lower bound on the folded mod-`p` per-coordinate min-entropy
`min_{p ≥ 2} H_∞(X mod p)` across all 9 `NoiseDist` constructors. -/
def foldedModMinEntropyBits (d : NoiseDist) (n : Nat) (prec : Nat := defaultPrec) : Rat :=
  match d with
  | .uniform a b =>
    if b < a then 0
    else
      let L := (b - a + 1).toNat
      if L ≤ 1 then 0
      else
        let pMax : Rat := (((L + 1) / 2 : Nat) : Rat) / (L : Rat)
        if pMax ≤ 0 || pMax ≥ 1 then 0
        else max 0 (Interval.log2 (Interval.point (1 / pMax)) prec).lo
  | .centeredBinomial η =>
    if η == 0 then 0
    else
      let pMax := cbWorstFoldedPeak η
      if pMax ≤ 0 || pMax ≥ 1 then 0
      else max 0 (Interval.log2 (Interval.point (1 / pMax)) prec).lo
  | .tUniform _ =>
    max 0 (Interval.log2 (Interval.ofNat 2) prec).lo
  | .sparseTernary pos neg =>
    min (d.jointMinEntropyBits n prec)
      ((NoiseDist.sparseTernary (pos + neg) 0).jointMinEntropyBits n prec)
  | .sparseBinomial η hw =>
    if n == 0 || η == 0 || hw == 0 || hw > n then 0
    else if η < 2 then
      (NoiseDist.sparseTernary hw 0).jointMinEntropyBits n prec
    else
      let pMax := sparseBinomialSubsetFoldedPeak η hw n (cbWorstFoldedPeak η)
      if pMax ≤ 0 || pMax ≥ 1 then 0
      else max 0 (Interval.log2 (Interval.point (1 / pMax)) prec).lo
  | .blockBinary _ _ =>
    d.jointMinEntropyBits n prec
  | .blockTernary numBlocks blockLen =>
    (NoiseDist.blockBinary numBlocks blockLen).jointMinEntropyBits n prec
  | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
    let σ := stddevInterval d n prec
    let prod := Interval.mulRound Interval.sqrtTwoPi σ prec
    if prod.lo ≤ 2 then 0
    else
      let pMax : Rat := (1 / 2 : Rat) + 1 / prod.lo
      if pMax ≤ 0 || pMax ≥ 1 then 0
      else max 0 (Interval.log2 (Interval.point (1 / pMax)) prec).lo

/-- `O(k)` outward-rounded dyadic accumulator computing a certified lower bound on the `k`-subset
min-entropy `H_∞(S_{1..k})` via `k` greedy steps of `sparseTernaryGreedyNext`. -/
def sparseTernarySubsetMinLoop (prec : Nat) :
    Nat → Nat → Nat → Nat → Rat → Rat
  | 0, _, _, _, accLo => accLo
  | fuel + 1, remP, remM, remZ, accLo =>
    let remN := remP + remM + remZ
    let (best, nextP, nextM, nextZ) := sparseTernaryGreedyNext remP remM remZ
    let stepLo : Rat :=
      if best == 0 || best ≥ remN then 0
      else max 0 (Interval.log2 (Interval.point ((remN : Rat) / (best : Rat))) prec).lo
    let accLo' : Rat := max 0 (Interval.floorDyadic prec (accLo + stepLo))
    sparseTernarySubsetMinLoop prec fuel nextP nextM nextZ accLo'

/-- Helper scanning `p = 3, …, bound - 1` for the worst centered-binomial folded mod-`p` peak
probability `max_{3 ≤ p ≤ 2η} cbMaxFoldedWeight η p / 4^η` (`p ≥ 3`, excluding mod-2 folding). -/
def cbWorstFoldedPeakGe3Aux (η : Nat) (denom : Rat) : Nat → Rat
  | 0 => 0
  | p + 1 =>
    let prev := cbWorstFoldedPeakGe3Aux η denom p
    if p < 3 then prev
    else max prev (((cbMaxFoldedWeight η p : Nat) : Rat) / denom)

/-- Exact worst-case folded mod-`p` peak probability across ALL moduli `p ≥ 3` for
`centeredBinomial η`:
`max (C(2η, η) / 4^η) (max_{3 ≤ p ≤ 2η} (cbMaxFoldedWeight η p / 4^η))`. -/
def cbWorstFoldedPeakGe3 (η : Nat) : Rat :=
  let denom : Rat := ((4 ^ η : Nat) : Rat)
  max (((choose (2 * η) η : Nat) : Rat) / denom)
    (cbWorstFoldedPeakGe3Aux η denom (2 * η + 1))

/-- Certified lower bound on the folded mod-`p` per-coordinate min-entropy
`min_{p ≥ 3} H_∞(X mod p)` across all 9 `NoiseDist` constructors.
Unlike `foldedModMinEntropyBits` (`∀ p ≥ 2`, where `p = 2` folds `-1 ≡ +1` on ternary secrets
down to `0.585b`), for `p ≥ 3` ternary values `{-1, 0, 1}` remain distinct (`log₂ 3 ≈ 1.585b`),
and `centeredBinomial 2` achieves `log₂(16/6) ≈ 1.415b` (vs `1.000b` at `p = 2`)! -/
def foldedModGe3MinEntropyBits (d : NoiseDist) (n : Nat) (prec : Nat := defaultPrec) : Rat :=
  match d with
  | .uniform a b =>
    if b < a then 0
    else
      let L := (b - a + 1).toNat
      if L ≤ 1 then 0
      else
        let pMax : Rat := (((L + 2) / 3 : Nat) : Rat) / (L : Rat)
        if pMax ≤ 0 || pMax ≥ 1 then 0
        else max 0 (Interval.log2 (Interval.point (1 / pMax)) prec).lo
  | .centeredBinomial η =>
    if η == 0 then 0
    else
      let pMax := cbWorstFoldedPeakGe3 η
      if pMax ≤ 0 || pMax ≥ 1 then 0
      else max 0 (Interval.log2 (Interval.point (1 / pMax)) prec).lo
  | .tUniform _ =>
    max 0 (Interval.log2 (Interval.ofNat 2) prec).lo
  | .sparseTernary _ _ =>
    d.jointMinEntropyBits n prec
  | .sparseBinomial η hw =>
    if n == 0 || η == 0 || hw == 0 || hw > n then 0
    else if η < 3 then
      (NoiseDist.sparseTernary hw 0).jointMinEntropyBits n prec
    else
      let pMax := sparseBinomialSubsetFoldedPeak η hw n (cbWorstFoldedPeakGe3 η)
      if pMax ≤ 0 || pMax ≥ 1 then 0
      else max 0 (Interval.log2 (Interval.point (1 / pMax)) prec).lo
  | .blockBinary _ _ =>
    d.jointMinEntropyBits n prec
  | .blockTernary _ _ =>
    d.jointMinEntropyBits n prec
  | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
    let σ := stddevInterval d n prec
    let prod := Interval.mulRound Interval.sqrtTwoPi σ prec
    if prod.lo ≤ 3 / 2 then 0
    else
      let pMax : Rat := (1 / 3 : Rat) + 1 / prod.lo
      if pMax ≤ 0 || pMax ≥ 1 then 0
      else max 0 (Interval.log2 (Interval.point (1 / pMax)) prec).lo

/-- `O(k)` outward-rounded dyadic accumulator computing a certified lower bound on the `k`-subset
min-entropy `H_∞(S_{1..k})` for `.sparseBinomial η hw` via `k` greedy merge steps. -/
def sparseBinomialSubsetMinLoop (prec : Nat) (pNzPeak : Rat) :
    Nat → Nat → Nat → Rat → Rat
  | 0, _, _, accLo => accLo
  | fuel + 1, remZ, remHw, accLo =>
    let remNQ : Rat := ((remZ + remHw : Nat) : Rat)
    let candZ : Rat := (remZ : Rat)
    let candHw : Rat := (remHw : Rat) * pNzPeak
    let (bestQ, nextZ, nextHw) :=
      if candZ ≥ candHw && remZ > 0 then (candZ, remZ - 1, remHw)
      else (candHw, remZ, remHw - 1)
    let stepLo : Rat :=
      if bestQ ≤ 0 || bestQ ≥ remNQ then 0
      else max 0 (Interval.log2 (Interval.point (remNQ / bestQ)) prec).lo
    let accLo' : Rat := max 0 (Interval.floorDyadic prec (accLo + stepLo))
    sparseBinomialSubsetMinLoop prec pNzPeak fuel nextZ nextHw accLo'

/-- Certified lower bound on the `k`-subset joint min-entropy `min_{|I| = k} H_∞(S_I)` in bits
across ALL 9 `NoiseDist` constructors (exact `k`-step hypergeometric falling product for
`.sparseTernary` & `.sparseBinomial`, exact Jensen convex envelope for `.blockBinary` &
`.blockTernary`, and `k · jointMinEntropyBits` for i.i.d. distributions). -/
def subsetMinEntropyLowerBits (d : NoiseDist) (n k : Nat) (prec : Nat := defaultPrec) : Rat :=
  if k == 0 then 0
  else
    match d with
    | .sparseTernary pos neg =>
      if n == 0 || pos + neg > n || k > n || max pos (max neg (n - (pos + neg))) ≥ n then 0
      else
        max ((k : Rat) * d.jointMinEntropyBits n prec)
          (sparseTernarySubsetMinLoop prec k pos neg (n - (pos + neg)) 0)
    | .sparseBinomial η hw =>
      if n == 0 || η == 0 || hw == 0 || hw > n || k > n then 0
      else
        let c0 := choose (2 * η) η
        let tot := 4 ^ η
        if tot ≤ c0 then 0
        else
          let pNzPeak : Rat := ((choose (2 * η) (η - 1) : Nat) : Rat) / ((tot - c0 : Nat) : Rat)
          if hw == n && pNzPeak ≥ 1 then 0
          else
            max ((k : Rat) * d.jointMinEntropyBits n prec)
              (sparseBinomialSubsetMinLoop prec pNzPeak k (n - hw) hw 0)
    | .blockBinary numBlocks blockLen =>
      if n == 0 || numBlocks == 0 || blockLen ≤ 1 || numBlocks * blockLen != n || k > n then 0
      else
        let pAvg : Rat := 1 - (((blockLen - 1 : Nat) : Rat) * (k : Rat)) / (((blockLen * blockLen * numBlocks : Nat) : Rat))
        let jensenLo : Rat :=
          if pAvg ≤ 0 || pAvg ≥ 1 then 0
          else (numBlocks : Rat) * max 0 (Interval.log2 (Interval.point (1 / pAvg)) prec).lo
        max ((k : Rat) * d.jointMinEntropyBits n prec) jensenLo
    | .blockTernary numBlocks blockLen =>
      if n == 0 || numBlocks == 0 || blockLen == 0 || numBlocks * blockLen != n || k > n then 0
      else
        let pAvg : Rat := 1 - (((2 * blockLen - 1 : Nat) : Rat) * (k : Rat)) / (((2 * blockLen * blockLen * numBlocks : Nat) : Rat))
        let jensenLo : Rat :=
          if pAvg ≤ 0 || pAvg ≥ 1 then 0
          else (numBlocks : Rat) * max 0 (Interval.log2 (Interval.point (1 / pAvg)) prec).lo
        max ((k : Rat) * d.jointMinEntropyBits n prec) jensenLo
    | _ => (k : Rat) * d.jointMinEntropyBits n prec

/-- Non-recursive rational approximation of `Pr[D_{σ, μ} = 0]` for discrete Gaussians. -/
def discreteGaussianZeroProb (s μ : Rat) : Rat :=
  if s ≤ 0 then 0
  else
    let denom : Rat := (25066 / 10000 : Rat) * s
    let base0 : Rat := if denom ≤ 1 then 1 / (1 + denom) else 1 / denom
    if μ == 0 then base0
    else
      let z2 : Rat := (μ * μ) / (2 * s * s)
      if z2 > 100 then 0
      else max 0 (base0 * (Interval.exp (Interval.point (-z2)) 16).lo)

/-- Exact per-coordinate zero probability `p₀ = Pr[X = 0]` for `2026/279` (`RotDualHybrid`
Lemma 24 & Lemma 25). -/
def zeroProb (d : NoiseDist) (n : Nat) : Rat :=
  match d with
  | .centeredBinomial η =>
    ((choose (2 * η) η : Nat) : Rat) / ((4 ^ η : Nat) : Rat)
  | .uniform a b =>
    if a ≤ 0 && 0 ≤ b && a ≤ b then 1 / (((b - a + 1).toNat : Nat) : Rat) else 0
  | .tUniform b => 1 / ((2 ^ (b + 1) : Nat) : Rat)
  | .sparseTernary p m =>
    if n == 0 || p + m ≥ n then 0 else ((n - p - m : Nat) : Rat) / (n : Rat)
  | .sparseBinomial _ hw =>
    if n == 0 || hw ≥ n then 0 else ((n - hw : Nat) : Rat) / (n : Rat)
  | .blockBinary numBlocks _ | .blockTernary numBlocks _ =>
    if n == 0 || numBlocks ≥ n then 0 else ((n - numBlocks : Nat) : Rat) / (n : Rat)
  | .discreteGaussian s μ => discreteGaussianZeroProb s μ
  | .discreteGaussianAlpha α q μ =>
    if α ≤ 0 || q == 0 then 0
    else discreteGaussianZeroProb ((α * (q : Rat)) / (25066 / 10000 : Rat)) μ

def hasFixedHammingWeight : NoiseDist → Bool
  | .sparseTernary _ _ => true
  | .sparseBinomial _ _ => true
  | .blockBinary _ _ => true
  | .blockTernary _ _ => true
  | _ => false

/-- Return `(numBlocks, blockLen, isTernary)` if the distribution is block-sparse (`blockBinary` or `blockTernary`). -/
def blockSparseParams : NoiseDist → Option (Nat × Nat × Bool)
  | .blockBinary k b => some (k, b, false)
  | .blockTernary k b => some (k, b, true)
  | _ => none

/-- Certified enclosure of the nonzero density `Pr[X_i ≠ 0]` (for dimension `n`). -/
def densityInterval (d : NoiseDist) (n : Nat) (prec : Nat := defaultPrec) : Interval :=
  match d with
  | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
    let σ := stddevInterval d n prec
    let sigmaW := Interval.mulRound Interval.sqrtTwoPi σ prec
    if sigmaW.lo ≤ 0 then Interval.point 1
    else
      let inv := Interval.invPos sigmaW prec
      ⟨max 0 (1 - inv.hi), max 0 (1 - inv.lo)⟩
  | .centeredBinomial η =>
    let p0 : Rat := (choose (2 * η) η : Rat) / ((2 ^ (2 * η) : Nat) : Rat)
    Interval.point (1 - p0)
  | .uniform a b =>
    let m : Int := b - a + 1
    if a ≤ 0 && 0 ≤ b then Interval.point (1 - 1 / (m : Rat)) else Interval.point 1
  | .tUniform b => Interval.point (1 - 1 / ((2 ^ (b + 1) : Nat) : Rat))
  | .sparseTernary p m =>
    if n == 0 then Interval.point 0
    else Interval.point (((p + m : Nat) : Rat) / (n : Rat))
  | .sparseBinomial _ hw =>
    if n == 0 then Interval.point 0
    else Interval.point ((hw : Rat) / (n : Rat))
  | .blockBinary numBlocks _ | .blockTernary numBlocks _ =>
    if n == 0 then Interval.point 0
    else Interval.point ((numBlocks : Rat) / (n : Rat))

/-- Matches `lattice-estimator`: `SparseTernary` / block-sparse is always treated as sparse;
others are sparse when `density < 1/2`. -/
def isSparse (d : NoiseDist) (n : Nat) : Bool :=
  match d with
  | .sparseTernary _ _ => true
  | .sparseBinomial _ hw => 2 * hw < n
  | .blockBinary _ _ | .blockTernary _ _ => true
  | _ => (densityInterval d n).hi < 1 / 2

/-- Expected / exact Hamming weight for dimension `n`. -/
def hammingWeight (d : NoiseDist) (n : Nat) : Nat :=
  match d with
  | .sparseTernary p m => p + m
  | .sparseBinomial _ hw => hw
  | .blockBinary numBlocks _ | .blockTernary numBlocks _ => numBlocks
  | _ =>
    let dens := (densityInterval d n).mid
    let scaled := (n : Rat) * dens
    if scaled ≤ 0 then 0
    else ((scaled.num.toNat * 2 + scaled.den) / (2 * scaled.den))

/-- Split a `SparseTernary(p, m)` of dimension `n` into `(left, right)` of dimensions
`newN` and `n - newN`, where `left` has Hamming weight `newHw` (or the rounded-down
proportional weight if `newHw = none`). Matches `SparseTernary.split_balanced`. -/
def splitBalanced (p m n newN : Nat) (newHw : Option Nat := none) :
    (NoiseDist × NoiseDist) :=
  let hw := p + m
  let h1 := match newHw with
    | some h => h
    | none => if n == 0 then 0 else (hw * newN) / n
  let newP := if hw == 0 then 0 else (h1 * p) / hw
  let newM := h1 - newP
  (.sparseTernary newP newM, .sparseTernary (p - newP) (m - newM))

/-- Helper: unnormalized discrete Gaussian weight sum `1 + 2 ∑_{i=1}^{tail} exp(-i² / (2σ²))`. -/
def discreteGaussianNormSum (varI : Interval) (tail : Nat) (prec : Nat := defaultPrec) : Interval :=
  let rec go (i : Nat) (acc : Interval) : Interval :=
    if i > tail then acc
    else
      let num := Interval.ofNat (i * i)
      let den := Interval.scaleNonneg 2 varI
      let arg := Interval.neg (Interval.divPos num den prec)
      let term := Interval.scaleNonneg 2 (Interval.exp arg prec)
      go (i + 1) (Interval.add acc term).roundOut
  termination_by tail + 1 - i
  go 1 (Interval.point 1)

/-- Probability that `k` given coordinates of a sample of length `n` are all zero.
Matches `NoiseDistribution.zero_probability`. -/
def zeroProbability (d : NoiseDist) (n k : Nat) (prec : Nat := defaultPrec) : Interval :=
  if k == 0 then Interval.point 1
  else if d.hasFixedHammingWeight then
    let hw := d.hammingWeight n
    if k > n - hw then Interval.point 0
    else Interval.point ((choose (n - k) hw : Rat) / (choose n hw : Rat))
  else
    match d with
    | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
      let varI := varianceInterval d n prec
      let σ := stddevInterval d n prec
      let tail : Nat := (Interval.ratCeil (10 * σ.hi)).toNat + 10
      let norm := discreteGaussianNormSum varI tail prec
      let p1 := Interval.invPos norm prec
      Interval.powNatNonneg p1 k prec
    | _ =>
      let dens := densityInterval d n prec
      let p0 : Interval := ⟨max 0 (1 - dens.hi), max 0 (1 - dens.lo)⟩
      Interval.powNatNonneg p0 k prec

/-- Support size covering at least `fraction` probability mass, for dimension `n`.
Returns `none` if the Gaussian tail cutoff cannot cover `fraction`. -/
def supportSizeLog2 (d : NoiseDist) (n : Nat) (fraction : Rat := 1)
    (prec : Nat := defaultPrec) : Option Interval :=
  if n == 0 then some (Interval.point 0)
  else
    match d with
    | .sparseTernary p m =>
      let tot : Nat := choose n p * choose (n - p) m
      if tot == 0 then none
      else
        let sz : Rat := (tot : Rat) * fraction
        let szCeil : Nat := (Interval.ratCeil sz).toNat
        if szCeil == 0 then some (Interval.point 0)
        else some (Interval.log2 (Interval.ofNat szCeil) prec)
    | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
      -- Cut-off `t = 2`, `p = 1 - 2 * exp(-4π)`.
      let pI := Interval.sub (Interval.point 1)
        (Interval.scaleNonneg 2 (Interval.exp (Interval.neg (Interval.scaleNonneg 4 Interval.pi)) prec))
      let pn := Interval.powNatNonneg ⟨max 0 pI.lo, pI.hi⟩ n prec
      if pn.hi < fraction then none
      else
        let σ := stddevInterval d n prec
        let b := Interval.add (Interval.scaleNonneg 4 (Interval.mulRound Interval.sqrtTwoPi σ prec))
          (Interval.point 1)
        let perCoord := Interval.add (Interval.scaleNonneg 2 b) (Interval.point 1)
        some (Interval.scaleNonneg (n : Rat) (Interval.log2 perCoord prec))
    | _ =>
      match d.bounds with
      | none => none
      | some (a, b) =>
        let base : Nat := (b - a + 1).toNat
        if base == 0 then none
        else
          let logBase := Interval.log2 (Interval.ofNat base) prec
          let logFrac := if fraction ≤ 0 then Interval.point 0
                         else Interval.log2 (Interval.point fraction) prec
          some (Interval.add logFrac (Interval.scaleNonneg (n : Rat) logBase)).roundOut

end NoiseDist

/-- LWE / RLWE / MLWE problem parameters, mirroring `estimator.lwe_parameters.LWEParameters`
and extending it with algebraic ring metadata (`ringDegree = N`, `moduleRank = k`) for
Module-LWE / Ring-LWE over `R_q = Z_q[X]/(X^N + 1)` (`ePrint 2026/366`).
- Unstructured LWE: `ringDegree = 1`, `moduleRank = 0`.
- Ring-LWE: `ringDegree = N`, `moduleRank = 1`, `n = N`.
- Module-LWE: `ringDegree = N`, `moduleRank = k`, `n = k * N`.
- `m = none` denotes unboundedly many samples (`+∞`). -/
structure LWEParams where
  n : Nat
  q : Nat
  xs : NoiseDist
  xe : NoiseDist
  m : Option Nat := none
  tag : String := ""
  ringDegree : Nat := 1
  moduleRank : Nat := 0
  /-- Optional cyclotomic conductor `c` (`d = φ(c)`) for non-power-of-two `Module-BKZ` (`ePrint 2025/1904`). -/
  conductor : Option Nat := none
  /-- Order `|G|` of Galois automorphism subgroup fixing the module (`ePrint 2026/1805`, default `1`). -/
  galoisOrder : Nat := 1
  /-- Optional row sparsity `k` of the public matrix `A` for `k`-sparse-matrix LWE (`ePrint 2026/1550`, `none` = dense). -/
  matrixSparsity : Option Nat := none
  /-- Number of simultaneous LWE/RLWE targets `T ≥ 1` sharing public matrix `A` (multi-target amortization, default `1`). -/
  numTargets : Nat := 1
  deriving Repr, BEq, DecidableEq

namespace LWEParams

/-- Construct a Ring-LWE parameter set over `Z_q[X]/(X^N + 1)` (`n = N`, `ringDegree = N`, `moduleRank = 1`). -/
def mkRLWE (N q : Nat) (xs xe : NoiseDist) (m : Option Nat := none) (tag : String := "") : LWEParams :=
  { n := N, q, xs, xe, m, tag, ringDegree := N, moduleRank := 1 }

/-- Construct a Module-LWE parameter set of rank `k` over `Z_q[X]/(X^N + 1)` (`n = k * N`, `ringDegree = N`, `moduleRank = k`). -/
def mkMLWE (N k q : Nat) (xs xe : NoiseDist) (m : Option Nat := none) (tag : String := "") : LWEParams :=
  { n := k * N, q, xs, xe, m, tag, ringDegree := N, moduleRank := k }

/-- Whether this instance carries nontrivial negacyclic ring structure (`ringDegree > 1`). -/
def isRingStructured (p : LWEParams) : Bool :=
  p.ringDegree > 1

/-- Basic structural validity of LWE parameters. -/
def isValid (p : LWEParams) : Bool :=
  p.n > 0 && p.q ≥ 2 &&
    match p.m with
    | none => true
    | some m => m ≥ 1

/-- Compare whether `xe` is strictly narrower than `xs` (using certified intervals;
ties fall back to midpoint comparison to match `lattice-estimator`). -/
def xeNarrowerThanXs (p : LWEParams) (prec : Nat := defaultPrec) : Bool :=
  let se := p.xe.stddevInterval (p.m.getD p.n) prec
  let ss := p.xs.stddevInterval p.n prec
  if se.hi < ss.lo then true
  else if ss.hi < se.lo then false
  else se.mid < ss.mid

/-- Compare whether `xs ≤ xe` in standard deviation. -/
def xsLeXe (p : LWEParams) (prec : Nat := defaultPrec) : Bool :=
  let se := p.xe.stddevInterval (p.m.getD p.n) prec
  let ss := p.xs.stddevInterval p.n prec
  if ss.hi ≤ se.lo then true
  else if se.hi < ss.lo then false
  else ss.mid ≤ se.mid

/-- Normal form transformation matching `LWEParameters.normalize`:
- If `σ_e < σ_s` and `m > n` (or `m = ∞`), transform to `xs := xe`, `m := m - n`.
- If `σ_e < σ_s` and `m = n`, swap `xs` and `xe`. -/
def normalize (p : LWEParams) (prec : Nat := defaultPrec) : LWEParams :=
  if xeNarrowerThanXs p prec then
    match p.m with
    | none => { p with xs := p.xe }
    | some m =>
      if m > p.n then
        { p with xs := p.xe, m := some (m - p.n) }
      else if m == p.n then
        { p with xs := p.xe, xe := p.xs }
      else p
  else p

/-- Bai-Galbraith scaling factor `ξ = max(1, σ_e / σ_s)`. -/
def xiInterval (p : LWEParams) (prec : Nat := defaultPrec) : Interval :=
  if p.xs == p.xe && !p.xs.hasFixedHammingWeight then
    Interval.point 1
  else if !(xsLeXe p prec) then
    Interval.point 1
  else
    let se := p.xe.stddevInterval (p.m.getD p.n) prec
    let ss := p.xs.stddevInterval p.n prec
    if ss.lo ≤ 0 then Interval.point 1
    else
      let ratio := Interval.divPos se ss prec
      ⟨max 1 ratio.lo, max 1 ratio.hi⟩

/-- **Unconditional Block-Binary Free Perfect Hints (`LMSS23` ASIA CCS '23 + `SPRU/2026/2848`)**:
For a `blockBinary k B` secret (`k` disjoint blocks of length `B`, each with exact sum
`∑_{j=0}^{B-1} s_{iB+j} = 1`), substituting `s_{iB+B-1} = 1 - ∑_{j=0}^{B-2} s_{iB+j}` gives
`k` unconditional zero-cost linear equations over `ℤ_q`, reducing dimension `n → n - k`
with ZERO guesses and preserving the exact per-coordinate `Bernoulli(1/B)` marginal density!
When `anchored = true` (RLWE/cyclic symmetry fixing `s_0 = 1` in block 0, `2026/2848`),
block 0 is also eliminated (`n → n - B - (k - 1)`).
Note: does NOT apply to `blockTernary` (whose block sums are `±1`, not constant `1`). -/
def applyBlockBinaryFreeHints (p : LWEParams) (anchored : Bool := false) : LWEParams :=
  match p.xs with
  | .blockBinary numBlocks blockLen =>
    if numBlocks == 0 || blockLen < 2 || numBlocks * blockLen > p.n then p
    else
      let elim : Nat :=
        if anchored && numBlocks ≥ 2 then blockLen + (numBlocks - 1)
        else numBlocks
      if elim ≥ p.n then p
      else
        let nNew := p.n - elim
        let remBlocks := if anchored && numBlocks ≥ 2 then numBlocks - 1 else numBlocks
        -- Remaining coordinates in each block have `B - 1` entries with exact marginal `Pr[s_j = 1] = 1/B`
        let hNew := max 1 ((remBlocks * (blockLen - 1) + blockLen / 2) / blockLen)
        let newM := p.m.map fun mVal => if mVal > elim then mVal - elim else 1
        { p with n := nNew, xs := .sparseTernary (min hNew (nNew - 1)) 0, m := newM }
  | _ => p

/-- Exact zero-cost LWE-equivalent dimension reduction for well-formed `blockBinary k B` secrets
(`k ≥ 1, B ≥ 2, k * B = n`): eliminates the dependent last coordinate of each block over `ℤ_q`
with unchanged sample count `m` and unchanged error `xe` (`B = 2` reduces to uniform binary
`.uniform 0 1` on `k` coordinates; `B ≥ 3` reduces dimension to `k * (B - 1)`). -/
def blockBinaryCertParams (p : LWEParams) : Option LWEParams :=
  match p.xs with
  | .blockBinary numBlocks blockLen =>
    if numBlocks == 0 || blockLen < 2 || numBlocks * blockLen != p.n || numBlocks ≥ p.n then none
    else if blockLen == 2 then
      some { p with n := numBlocks, xs := .uniform 0 1 }
    else
      some { p with n := numBlocks * (blockLen - 1), xs := .blockBinary numBlocks (blockLen - 1) }
  | _ => none

/-- Effective sample count for primal embedding: `m + n` if `xs ≤ xe` (Bai-Galbraith),
otherwise `m`. Returns `none` when `p.m = none`. -/
def primalMaxDim (p : LWEParams) (prec : Nat := defaultPrec) : Option Nat :=
  match p.m with
  | none => none
  | some m => some (if xsLeXe p prec then m + p.n else m)

/-- Sample amplification via `k`-sparse `±1` combinations of `m` samples,
matching `LWEParameters.amplify_m`. Returns `some (k, amplifiedParams)` where
`C(m, k) * 2^k - 1 ≥ targetM` and `σ_e' = √k · σ_e`. -/
def amplifyM (p : LWEParams) (targetM : Nat) (prec : Nat := defaultPrec) :
    Option (Nat × LWEParams) :=
  match p.m with
  | none => some (1, p)
  | some m =>
    if targetM ≤ m then some (1, p)
    else if p.xe.mean m != 0 then none
    else
      let maxK := Nat.log2 targetM + 2
      let rec findK (k : Nat) : Option Nat :=
        if k > maxK ∨ k > m then none
        else
          let cap := choose m k * (2 ^ k)
          if cap > targetM then some k
          else findK (k + 1)
      termination_by maxK + 1 - k
      match findK 1 with
      | none => none
      | some k =>
        let se := p.xe.stddevInterval m prec
        let newStd := Interval.mulRound (Interval.sqrtRat (k : Rat) prec) se prec
        -- Use upper bound of newStd for conservative soundness in amplification
        let newXe := NoiseDist.discreteGaussian newStd.hi 0
        some (k, { p with xe := newXe, m := some targetM })

end LWEParams

/-! ### Standard Cryptographic Parameter Sets (matching `lattice-estimator/estimator/schemes.py`) -/

namespace Schemes

def Kyber512 : LWEParams :=
  { n := 512, q := 3329, xs := .centeredBinomial 3, xe := .centeredBinomial 3,
    m := some 512, tag := "Kyber 512" }

def Kyber768 : LWEParams :=
  { n := 768, q := 3329, xs := .centeredBinomial 2, xe := .centeredBinomial 2,
    m := some 768, tag := "Kyber 768" }

def Kyber1024 : LWEParams :=
  { n := 1024, q := 3329, xs := .centeredBinomial 2, xe := .centeredBinomial 2,
    m := some 1024, tag := "Kyber 1024" }

def LightSaber : LWEParams :=
  { n := 512, q := 8192, xs := .centeredBinomial 5, xe := NoiseDist.uniformMod 8,
    m := some 512, tag := "LightSaber" }

def Saber : LWEParams :=
  { n := 768, q := 8192, xs := .centeredBinomial 4, xe := NoiseDist.uniformMod 8,
    m := some 768, tag := "Saber" }

def FireSaber : LWEParams :=
  { n := 1024, q := 8192, xs := .centeredBinomial 3, xe := NoiseDist.uniformMod 8,
    m := some 1024, tag := "FireSaber" }

def Frodo640 : LWEParams :=
  { n := 640, q := 32768, xs := .discreteGaussian (28 / 10), xe := .discreteGaussian (28 / 10),
    m := some (640 + 16), tag := "Frodo640" }

def Frodo976 : LWEParams :=
  { n := 976, q := 65536, xs := .discreteGaussian (23 / 10), xe := .discreteGaussian (23 / 10),
    m := some (976 + 16), tag := "Frodo976" }

def Frodo1344 : LWEParams :=
  { n := 1344, q := 65536, xs := .discreteGaussian (14 / 10), xe := .discreteGaussian (14 / 10),
    m := some (1344 + 16), tag := "Frodo1344" }

def TFHE630 : LWEParams :=
  { n := 630, q := 2 ^ 32, xs := NoiseDist.binary,
    xe := .discreteGaussian (2 ^ 17 : Nat),
    m := none, tag := "TFHE630" }

def TFHE1024 : LWEParams :=
  { n := 1024, q := 2 ^ 32, xs := NoiseDist.binary,
    xe := .discreteGaussian (2 ^ 7 : Nat),
    m := none, tag := "TFHE1024" }

def TFHErs_LWE : LWEParams :=
  { n := 918, q := 2 ^ 64, xs := NoiseDist.binary,
    xe := .tUniform 45,
    m := none, tag := "TFHErs_LWE" }

def TFHErs_RLWE : LWEParams :=
  { n := 2048, q := 2 ^ 64, xs := NoiseDist.binary,
    xe := .tUniform 17,
    m := none, tag := "TFHErs_RLWE" }

def CHHS_2048_38 : LWEParams :=
  { n := 2048, q := 2 ^ 38, xs := .sparseTernary 32 32,
    xe := .discreteGaussianAlpha (8 / (2 ^ 38 : Rat)) (2 ^ 38),
    m := none, tag := "CHHS_2048_38" }

def CHHS_4096_67 : LWEParams :=
  { n := 4096, q := 2 ^ 67, xs := .sparseTernary 32 32,
    xe := .discreteGaussianAlpha (8 / (2 ^ 67 : Rat)) (2 ^ 67),
    m := none, tag := "CHHS_4096_67" }

def HElib120_1024 : LWEParams :=
  { n := 1024, q := 2 ^ 38, xs := .sparseTernary 32 32,
    xe := .discreteGaussian (32 / 10),
    m := none, tag := "HElib120_1024" }

def HESv11_1024_ternary : LWEParams :=
  { n := 1024, q := 2 ^ 27, xs := NoiseDist.uniformMod 3,
    xe := .discreteGaussian 3,
    m := some 1024, tag := "HESv11ternary" }

/-! #### RLWE / MLWE FHE Parameter Sets (from `ePrint 2026/366` / `enhanced_lattice-estimator`) -/

def EC25_Q_13 : LWEParams :=
  LWEParams.mkRLWE (2 ^ 13) (2 ^ 55) (.sparseTernary 15 16) (.discreteGaussian (319 / 100)) none "ec25_q_13"

def EC25_Q_14 : LWEParams :=
  LWEParams.mkRLWE (2 ^ 14) (2 ^ 100) (.sparseTernary 15 16) (.discreteGaussian (319 / 100)) none "ec25_q_14"

def C25_Param_15 : LWEParams :=
  LWEParams.mkRLWE (2 ^ 15) (2 ^ 767) (.sparseTernary 96 96) (.discreteGaussian (319 / 100)) none "c25_param_15"

def EC24_Param_14_256 : LWEParams :=
  LWEParams.mkRLWE (2 ^ 14) (2 ^ 424) (.sparseTernary 128 128) (.discreteGaussian (319 / 100)) none "ec24_param_14_256"

def CCS23_Param_15 : LWEParams :=
  LWEParams.mkRLWE (2 ^ 15) (2 ^ 680) (.sparseTernary 64 64) (.discreteGaussian (319 / 100)) none "ccs23_param_15"

def C25_Param_16 : LWEParams :=
  LWEParams.mkRLWE (2 ^ 16) (2 ^ 1553) (.sparseTernary 96 96) (.discreteGaussian (319 / 100)) none "c25_param_16"

def EC24_Param_16_192 : LWEParams :=
  LWEParams.mkRLWE (2 ^ 16) (2 ^ 1555) (.sparseTernary 96 96) (.discreteGaussian (319 / 100)) none "ec24_param_16_192"

def CCS23_Param_16 : LWEParams :=
  LWEParams.mkRLWE (2 ^ 16) (2 ^ 1000) (.sparseTernary 64 64) (.discreteGaussian (319 / 100)) none "ccs23_param_16"

def EC22_Param_16_1200 : LWEParams :=
  LWEParams.mkRLWE (2 ^ 16) (2 ^ 1200) (.sparseTernary 128 128) (.discreteGaussian (319 / 100)) none "ec22_param_16_1200"

def EC22_Param_16_1600 : LWEParams :=
  LWEParams.mkRLWE (2 ^ 16) (2 ^ 1600) (.sparseTernary 128 128) (.discreteGaussian (319 / 100)) none "ec22_param_16_1600"

def CP19_128_8192_h64 : LWEParams :=
  LWEParams.mkRLWE (2 ^ 13) (2 ^ 111) (.sparseTernary 32 32) (.discreteGaussian (319 / 100)) none "cp19_128_8192_h64"

/-! #### Homomorphic Encryption Standard (HEStd) RLWE Presets (`ternary`, `σ = 3.19`) -/

def HEStd128_1024 : LWEParams :=
  LWEParams.mkRLWE 1024 (2 ^ 27) NoiseDist.ternary (.discreteGaussian (319 / 100)) none "HEStd128_1024"

def HEStd128_2048 : LWEParams :=
  LWEParams.mkRLWE 2048 (2 ^ 54) NoiseDist.ternary (.discreteGaussian (319 / 100)) none "HEStd128_2048"

def HEStd128_4096 : LWEParams :=
  LWEParams.mkRLWE 4096 (2 ^ 109) NoiseDist.ternary (.discreteGaussian (319 / 100)) none "HEStd128_4096"

def HEStd128_8192 : LWEParams :=
  LWEParams.mkRLWE 8192 (2 ^ 218) NoiseDist.ternary (.discreteGaussian (319 / 100)) none "HEStd128_8192"

def HEStd128_16384 : LWEParams :=
  LWEParams.mkRLWE 16384 (2 ^ 438) NoiseDist.ternary (.discreteGaussian (319 / 100)) none "HEStd128_16384"

def HEStd128_32768 : LWEParams :=
  LWEParams.mkRLWE 32768 (2 ^ 881) NoiseDist.ternary (.discreteGaussian (319 / 100)) none "HEStd128_32768"

/-! #### HomomorphicEncryption.org 2024 Security Guidelines (`ePrint 2024/463`, Tables 5.2 & 5.3) -/

def HEStd24_128_1024_T : LWEParams :=
  LWEParams.mkRLWE 1024 (2 ^ 26) NoiseDist.ternary (.discreteGaussian (319 / 100)) none "HEStd24_128_1024_T"

def HEStd24_128_1024_G : LWEParams :=
  LWEParams.mkRLWE 1024 (2 ^ 28) (.discreteGaussian (319 / 100)) (.discreteGaussian (319 / 100)) none "HEStd24_128_1024_G"

def HEStd24_128_2048_T : LWEParams :=
  LWEParams.mkRLWE 2048 (2 ^ 53) NoiseDist.ternary (.discreteGaussian (319 / 100)) none "HEStd24_128_2048_T"

def HEStd24_128_4096_T : LWEParams :=
  LWEParams.mkRLWE 4096 (2 ^ 106) NoiseDist.ternary (.discreteGaussian (319 / 100)) none "HEStd24_128_4096_T"

def HEStd24_128_8192_T : LWEParams :=
  LWEParams.mkRLWE 8192 (2 ^ 214) NoiseDist.ternary (.discreteGaussian (319 / 100)) none "HEStd24_128_8192_T"

def HEStd24_192_2048_T : LWEParams :=
  LWEParams.mkRLWE 2048 (2 ^ 36) NoiseDist.ternary (.discreteGaussian (319 / 100)) none "HEStd24_192_2048_T"

def HEStd24_256_2048_T : LWEParams :=
  LWEParams.mkRLWE 2048 (2 ^ 27) NoiseDist.ternary (.discreteGaussian (319 / 100)) none "HEStd24_256_2048_T"

/-- `2024/463` Table 5.3 CGGI 128-bit preset (`n=630, q=2^64, binary, σ ≈ 2^{50.5}`). -/
def HEStd24_CGGI_128_630 : LWEParams :=
  { n := 630, q := 2 ^ 64, xs := NoiseDist.binary,
    xe := .discreteGaussian (((2 ^ 50 : Nat) : Rat) * (14142 / 10000)),
    m := none, tag := "HEStd24_CGGI_128_630" }

/-! #### NIST FIPS 203 (ML-KEM) & FIPS 204 (ML-DSA) MLWE Presets -/

def ML_KEM_512 : LWEParams :=
  LWEParams.mkMLWE 256 2 3329 (.centeredBinomial 3) (.centeredBinomial 3) (some 512) "ML-KEM-512"

def ML_KEM_768 : LWEParams :=
  LWEParams.mkMLWE 256 3 3329 (.centeredBinomial 2) (.centeredBinomial 2) (some 768) "ML-KEM-768"

def ML_KEM_1024 : LWEParams :=
  LWEParams.mkMLWE 256 4 3329 (.centeredBinomial 2) (.centeredBinomial 2) (some 1024) "ML-KEM-1024"

def ML_DSA_44 : LWEParams :=
  LWEParams.mkMLWE 256 4 8380417 (.uniform (-2) 2) (.uniform (-2) 2) (some 1024) "ML-DSA-44"

def ML_DSA_65 : LWEParams :=
  LWEParams.mkMLWE 256 5 8380417 (.uniform (-4) 4) (.uniform (-4) 4) (some 1536) "ML-DSA-65"

def ML_DSA_87 : LWEParams :=
  LWEParams.mkMLWE 256 7 8380417 (.uniform (-2) 2) (.uniform (-2) 2) (some 2048) "ML-DSA-87"

def Kyber512_MLWE : LWEParams :=
  LWEParams.mkMLWE 256 2 3329 (.centeredBinomial 3) (.centeredBinomial 3) (some 512) "Kyber 512 (MLWE)"

def TFHErs_RLWE_Structured : LWEParams :=
  LWEParams.mkRLWE 2048 (2 ^ 64) NoiseDist.binary (.tUniform 17) none "TFHErs_RLWE (Ring)"

def allSchemes : List (String × LWEParams) :=
  [ ("Kyber512", Kyber512)
  , ("Kyber512_MLWE", Kyber512_MLWE)
  , ("Kyber768", Kyber768)
  , ("Kyber1024", Kyber1024)
  , ("ML_KEM_512", ML_KEM_512)
  , ("ML_KEM_768", ML_KEM_768)
  , ("ML_KEM_1024", ML_KEM_1024)
  , ("ML_DSA_44", ML_DSA_44)
  , ("ML_DSA_65", ML_DSA_65)
  , ("ML_DSA_87", ML_DSA_87)
  , ("LightSaber", LightSaber)
  , ("Saber", Saber)
  , ("FireSaber", FireSaber)
  , ("Frodo640", Frodo640)
  , ("Frodo976", Frodo976)
  , ("Frodo1344", Frodo1344)
  , ("TFHE630", TFHE630)
  , ("TFHE1024", TFHE1024)
  , ("TFHErs_LWE", TFHErs_LWE)
  , ("TFHErs_RLWE", TFHErs_RLWE)
  , ("TFHErs_RLWE_Structured", TFHErs_RLWE_Structured)
  , ("HEStd128_1024", HEStd128_1024)
  , ("HEStd128_2048", HEStd128_2048)
  , ("HEStd128_4096", HEStd128_4096)
  , ("HEStd128_8192", HEStd128_8192)
  , ("HEStd128_16384", HEStd128_16384)
  , ("HEStd128_32768", HEStd128_32768)
  , ("HEStd24_128_1024_T", HEStd24_128_1024_T)
  , ("HEStd24_128_1024_G", HEStd24_128_1024_G)
  , ("HEStd24_128_2048_T", HEStd24_128_2048_T)
  , ("HEStd24_128_4096_T", HEStd24_128_4096_T)
  , ("HEStd24_128_8192_T", HEStd24_128_8192_T)
  , ("HEStd24_192_2048_T", HEStd24_192_2048_T)
  , ("HEStd24_256_2048_T", HEStd24_256_2048_T)
  , ("HEStd24_CGGI_128_630", HEStd24_CGGI_128_630)
  , ("CHHS_2048_38", CHHS_2048_38)
  , ("CHHS_4096_67", CHHS_4096_67)
  , ("HElib120_1024", HElib120_1024)
  , ("HESv11_1024_ternary", HESv11_1024_ternary)
  , ("ec25_q_13", EC25_Q_13)
  , ("ec25_q_14", EC25_Q_14)
  , ("c25_param_15", C25_Param_15)
  , ("c25_param_16", C25_Param_16)
  , ("ec24_param_14_256", EC24_Param_14_256)
  , ("ec24_param_16_192", EC24_Param_16_192)
  , ("ccs23_param_15", CCS23_Param_15)
  , ("ccs23_param_16", CCS23_Param_16)
  , ("ec22_param_16_1200", EC22_Param_16_1200)
  , ("ec22_param_16_1600", EC22_Param_16_1600)
  , ("cp19_128_8192_h64", CP19_128_8192_h64)
  ]

end Schemes

end FormalProof4FHE.LWE.Estimator
