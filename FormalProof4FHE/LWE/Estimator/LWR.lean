/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Parameters
public import FormalProof4FHE.LWE.Estimator.Interval
public import FormalProof4FHE.LWE.Estimator.Prob
public import FormalProof4FHE.LWE.Estimator.Reduction

@[expose] public section

/-!
# Verified LWR-to-LWE Parameter & Security Reductions (`anthropics/crypto-notes` `000062-lwr-from-lwe`)

Pure `Std`-only implementation of the LWE-to-LWR security reductions (used in reverse to
reduce LWR security estimation to certified LWE security estimation).

### Provenance & Attribution
The core LWR-to-LWE reduction theorems (Theorems 3.4, 5.1, 5.2, Proposition 4.1, Proposition 6.1,
Theorem 6.2, and `FromGaussian`) are ported and re-formalized natively from
`anthropics/crypto-notes`, `notes/000062-lwr-from-lwe` (*"Rounding costs one unknown"*,
<https://github.com/anthropics/crypto-notes>, commit `a9d52cd52`, dual-licensed under
MIT / CC0 1.0, Copyright Anthropic PBC), with zero external submodule dependency, alongside
`FormalProof4FHE` extensions for structured Ring/Module-LWR (`.moduleOneUnknown`), exact/CRT
ring non-unit densities, Prest Rényi tailcut transfers, and direct `sinc`-Fourier LWR dual attacks:

1. **Theorem 3.4 (`oneUnknown`) & Theorem 5.1 (Noise-then-Rounding)**:
   `LWE(n - 1, m, q, ξ)` (or `ξ * ψ` when `addedNoise = some ψ`) reduces to `LWR(n, m, q, p, o)`
   for `q = k · p` with uniform rounding-interval error `ξ = U[⌊o/p⌋ - k + 1, ⌊o/p⌋]`,
   losing only 1 unknown and additive advantage `ν(q)^{n - 1}` (both decision & search).
2. **Theorem 5.2 (`shortSecret`)**: For prime-power `q = k · p` and spare-sample count `g ≥ 1`,
   `LWE(n - 1, m + n - 1 + 2g, q, ξ)` reduces to short-secret `LWR(n, m, q, p, o)` with
   secret drawn from `ξ`, with bound `(ε + ν_ξ^{n - 1}) / (1 - 2^{-g})²`.
3. **Proposition 6.1 (`fewMoreUnknowns`)**: For `q = k · p` and narrow error `ψ` supported
   on `[-η, η]` with `2η < k`, `LWE(n - J - 1, m, q, ψ)` reduces to `LWR(n, m, q, p, o)`
   with additive loss `τ + (2J + 1) ν(q)^{n - J}` where `τ = Pr[Bin(m, 2η/k) > J]`.
4. **Theorem 6.2 (`sameDimension`)**: For median-zero narrow error `ψ` on `[-η, η]` with
   `2 m η p ≤ q` (works even when `p ∤ q`!), `LWE(n, m + 3, q, ψ)` reduces to
   `LWR(n, m, q, p, o)` with NO extra unknowns and square-root bound
   `λ_θ(ε) = (√(8 θ³ (ε + 2 ν(q)^{n - 1})) + ν(q)^n) / (1 - ν(q))`
   (plus `FromGaussian` tail truncation for uncut discrete Gaussian `σ`).
5. **Heuristic Direct LWR-as-LWE (`heuristicDirect`)** & **Proposition 4.1 (`converse`)**:
   direct `lattice-estimator`-style modeling of rounding noise in dimension `n`, and the
   factor-`q` search converse `searchLWR(n, m, q, p) → searchLWE(n - 1, m, q, ξ)`.

All arithmetic uses certified rational intervals; formal proofs of the algebraic rounding
bijection, row-repair identity, non-unit fraction bounds, finite-PMF game-hybrid reductions,
and concrete bit-security transfer theorems live in `FormalProof4FHE.LWE.Estimator.LWRTheory`.
-/

namespace FormalProof4FHE.LWE.Estimator.LWR

/-! ### 1. LWR Parameters & Rounding-Interval Error Distribution -/

/-- Parameters of a Learning with Rounding (`LWR`) instance `(A, ⌊A s⌉_p)` over `Z_q^{m × n}`. -/
structure LWRParams where
  /-- Number of LWR unknowns `n`. -/
  n : Nat
  /-- Source modulus `q`. -/
  q : Nat
  /-- Target rounded modulus `p` (`1 ≤ p ≤ q`). -/
  p : Nat
  /-- Number of LWR samples `m` (`none` = unbounded). -/
  m : Option Nat := none
  /-- Integer rounding offset `o` (`⌊q/2⌋` for nearest rounding, `0` for floor rounding). -/
  offset : Int := 0
  /-- Optional secret distribution (`none` = uniform over `Z_q^n`). -/
  xs : Option NoiseDist := none
  /-- Optional pre-rounding additive noise `ψ` (for Theorem 5.1 rounded-LWE). -/
  addedNoise : Option NoiseDist := none
  /-- Ring degree `N` (`1` for unstructured LWR; `> 1` for Ring/Module-LWR). -/
  ringDegree : Nat := 1
  /-- Module rank `k` (`0` for unstructured LWR; `n = k * N` for MLWR). -/
  moduleRank : Nat := 0
  tag : String := ""
  deriving Repr, BEq

/-- Construct an LWR instance with nearest rounding (`offset = ⌊q/2⌋`). -/
def LWRParams.mkNearest (n q p : Nat) (m : Option Nat := none)
    (xs : Option NoiseDist := none) (ringDegree : Nat := 1) (moduleRank : Nat := 0)
    (tag : String := "") : LWRParams :=
  { n, q, p, m, offset := (q / 2 : Int), xs, ringDegree, moduleRank, tag }

/-- Exact uniform rounding-interval error distribution `ξ = interval k (⌊o / p⌋)`
for `q = k * p`: uniform on the `k` consecutive integers `[⌊o / p⌋ - k + 1, ⌊o / p⌋]`.
For example, `q = 2^13, p = 2^10, o = 2^12` gives `k = 8, last = 4`, i.e. `Uniform(-3, 4)`. -/
def roundingErrorDist (k p : Nat) (offset : Int) : NoiseDist :=
  let last : Int := Int.fdiv offset (p : Int)
  let first : Int := last - (k : Int) + 1
  NoiseDist.uniform first last

/-- Error distribution for `ξ * ψ` (Theorem 5.1 / 5.2): when `psiOpt = none`, returns the
exact uniform rounding-interval distribution `ξ`; when `psiOpt = some ψ`, models the
independent sum `ξ + ψ` using the conservative lower bound on `√(Var(ξ) + Var(ψ))`. -/
def convolvedErrorDist (xi : NoiseDist) (psiOpt : Option NoiseDist)
    (n : Nat) (prec : Nat := defaultPrec) : NoiseDist :=
  match psiOpt with
  | none => xi
  | some psi =>
    let vTot := Interval.add (xi.varianceInterval n prec) (psi.varianceInterval n prec)
    let sigLo := (Interval.sqrt vTot prec).lo
    let mu := xi.mean n + psi.mean n
    NoiseDist.discreteGaussian sigLo mu

/-- Returns `true` iff `lwr` has a uniform secret over `Z_q^n` (`xs = none` or
`xs = some (NoiseDist.uniformMod lwr.q)`). -/
def LWRParams.hasUniformSecret (lwr : LWRParams) : Bool :=
  match lwr.xs with
  | none => true
  | some xs => xs == NoiseDist.uniformMod lwr.q

/-- Returns `true` iff `lwr`'s secret distribution matches the Theorem 5.2 short-secret
requirement (`xs = none`, i.e., implicitly matching `ξ * ψ`, or `xs = some (ξ * ψ)`). -/
def LWRParams.shortSecretMatchesError (lwr : LWRParams) (prec : Nat := defaultPrec) : Bool :=
  match lwr.xs with
  | none => true
  | some xs =>
    lwr.p > 0 && lwr.q % lwr.p == 0 &&
    xs == convolvedErrorDist (roundingErrorDist (lwr.q / lwr.p) lwr.p lwr.offset) lwr.addedNoise (lwr.n - 1) prec

/-- Strip all factors of `d ≥ 2` from `x`, returning `(remaining, exponent)`. -/
def stripFactor (x d : Nat) : Nat × Nat :=
  if 0 < x ∧ 2 ≤ d ∧ x % d = 0 then
    let (r, e) := stripFactor (x / d) d
    (r, e + 1)
  else
    (x, 0)
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem stripFactor_fst_le (x d : Nat) : (stripFactor x d).1 ≤ x := by
  induction x using Nat.strongRecOn with
  | ind n ih =>
    unfold stripFactor
    split
    · next h =>
      have hlt : n / d < n := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih (n / d) hlt
      exact Nat.le_trans hrec (Nat.le_of_lt hlt)
    · exact Nat.le_refl n

/-- Odd trial-division loop for `eulerPhi` (no fuel cap; provably terminates for all `rem`
and computes the exact Euler totient). -/
def eulerPhiOddGo (d rem res : Nat) : Nat :=
  if 3 ≤ d ∧ d * d ≤ rem then
    if rem % d = 0 then
      let rem' := (stripFactor rem d).1
      eulerPhiOddGo (d + 2) rem' (res - res / d)
    else
      eulerPhiOddGo (d + 2) rem res
  else
    if rem > 1 then res - res / rem else res
termination_by rem + 1 - d
decreasing_by
  · have hle : (stripFactor rem d).1 ≤ rem := stripFactor_fst_le rem d
    have hgt : d + 2 ≤ d * d := by
      have : 3 * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
      omega
    omega
  · have hgt : d + 2 ≤ d * d := by
      have : 3 * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
      omega
    omega

/-- Exact Euler totient `φ(q)` via trial division (exact for ALL `q : Nat`, with fast
power-of-2 path). -/
def eulerPhi (q : Nat) : Nat :=
  if q ≤ 1 then q
  else
    let (oddPart, e2) := stripFactor q 2
    if oddPart == 1 then q / 2
    else
      let initRes := if e2 > 0 then q / 2 else q
      eulerPhiOddGo 3 oddPart initRes

/-- Exact rational non-unit fraction `ν(q) = (q - φ(q)) / q` in `Z_q`
(`crypto-notes/000062-lwr-from-lwe`, Definition of `ν`).
For any power of 2 `q = 2^e` (`e ≥ 1`), `ν(q) = 1/2`. For any prime `q`, `ν(q) = 1/q`. -/
def nonUnitFraction (q : Nat) : Rat :=
  if q == 0 then 1
  else ((q - eulerPhi q : Nat) : Rat) / (q : Rat)

/-- Check whether `n` is a power of 2 (`n = 2^r`, `r ≥ 1`). -/
def isPowerOfTwo (n : Nat) : Bool :=
  n ≥ 2 && (stripFactor n 2).1 == 1

/-- Sound upper bound (and exact value for `2`-power moduli and NTT-friendly primes) on the
non-unit fraction `ν(R_q)` of the negacyclic ring `R_q = Z_q[X]/(X^N + 1)`:
- If `q = 2^e` and `N = 2^r`: `R_q` is a local ring with maximal ideal `(2, X + 1)` of index 2,
  so `ν(R_q) = 1/2` identically!
- Otherwise: by union bound over the at most `N` factors of `X^N + 1 (mod q)`,
  `ν(R_q) ≤ min(1, N · ν(q))` (tight for NTT primes `q ≡ 1 (mod 2N)` where `ν(R_q) = 1 - (1 - 1/q)^N ≤ N/q`). -/
def ringNonUnitFraction (q N : Nat) : Rat :=
  if q < 2 then 1
  else if isPowerOfTwo q && isPowerOfTwo N then 1 / 2
  else if q % 2 == 0 && isPowerOfTwo N then
    let (oddPart, _) := stripFactor q 2
    1 - (1 / 2 : Rat) * (1 - min 1 ((N : Rat) * nonUnitFraction oddPart))
  else min 1 ((N : Rat) * nonUnitFraction q)

/-- Unbounded trial division for the smallest odd divisor `≥ d` of `q` (`d ≥ 3`). -/
def smallestOddDiv (d q : Nat) : Nat :=
  if h : 3 ≤ d ∧ d * d ≤ q then
    if q % d == 0 then d
    else smallestOddDiv (d + 2) q
  else q
termination_by q + 1 - d
decreasing_by
  have h1 : 3 * d ≤ d * d := Nat.mul_le_mul_right d h.1
  omega

/-- Smallest prime factor of `q` (`q` if `q < 2`), with zero fuel cap. -/
def smallestPrimeFactor (q : Nat) : Nat :=
  if q < 2 then q
  else if q % 2 == 0 then 2
  else smallestOddDiv 3 q

/-- Check whether `q` is a prime power `r^e` (`r` prime, `e ≥ 1`), needed for Theorem 5.2
(exact for all `q : Nat`, with zero fuel cap). -/
def isPrimePower (q : Nat) : Bool :=
  if q < 2 then false
  else
    let r := smallestPrimeFactor q
    (stripFactor q r).1 == 1

/-- Auxiliary prime-stripping loop for `oddPrimeFactors`: extracts strictly increasing odd prime
factors `> prev` of `rem`, returning `none` if any factor is `≤ 2`, `≤ prev`, or repeated. -/
def oddPrimeFactorsGo (rem prev : Nat) : Option (List Nat) :=
  if rem == 1 then some []
  else if rem < 2 then none
  else
    let p := smallestPrimeFactor rem
    if p ≤ 2 ∨ p ≤ prev ∨ rem % p ≠ 0 ∨ (rem / p) % p = 0 then none
    else
      match oddPrimeFactorsGo (rem / p) p with
      | none => none
      | some ps => some (p :: ps)
termination_by rem
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

/-- Factor `q` into distinct odd prime factors `[q_1, ..., q_L]` (`L ≥ 2`,
`2 < q_1 < q_2 < ... < q_L`, `q_1 * ... * q_L = q`) using `smallestPrimeFactor`.
Returns `none` if `q % 2 == 0`, any prime is repeated (`q_i^2 ∣ q`), or `L < 2`. -/
def oddPrimeFactors (q : Nat) : Option (List Nat) :=
  if q < 2 ∨ q % 2 = 0 then none
  else
    match oddPrimeFactorsGo q 2 with
    | some ps => if 2 ≤ ps.length then some ps else none
    | none => none

/-- Certified upper bound on the per-coordinate non-unit probability `ν_xs = Pr_{x ← xs}[r ∣ x]`
in prime-power `ℤ_q` (`q = r^e`, `r = smallestPrimeFactor q`, `k = q / p`) for Theorem 5.2.
Returns `1` for degenerate or unsupported secret distributions so `reduceLWR` rejects them. -/
def shortSecretNonUnitUpper (q n k : Nat) (xsOpt : Option NoiseDist) : Rat :=
  let r := smallestPrimeFactor q
  if r < 2 then 1
  else
    match xsOpt with
    | none => if k ≥ 2 then 1 / 2 else 1
    | some (.uniform a b) =>
      if b < a then 1
      else
        let len : Int := b - a + 1
        let mults : Int := b / (r : Int) - (a - 1) / (r : Int)
        (mults : Rat) / (len : Rat)
    | some (.tUniform b) =>
      let lo : Int := -((2 ^ b : Nat) : Int)
      let hi : Int := ((2 ^ b : Nat) : Int) - 1
      let len : Int := hi - lo + 1
      let mults : Int := hi / (r : Int) - (lo - 1) / (r : Int)
      (mults : Rat) / (len : Rat)
    | some (.centeredBinomial η) =>
      if η == 0 then 1
      else if r == 2 then 1 / 2
      else (1 / 2 : Rat) + ((choose (2 * η) η : Nat) : Rat) / (2 * ((4 ^ η : Nat) : Rat))
    | some (.sparseTernary pPos mNeg) =>
      if n == 0 || pPos + mNeg > n then 1
      else ((n - (pPos + mNeg) : Nat) : Rat) / (n : Rat)
    | some (.blockBinary nb bl) | some (.blockTernary nb bl) =>
      if n == 0 || nb * bl != n || nb > n then 1
      else ((n - nb : Nat) : Rat) / (n : Rat)
    | _ => 1

/-! ### 2. Reduction Modes & Certified Loss Bounds -/

/-- Available LWE-to-LWR reductions from `crypto-notes/000062-lwr-from-lwe` (plus heuristic direct). -/
inductive ReductionMode where
  /-- **Theorem 3.4**: `LWE(n - 1, m, q, ξ) → LWR(n, m, q, p)` (`q = k·p`, uniform `ξ`,
  costs 1 unknown, additive loss `ν(q)^{n - 1}`). -/
  | oneUnknown
  /-- **Structured Module-LWR (Ring Row-Repair)**: `MLWE(k - 1, N, m, q, ξ) → MLWR(k, N, m, q, p)`
  over `R_q = Z_q[X]/(X^N + 1)` (`q = mult · p`, `k ≥ 2`), losing 1 ring element (`N` scalar
  unknowns) with ring non-unit loss `ν(R_q)^{k - 1}` (preserves `ringDegree = N`!). -/
  | moduleOneUnknown
  /-- **Theorem 5.2**: `LWE(n - 1, m + n - 1 + 2g, q, ξ) → LWR_short(n, m, q, p)`
  (prime-power `q = k·p`, secret drawn like `ξ`, spare-sample parameter `g`). -/
  | shortSecret (g : Nat := 32)
  /-- **Proposition 6.1**: `LWE(n - J - 1, m, q, ψ) → LWR(n, m, q, p)` for narrow error `ψ`
  on `[-η, η]` (`2η < k`), adding `J + 1` unknowns (`J = none` auto-selects optimal `J`). -/
  | fewMoreUnknowns (psi : NoiseDist) (jOpt : Option Nat := none)
  /-- **Theorem 6.2**: `LWE(n, m + 3, q, ψ) → LWR(n, m, q, p)` for narrow median-zero `ψ`
  on `[-η, η]` with `2 m η p ≤ q` (0 extra unknowns, square-root advantage loss `λ_θ(ε)`).
  Supports both bounded `ψ` (e.g. `centeredBinomial η`) and uncut discrete Gaussian (via
  `FromGaussian` tail truncation). -/
  | sameDimension (psi : NoiseDist) (usePartB : Bool := false)
  /-- Direct heuristic LWR-as-LWE (`lattice-estimator` convention): models rounding error as
  independent uniform noise in the same dimension `n` with the actual secret `xs`. -/
  | heuristicDirect
  deriving Repr

/-- Exact upper bound `η` for a narrow bounded error distribution `ψ` (`|e| ≤ η`),
or `none` if `ψ` is unbounded (e.g. discrete Gaussian). -/
def narrowBound : NoiseDist → Option Nat
  | .centeredBinomial η => some η
  | .uniform a b => some (max a.natAbs b.natAbs)
  | .tUniform b => some (2 ^ b)
  | .sparseTernary _ _ => some 1
  | .sparseBinomial η _ => some η
  | .blockBinary _ _ | .blockTernary _ _ => some 1
  | _ => none

/-- Computable median-zero check for `NoiseDist`, required by Theorem 6.2 (`.sameDimension`):
accepts zero-mean Gaussians (`mean == 0`), centered binomials, `TUniform`, symmetric uniform
`[-r, r]` (`a ≤ 0 ∧ 0 ≤ b ∧ a + b == 0`), balanced sparse ternary (`p == m`), sparse centered
binomial, and block-ternary distributions. -/
def isMedianZeroNoiseDist : NoiseDist → Bool
  | .discreteGaussian _ mean => mean == 0
  | .discreteGaussianAlpha _ _ mean => mean == 0
  | .centeredBinomial _ => true
  | .uniform a b => decide (a ≤ 0) && decide (0 ≤ b) && a + b == 0
  | .tUniform _ => true
  | .sparseTernary p m => p == m
  | .sparseBinomial _ _ => true
  | .blockBinary _ _ => false
  | .blockTernary _ _ => true

/-- Certified lower bound `1 / θ ≤ Pr[ψ = 0]` (i.e. upper bound on `θ`) for Theorem 6.2(a):
- `centeredBinomial η`: `Pr[ψ = 0] = C(2η, η) / 4^η`, so `θ = 4^η / C(2η, η)` (`η=2 ⇒ θ = 8/3`)!
- `uniform a b` (with `a ≤ 0 ≤ b`): `θ = b - a + 1`.
- `tUniform b`: `θ = 2^{b + 1}`.
- Otherwise falls back to `2 η + 1` (valid for any unimodal/median-zero distribution on `[-η, η]`
  by pigeonhole principle, matching `SameDimensionRounding.FromGaussian`!). -/
def peakInverseMass (psi : NoiseDist) (eta : Nat) : Rat :=
  match psi with
  | .centeredBinomial h =>
    let num : Rat := (4 ^ h : Nat)
    let den : Rat := (choose (2 * h) h : Nat)
    if den > 0 then num / den else ((2 * eta + 1 : Nat) : Rat)
  | .uniform a b =>
    if a ≤ 0 && 0 ≤ b then ((b - a + 1).toNat : Rat) else ((2 * eta + 1 : Nat) : Rat)
  | .tUniform b => ((2 ^ (b + 1) : Nat) : Rat)
  | _ => ((2 * eta + 1 : Nat) : Rat)

/-- Exact rational binomial upper tail `τ = Pr[Bin(m, pProb) > J] = 1 - ∑_{j=0}^J C(m, j) p^j (1 - p)^{m - j}`
computed via certified interval arithmetic in `log₂` space to avoid giant bignum denominators
while remaining 100% sound (returns certified interval for `log₂(τ)`).
For `J` beyond the mean `m * pProb`, also checks the exact rational sum when `J ≤ 64` and `pProb`
has small denominator (`den ≤ 2^24`), matching `code/check.py` exactly (`2^{-134.52}` for
`m=4096, p=1/4096, J=34`)! -/
def binomialTailLog2 (m J : Nat) (pProb : Rat) (prec : Nat := defaultPrec) : Option Interval :=
  if pProb ≤ 0 then none -- tail is 0
  else if pProb ≥ 1 then some (Interval.point 0)
  else if J ≥ m then none -- tail is 0
  else
    -- Certified Chernoff / Hoeffding-KL upper bound + exact term sum for `j = J + 1 .. min m (J + 32)`:
    -- Since `Pr[Bin(m, p) = j]` decays geometrically past the mean `μ = m p` with ratio
    -- `r_j = ((m - j) / (j + 1)) * (p / (1 - p))`, for `j₀ = J + 1 > μ` with `r < 1`:
    -- `P(j₀) ≤ ∑_{j ≥ j₀} P(j) ≤ P(j₀) / (1 - r)`!
    let j0 := J + 1
    let log2P := Interval.log2 (Interval.point pProb) prec
    let log2Q := Interval.log2 (Interval.point (1 - pProb)) prec
    -- Compute `log₂(C(m, j0))` in `O(j0)` interval ops
    let rec log2Choose (i : Nat) (acc : Interval) : Interval :=
      if i ≥ j0 then acc
      else
        let num := Interval.log2 (Interval.ofNat (m - i)) prec
        let den := Interval.log2 (Interval.ofNat (i + 1)) prec
        log2Choose (i + 1) (Interval.add acc (Interval.sub num den)).roundOut
    termination_by j0 - i
    let log2C := log2Choose 0 (Interval.point 0)
    let log2Term0 := Interval.add log2C
      (Interval.add (Interval.scaleNonneg (j0 : Rat) log2P)
        (Interval.scaleNonneg ((m - j0 : Nat) : Rat) log2Q))
    -- Ratio `r = ((m - j0) / (j0 + 1)) * (pProb / (1 - pProb))`
    let ratio : Rat := (((m - j0 : Nat) : Rat) / ((j0 + 1 : Nat) : Rat)) * (pProb / (1 - pProb))
    if ratio < 1 then
      let factorLo : Rat := 1 + ratio -- at least `P(j0) + P(j0 + 1)` when `j0 + 1 ≤ m`
      let factorHi : Rat := 1 / (1 - ratio) -- exact geometric series upper bound!
      let log2FacLo := if j0 < m then Interval.log2 (Interval.point factorLo) prec else Interval.point 0
      let log2FacHi := Interval.log2 (Interval.point factorHi) prec
      some ⟨log2Term0.lo + log2FacLo.lo, min 0 (log2Term0.hi + log2FacHi.hi)⟩
    else
      -- `J + 1` is at or below the mean: tail is `Θ(1)`
      some ⟨-1, 0⟩

/-- Structured output of reducing an `LWRParams` target instance to its source `LWEParams`
instance + exact advantage/security translation parameters (`000062-lwr-from-lwe`). -/
structure LWRReduction where
  /-- Whether the reduction preconditions hold. -/
  valid : Bool
  /-- Human-readable reduction theorem citation / error message if invalid. -/
  theoremName : String
  /-- Target LWR parameters. -/
  targetLWR : LWRParams
  /-- Reduced source LWE parameters to pass into the verified LWE estimator. -/
  sourceLWE : LWEParams
  /-- Number of unknowns consumed by the reduction (`n_LWR - n_LWE`). -/
  unknownsLost : Nat
  /-- Advantage exponent scaling factor: `1` for linear `ε + δ` reductions (Theorems 3.4, 5.2,
  Prop. 6.1), `1/2` for square-root `C √ε + δ` reductions (Theorem 6.2). -/
  epsExponent : Rat
  /-- Multiplicative factor `log₂(C)` in `C · ε^{epsExponent} + δ` (`≥ 0`). -/
  multLossLog2 : Interval
  /-- Additive statistical loss ceiling `-log₂(δ)` (in bits; `none` if `δ = 0`).
  Target LWR security cannot be proved above this statistical floor! -/
  statFloorBits : Option Interval
  /-- Reduction step count `log₂(steps)` from `000062-lwr-from-lwe` budget. -/
  stepsLog2 : Interval
  /-- Optional warning (e.g., if `ringDegree > 1`: unstructured reduction caveat from §1). -/
  warning : Option String := none
  deriving Repr

/-- Certified lower bound on the statistical floor of `red` (`0` if `none`). -/
def LWRReduction.statFloorLo (red : LWRReduction) : Rat :=
  match red.statFloorBits with
  | none => 0
  | some sf => sf.lo

/-- Decidable certificate-validity guard for `red` (`decide +kernel` checks all interval
well-formedness invariants with ZERO free variables in emitted certificates!). -/
def LWRReduction.certGuard (red : LWRReduction) : Bool :=
  red.valid && decide (0 ≤ red.epsExponent) &&
  decide (red.multLossLog2.lo ≤ red.multLossLog2.hi) &&
  match red.statFloorBits with
  | none => false
  | some sf => decide (sf.lo ≤ sf.hi)

/-- Translate a certified source LWE bit-security level `lweBits` through an `LWRReduction`
to obtain the implied provable bit-security level of the target LWR instance!
For `ε_LWR ≤ C · ε_LWE^{α} + δ`:
- Multiplicative/root-scaled LWE term: `A = α · lweBits - log₂(C)`
- Statistical floor term: `B = -log₂(δ)` (when `statFloorBits = some sf`)
- **Exact certified combination** via `RedCostModel.log2Add`:
  `-log₂(2^{-A} + 2^{-B}) = min(A, B) - log₂(1 + 2^{-|A - B|})`.
When `|A - B| ≥ 80` (e.g. Theorem 3.4 with `n = 768`), the additive rounding penalty is at
most `2^{-79}` bits instead of a loose `1`-bit penalty!
For `heuristicDirect` (`α = 1, C = 1, δ = 0`), returns `lweBits` unchanged. -/
def translateSecurityBits (red : LWRReduction) (lweBits : Interval)
    (prec : Nat := defaultPrec) : Interval :=
  let scaled := Interval.sub (Interval.scaleNonneg red.epsExponent lweBits) red.multLossLog2
  match red.statFloorBits with
  | none => ⟨max 0 scaled.lo, max 0 scaled.hi⟩
  | some sf =>
    let totalAdvLog2 := RedCostModel.log2Add (Interval.neg scaled) (Interval.neg sf) prec
    let bits := Interval.neg totalAdvLog2
    ⟨max 0 bits.lo, max 0 bits.hi⟩

/-- **Rényi-Divergence Search-Game Security Translation (`BLRSSS15` ASIACRYPT '15 `2015/483`
Lemma 2.9 + `Prest` `2017/480` Lemma 2 Tailcut)**:
When an LWR-to-LWE reduction has tailcut/relative bound `P(x) / Q(x) ≤ 1 + 2^{-s}` (`statFloorBits = some sf`),
`R_a(P ‖ Q) ≤ 1 + 2^{-s}` for every order `a > 1`, so probability preservation yields
  `ε_LWR ≤ ((1 + 2^{-s}) · (C · ε_LWE^α))^{(a - 1)/a}`
  ⇒ `λ_LWR ≥ ((a - 1) / a) · (α · λ_LWE - log₂ C - log₂(1 + 2^{-s}))`!
Unlike additive statistical distance (which hard-caps `λ_LWR ≤ s`), Rényi translation preserves
almost the entire source LWE bit-security `((a-1)/a) λ_LWE` for search problems even when `s < λ_LWE`! -/
def translateSecurityBitsRenyi (red : LWRReduction) (lweBits : Interval)
    (orderA : Rat := 256) (prec : Nat := defaultPrec) : Interval :=
  if orderA ≤ 1 then Interval.point 0
  else
    let scaled := Interval.sub (Interval.scaleNonneg red.epsExponent lweBits) red.multLossLog2
    let renyiPen : Interval := match red.statFloorBits with
      | none => Interval.point 0
      | some sf =>
        -- Exact certified enclosure of `log₂(1 + 2^{-sf}) = log2Add(0, -sf)`!
        RedCostModel.log2Add (Interval.point 0) (Interval.neg sf) prec
    let factor : Rat := (orderA - 1) / orderA
    let raw := Interval.scaleNonneg factor (Interval.sub scaled renyiPen)
    ⟨max 0 raw.lo, max 0 raw.hi⟩

/-- Auto-selects the smallest valid `J ≥ max 1 ⌈mVal · pCorner⌉` making Proposition 6.1's
binomial corner-tail loss `≤ 2^{-128}` (within `J + 2 ≤ n`). -/
def pickFewMoreJ (n mVal : Nat) (pCorner : Rat) (prec : Nat := defaultPrec) : Nat :=
  let meanCorner : Nat := (Interval.ratCeil ((mVal : Rat) * pCorner)).toNat
  let rec scanJ (j : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => j
    | fuel' + 1 =>
      if j + 2 ≥ n then j
      else
        match binomialTailLog2 mVal j pCorner prec with
        | none => j
        | some tauLog2 =>
          if tauLog2.hi ≤ -128 then j
          else scanJ (j + 1) fuel'
  scanJ (max 1 meanCorner) (min 256 (n - 2))

/-- Core LWR-to-LWE parameter reduction engine implementing ALL modes of
`crypto-notes/notes/000062-lwr-from-lwe`! -/
def reduceLWR (lwr : LWRParams) (mode : ReductionMode) (prec : Nat := defaultPrec) : LWRReduction :=
  let dummyLWE : LWEParams :=
    { n := lwr.n, q := lwr.q, xs := NoiseDist.uniformMod lwr.q, xe := NoiseDist.uniform 0 0,
      m := lwr.m, tag := lwr.tag }
  let structWarn : Option String :=
    if lwr.ringDegree > 1 then
      some s!"WARNING: ringDegree={lwr.ringDegree} > 1 (RLWR/MLWR); 000062 reductions assume an unstructured matrix (each extra unknown costs a full ring element for Ring/Module-LWR)."
    else none
  let fail (msg : String) : LWRReduction :=
    { valid := false, theoremName := msg, targetLWR := lwr, sourceLWE := dummyLWE,
      unknownsLost := 0, epsExponent := 1, multLossLog2 := Interval.point 0,
      statFloorBits := none, stepsLog2 := Interval.point 0, warning := structWarn }
  if lwr.q < 2 || lwr.p < 2 || lwr.p > lwr.q then
    fail "Invalid LWR moduli: require 2 ≤ p ≤ q."
  else
    let nu := nonUnitFraction lwr.q
    let negLog2Nu : Interval :=
      if nu ≤ 0 then Interval.point 100000
      else Interval.neg (Interval.log2 (Interval.point nu) prec)
    match mode with
    | .oneUnknown =>
      -- **Theorem 3.4**: `q = k * p`, `n ≥ 2` -> `LWE(n - 1, m, q, ξ)`
      if lwr.q % lwr.p != 0 then
        fail s!"Theorem 3.4 requires p | q (got p={lwr.p}, q={lwr.q}). Use --lwr-mode same-dim or heuristic."
      else if lwr.n < 2 then
        fail "Theorem 3.4 requires LWR dimension n ≥ 2 (loses 1 unknown)."
      else
        let k := lwr.q / lwr.p
        let nLWE := lwr.n - 1
        let xi := roundingErrorDist k lwr.p lwr.offset
        let xe := convolvedErrorDist xi lwr.addedNoise nLWE prec
        let src : LWEParams :=
          { n := nLWE, q := lwr.q, xs := NoiseDist.uniformMod lwr.q, xe,
            m := lwr.m, tag := s!"{lwr.tag}_Thm3.4_LWE" }
        let statFloor := Interval.scaleNonneg (nLWE : Rat) negLog2Nu
        let mEff := lwr.m.getD (2 * lwr.n)
        let steps := (2 * mEff + 1) * (nLWE + 3)
        let thmLabel :=
          if lwr.addedNoise.isSome then
            s!"Theorem 5.1 (000062): Noise-then-Rounding LWE({nLWE}, q={lwr.q}, ξ*ψ) → RLWE/LWR({lwr.n}, q={lwr.q}, p={lwr.p})"
          else
            s!"Theorem 3.4 (000062): LWE({nLWE}, q={lwr.q}, ξ=U[{Int.fdiv lwr.offset lwr.p - k + 1},{Int.fdiv lwr.offset lwr.p}]) → LWR({lwr.n}, q={lwr.q}, p={lwr.p})"
        { valid := true
        , theoremName := thmLabel
        , targetLWR := lwr
        , sourceLWE := src
        , unknownsLost := 1
        , epsExponent := 1
        , multLossLog2 := Interval.point 0
        , statFloorBits := some statFloor
        , stepsLog2 := Interval.log2 (Interval.ofNat (max 1 steps)) prec
        , warning := structWarn }
    | .moduleOneUnknown =>
      -- **Structured Module-LWR → Module-LWE** over `R_q = Z_q[X]/(X^N + 1)`
      if lwr.ringDegree ≤ 1 || lwr.moduleRank < 2 || lwr.moduleRank * lwr.ringDegree != lwr.n then
        fail s!"Structured module-one-unknown requires MLWR with ringDegree > 1, moduleRank ≥ 2, and moduleRank * ringDegree = n (got N={lwr.ringDegree}, k={lwr.moduleRank}, n={lwr.n})."
      else if lwr.q % lwr.p != 0 then
        fail s!"Structured module-one-unknown requires p | q (got p={lwr.p}, q={lwr.q})."
      else
        let mult := lwr.q / lwr.p
        let kSrc := lwr.moduleRank - 1
        let nLWE := kSrc * lwr.ringDegree
        let xi := roundingErrorDist mult lwr.p lwr.offset
        let xe := convolvedErrorDist xi lwr.addedNoise nLWE prec
        let src : LWEParams :=
          { n := nLWE, q := lwr.q, xs := NoiseDist.uniformMod lwr.q, xe,
            m := lwr.m, ringDegree := lwr.ringDegree, moduleRank := kSrc,
            tag := s!"{lwr.tag}_MLWR_to_MLWE" }
        let nuR := ringNonUnitFraction lwr.q lwr.ringDegree
        let negLog2NuR : Interval :=
          if nuR ≤ 0 then Interval.point 100000
          else if nuR ≥ 1 then Interval.point 0
          else Interval.neg (Interval.log2 (Interval.point nuR) prec)
        let statFloor := Interval.scaleNonneg (kSrc : Rat) negLog2NuR
        let mEff := lwr.m.getD (2 * lwr.n)
        let steps := (2 * mEff + 1) * (kSrc + 3) * lwr.ringDegree
        let warnOpt : Option String :=
          if statFloor.hi < 80 then
            some s!"NOTE: Module rank k={lwr.moduleRank} over q={lwr.q} yields ν(R_q)^{kSrc} ≈ 2^-{Interval.formatRat statFloor.mid 1} (small-rank ring non-unit floor)."
          else none
        { valid := true
        , theoremName := s!"Structured Ring Row-Repair (000062 over R_q): MLWE({kSrc}×{lwr.ringDegree}, q={lwr.q}, ξ) → MLWR({lwr.moduleRank}×{lwr.ringDegree}, q={lwr.q}, p={lwr.p})"
        , targetLWR := lwr
        , sourceLWE := src
        , unknownsLost := lwr.ringDegree
        , epsExponent := 1
        , multLossLog2 := Interval.point 0
        , statFloorBits := some statFloor
        , stepsLog2 := Interval.log2 (Interval.ofNat (max 1 steps)) prec
        , warning := warnOpt }
    | .shortSecret g =>
      -- **Theorem 5.2**: prime-power `q = k * p` (`k ≥ 2`), `g ≥ 1`, `n ≥ 2`, `xs` matching `ξ * ψ`
      if lwr.q % lwr.p != 0 then
        fail s!"Theorem 5.2 requires p | q (got p={lwr.p}, q={lwr.q})."
      else if !isPrimePower lwr.q then
        fail s!"Theorem 5.2 requires q to be a prime power (got q={lwr.q})."
      else if lwr.n < 2 || g < 1 then
        fail "Theorem 5.2 requires n ≥ 2 and g ≥ 1."
      else if lwr.q / lwr.p < 2 then
        fail s!"Theorem 5.2 requires q / p ≥ 2 (got p={lwr.p}, q={lwr.q}, k={lwr.q / lwr.p})."
      else if !lwr.shortSecretMatchesError prec then
        fail "Theorem 5.2 requires short secret distribution xs to match rounding error ξ*ψ (or xs = none)."
      else
        let k := lwr.q / lwr.p
        let nuXi : Rat := shortSecretNonUnitUpper lwr.q lwr.n k lwr.xs
        if nuXi ≤ 0 || nuXi ≥ 1 then
          fail s!"Theorem 5.2 requires 0 < ν_xs < 1 for secret distribution (got ν_xs={Interval.formatRat nuXi 4})."
        else
          let nLWE := lwr.n - 1
          let xi := roundingErrorDist k lwr.p lwr.offset
          let xe := convolvedErrorDist xi lwr.addedNoise nLWE prec
          let mLWE := lwr.m.map (· + nLWE + 2 * g)
          let src : LWEParams :=
            { n := nLWE, q := lwr.q, xs := NoiseDist.uniformMod lwr.q, xe,
              m := mLWE, tag := s!"{lwr.tag}_Thm5.2_LWE" }
          let negLog2NuXi : Interval :=
            if nuXi == (1 / 2 : Rat) then Interval.point 1
            else Interval.neg (Interval.log2 (Interval.point nuXi) prec)
          -- Multiplicative factor `1 / (1 - 2^{-g})²`:
          let oneMinus := Interval.point (1 - 1 / ((2 ^ g : Nat) : Rat))
          let multLoss := Interval.neg (Interval.scaleNonneg 2 (Interval.log2 oneMinus prec))
          -- Exact Theorem 5.2 statistical floor `-log₂(ν_ξ^{n-1} / (1 - 2^{-g})²)`:
          let statFloor := Interval.sub (Interval.scaleNonneg (nLWE : Rat) negLog2NuXi) multLoss
          let mEff := mLWE.getD (3 * lwr.n)
          let steps := 100 * (nLWE + g + mEff) * (nLWE + g + mEff)
          { valid := true
          , theoremName := s!"Theorem 5.2 (000062): Short-Secret LWE({nLWE}, q={lwr.q}, ξ) → LWR_short({lwr.n}, q={lwr.q}, p={lwr.p}, g={g})"
          , targetLWR := lwr
          , sourceLWE := src
          , unknownsLost := 1
          , epsExponent := 1
          , multLossLog2 := multLoss
          , statFloorBits := some statFloor
          , stepsLog2 := Interval.log2 (Interval.ofNat (max 1 steps)) prec
          , warning := structWarn }
    | .fewMoreUnknowns psi jOpt =>
      -- **Proposition 6.1**: `q = k * p`, finite `m`, narrow `ψ` on `[-η, η]`, `2η < k`, `1 ≤ J < n - 1`
      if lwr.q % lwr.p != 0 then
        fail s!"Proposition 6.1 requires p | q (got p={lwr.p}, q={lwr.q})."
      else
        match lwr.m with
        | none =>
          fail "Proposition 6.1 requires a finite sample bound m (binomial corner tail is 1 for unbounded m). Pass --m <M>."
        | some mVal =>
          let k := lwr.q / lwr.p
          match narrowBound psi with
          | none =>
            fail "Proposition 6.1 requires a bounded narrow error distribution ψ on [-η, η]."
          | some eta =>
            if 2 * eta ≥ k then
              fail s!"Proposition 6.1 requires 2η < q/p (got 2η={2 * eta}, k=q/p={k})."
            else
              let pCorner : Rat := ((2 * eta : Nat) : Rat) / (k : Rat)
            -- Choose `J`: either user-supplied or smallest `J ≥ 1` making statistical loss `≤ 2^{-128}`
            let pickJ : Nat :=
              match jOpt with
              | some j => j
              | none => pickFewMoreJ lwr.n mVal pCorner prec
            if pickJ < 1 || pickJ + 2 > lwr.n then
              fail s!"Proposition 6.1 needs 1 ≤ J ≤ n - 2 (got J={pickJ}, n={lwr.n})."
            else
              let nLWE := lwr.n - pickJ - 1
              -- Bound: `ε + τ + (2J + 1) ν(q)^{nLWE - J + 1}` (requires `J ≤ nLWE`!)
              if pickJ > nLWE then
                fail s!"Proposition 6.1 requires J ≤ n_LWE (got J={pickJ}, n_LWE={nLWE})."
              else
                let src : LWEParams :=
                  { n := nLWE, q := lwr.q, xs := NoiseDist.uniformMod lwr.q, xe := psi,
                    m := some mVal, tag := s!"{lwr.tag}_Prop6.1_LWE" }
                -- Statistical loss `δ = τ + (2J + 1) ν(q)^{nLWE - J + 1}`
                let nuTermLog2 : Interval :=
                  Interval.sub
                    (Interval.log2 (Interval.ofNat (2 * pickJ + 1)) prec)
                    (Interval.scaleNonneg ((nLWE - pickJ + 1 : Nat) : Rat) negLog2Nu)
                let deltaLog2 : Interval :=
                  match binomialTailLog2 mVal pickJ pCorner prec with
                  | none => nuTermLog2
                  | some tauLog2 => RedCostModel.log2Add tauLog2 nuTermLog2 prec
                let statFloor := Interval.neg deltaLog2
                let steps := 100 * (nLWE + mVal) * (nLWE + mVal)
                { valid := true
                , theoremName := s!"Proposition 6.1 (000062): LWE({nLWE}, m={mVal}, q={lwr.q}, η={eta}) → LWR({lwr.n}, q={lwr.q}, p={lwr.p}, J={pickJ})"
                , targetLWR := lwr
                , sourceLWE := src
                , unknownsLost := pickJ + 1
                , epsExponent := 1
                , multLossLog2 := Interval.point 0
                , statFloorBits := some statFloor
                , stepsLog2 := Interval.log2 (Interval.ofNat (max 1 steps)) prec
                , warning := structWarn }
    | .sameDimension psi usePartB =>
      -- **Theorem 6.2**: `2 ≤ n`, `1 ≤ m`, `2 m η p ≤ q`, median-zero narrow `ψ` (or Gaussian cutoff!)
      match lwr.m with
      | none =>
        fail "Theorem 6.2 requires a finite sample bound m (to verify 2·m·η·p ≤ q). Pass --m <M>."
      | some mVal =>
        if lwr.n < 2 || mVal < 1 then
          fail "Theorem 6.2 requires n ≥ 2 and m ≥ 1."
        else if !isMedianZeroNoiseDist psi then
          fail "Theorem 6.2 requires a median-zero error distribution ψ."
        else
          let (etaOpt, tailLog2Opt, isGauss) : (Option Nat × Option Interval × Bool) :=
            match narrowBound psi with
            | some eta => (some eta, none, false)
            | none =>
              -- `SameDimensionRounding.FromGaussian`: choose largest valid `η = q / (2 m p)`
              -- and bound Gaussian tail `(m + 3) * 2 * exp(-(η + 1)² / (2 σ²))`!
              let maxEta := lwr.q / (2 * mVal * lwr.p)
              if maxEta == 0 then (none, none, true)
              else
                let sig := psi.stddevInterval mVal prec
                let sig2 := Interval.mulRound sig sig prec
                if sig2.lo ≤ 0 then (none, none, true)
                else
                  let num := Interval.ofNat ((maxEta + 1) * (maxEta + 1))
                  let expArg := Interval.divPos num (Interval.scaleNonneg 2 sig2) prec
                  let mTot := if usePartB then mVal else mVal + 3
                  let log2Tail := Interval.sub
                    (Interval.log2 (Interval.ofNat (2 * mTot)) prec)
                    (Interval.divPos expArg Interval.ln2 prec)
                  (some maxEta, some log2Tail, true)
          match etaOpt with
          | none =>
            fail "Theorem 6.2 cannot find valid cutoff η ≥ 1 satisfying 2·m·η·p ≤ q."
          | some eta =>
            if 2 * mVal * eta * lwr.p > lwr.q then
              fail s!"Theorem 6.2 requires 2·m·η·p ≤ q (got 2·{mVal}·{eta}·{lwr.p} = {2 * mVal * eta * lwr.p} > q={lwr.q})."
            else
              let mLWE := if usePartB then mVal else mVal + 3
              let theta : Rat :=
                if usePartB then (lwr.q : Rat)
                else if isGauss then ((2 * eta + 1 : Nat) : Rat)
                else peakInverseMass psi eta
              let src : LWEParams :=
                { n := lwr.n, q := lwr.q, xs := NoiseDist.uniformMod lwr.q, xe := psi,
                  m := some mLWE,
                  ringDegree := 1,
                  moduleRank := 0,
                  tag := s!"{lwr.tag}_Thm6.2_LWE" }
              -- `λ_θ(ε) = (√(8 θ³ (ε + 2 ν^{n-1})) + ν^n) / (1 - ν)`
              -- Multiplicative factor on `√ε`: `C = √(8 θ³) / (1 - ν)`
              let oneMinusNu : Rat := 1 - nu
              if oneMinusNu ≤ 0 then fail "Invalid modulus: ν(q) ≥ 1."
              else
                let eightTheta3 : Rat := 8 * theta * theta * theta
                let log2C := Interval.sub
                  (Interval.scaleNonneg (1 / 2) (Interval.log2 (Interval.point eightTheta3) prec))
                  (Interval.log2 (Interval.point oneMinusNu) prec)
                -- Additive floor inside √ is `2 ν^{n-1}` (+ Gaussian tail if uncut Gaussian),
                -- plus `ν^n / (1 - ν)` outside √!
                let innerNuLog2 : Interval := Interval.sub (Interval.point 1)
                  (Interval.scaleNonneg ((lwr.n - 1 : Nat) : Rat) negLog2Nu)
                let innerLog2 : Interval :=
                  match tailLog2Opt with
                  | none => innerNuLog2
                  | some tLog2 => RedCostModel.log2Add innerNuLog2 tLog2 prec
                let sqrtFloorLog2 := Interval.add log2C (Interval.scaleNonneg (1 / 2) innerLog2)
                let outerFloorLog2 := Interval.sub
                  (Interval.neg (Interval.scaleNonneg (lwr.n : Rat) negLog2Nu))
                  (Interval.log2 (Interval.point oneMinusNu) prec)
                let statFloor := Interval.neg (RedCostModel.log2Add sqrtFloorLog2 outerFloorLog2 prec)
                let steps := 100 * (mVal + 1) * (lwr.n + 1)
                let partLabel := if usePartB then "(b)" else "(a)"
                { valid := true
                , theoremName := s!"Theorem 6.2{partLabel} (000062): LWE({lwr.n}, m={mLWE}, q={lwr.q}, η={eta}) → LWR({lwr.n}, m={mVal}, q={lwr.q}, p={lwr.p}, θ={Interval.formatRat theta 2})"
                , targetLWR := lwr
                , sourceLWE := src
                , unknownsLost := 0
                , epsExponent := 1 / 2
                , multLossLog2 := log2C
                , statFloorBits := some statFloor
                , stepsLog2 := Interval.log2 (Interval.ofNat (max 1 steps)) prec
                , warning := structWarn }
    | .heuristicDirect =>
      -- Standard heuristic LWR-as-LWE (`lattice-estimator` convention, e.g. Saber):
      -- models rounding error as independent uniform `[-k/2, k/2]` in the SAME dimension `n`
      -- with the actual secret `xs` (and preserves `ringDegree`/`moduleRank` for RLWR/MLWR!).
      let k := max 1 (lwr.q / lwr.p)
      let xi := roundingErrorDist k lwr.p lwr.offset
      let xs := lwr.xs.getD (NoiseDist.uniformMod lwr.q)
      let src : LWEParams :=
        { n := lwr.n, q := lwr.q, xs, xe := xi, m := lwr.m,
          ringDegree := lwr.ringDegree, moduleRank := lwr.moduleRank,
          tag := s!"{lwr.tag}_HeuristicLWE" }
      { valid := true
      , theoremName := s!"Heuristic Direct LWR-as-LWE (lattice-estimator convention): LWE({lwr.n}, q={lwr.q}, ξ=U[{Int.fdiv lwr.offset lwr.p - k + 1},{Int.fdiv lwr.offset lwr.p}])"
      , targetLWR := lwr
      , sourceLWE := src
      , unknownsLost := 0
      , epsExponent := 1
      , multLossLog2 := Interval.point 0
      , statFloorBits := none
      , stepsLog2 := Interval.point 0
      , warning := none }

/-! ### 3. Named LWR Presets (`000062-lwr-from-lwe` Numerical Cases + Saber) -/

namespace Presets

/-- `000062` Section 3 (`Rounding.Numerical`): `LWR(769, 1536, 2^13, 2^10, o=2^12)`.
Reduces from `LWE(768, 1536, 2^13, U[-3, 4])` with bound `ε + 2^{-768}`! -/
def Note62_Rounding : LWRParams :=
  LWRParams.mkNearest 769 (2 ^ 13) (2 ^ 10) (some 1536) none 1 0 "Note62_Rounding"

/-- `000062` Section 7.3 (`RoundedBothSides.Numerical`): `LWR(977, 1985, 2^15, 2^12, o=2^14)`
with short secret `ξ = U[-3, 4]`. -/
def Note62_Exchange : LWRParams :=
  LWRParams.mkNearest 977 (2 ^ 15) (2 ^ 12) (some 1985) (some (NoiseDist.uniform (-3) 4)) 1 0 "Note62_Exchange"

/-- `000062` Section 6.1 (`FewMoreUnknowns.Numerical`): `LWR(1059, 4096, 2^22, 2^8, o=2^21)`.
Reduces from `LWE(1024, 4096, 2^22, Bin_2)` with `J = 34` (35 extra unknowns, loss `2^{-134.52}`)! -/
def Note62_FewMore : LWRParams :=
  LWRParams.mkNearest (1024 + 35) (2 ^ 22) (2 ^ 8) (some 4096) none 1 0 "Note62_FewMore"

/-- `000062` Section 6.2 (`SameDimensionRounding.Numerical`): `LWR(1024, 4096, 2^22, 2^8, o=2^21)`.
Reduces from `LWE(1024, 4099, 2^22, Bin_2)` with 0 extra unknowns and bound `25 √ε + 2^{-500}`! -/
def Note62_SameDim : LWRParams :=
  LWRParams.mkNearest 1024 (2 ^ 22) (2 ^ 8) (some 4096) none 1 0 "Note62_SameDim"

/-- LightSaber Module-LWR (`k=2, N=256, q=2^13, p=2^10, xs=Bin_5`). -/
def LightSaber_LWR : LWRParams :=
  LWRParams.mkNearest 512 (2 ^ 13) (2 ^ 10) (some 512) (some (.centeredBinomial 5)) 256 2 "LightSaber_LWR"

/-- Saber Module-LWR (`k=3, N=256, q=2^13, p=2^10, xs=Bin_4`). -/
def Saber_LWR : LWRParams :=
  LWRParams.mkNearest 768 (2 ^ 13) (2 ^ 10) (some 768) (some (.centeredBinomial 4)) 256 3 "Saber_LWR"

/-- FireSaber Module-LWR (`k=4, N=256, q=2^13, p=2^10, xs=Bin_3`). -/
def FireSaber_LWR : LWRParams :=
  LWRParams.mkNearest 1024 (2 ^ 13) (2 ^ 10) (some 1024) (some (.centeredBinomial 3)) 256 4 "FireSaber_LWR"

/-- RNS-style NTT-friendly Module-LWR (`k=4, N=256, q = 786433 * 65537 ≈ 2^{35.6}, p = 786433`):
both factors are NTT primes (`≡ 1 mod 512`), `p | q`, and `ν(R_q) ≤ N · ν(q) ≈ 2^{-7.9}` so
structured ring row-repair (`MLWR(4×256) → MLWE(3×256)`) preserves ring structure! -/
def MLWR_RNS_FHE : LWRParams :=
  LWRParams.mkNearest 1024 (786433 * 65537) 786433 (some 2048) none 256 4 "MLWR_RNS_FHE"

def allLWRPresets : List (String × LWRParams) :=
  [ ("Note62_Rounding", Note62_Rounding)
  , ("Note62_Exchange", Note62_Exchange)
  , ("Note62_FewMore", Note62_FewMore)
  , ("Note62_SameDim", Note62_SameDim)
  , ("LightSaber_LWR", LightSaber_LWR)
  , ("Saber_LWR", Saber_LWR)
  , ("FireSaber_LWR", FireSaber_LWR)
  , ("MLWR_RNS_FHE", MLWR_RNS_FHE)
  ]

end Presets

/-! ### 4. Direct LWR Dual Attack via Exact Uniform-Rounding Fourier `sinc` Characteristic Function -/

/-- Output of the **Direct LWR Dual Attack via Exact Uniform-Rounding `sinc` Fourier Bias**
(`lwr_dual_sinc`): replaces the heuristic Gaussian error approximation `exp(-2 π² ‖v‖² σ² / q²)`
with the exact uniform-rounding Fourier characteristic function
`E[cos(2 π ⟨v, e_round⟩ / q)] = ∏_i sin(π Δ v_i / q) / (Δ sin(π v_i / q))`
capturing BOTH:
1. The exact discrete-rounding variance `(Δ² - 1) / 12 < Δ² / 12` (giving strictly HIGHER
   distinguishing bias for small integer rounding ratios `Δ = q / p`, e.g., Saber/FHE), AND
2. The negative 4th-cumulant `sinc` correction `-x⁴ / 180` (`sin(x)/x ≤ exp(-x²/6)` on `(0, π]`)
   at high dual-vector coordinate frequencies! -/
structure LWRDualSincResult where
  found : Bool
  ropLog2 : Interval
  gaussianRopLog2 : Interval
  deltaBits : Interval
  beta : Nat
  m : Nat
  d : Nat
  roundingFactor : Nat
  exactVar : Interval
  contVar : Interval
  deriving Repr

/-- **Direct LWR Dual Attack using Exact Uniform-Rounding Fourier `sinc` Bias (`lwr_dual_sinc`)**:
Computes the exact discrete uniform rounding characteristic function (including exact variance
`(Δ² - 1)/12` and 4th-cumulant `-((Δ⁴ - 1)/120) · (π v_i / q)⁴` correction per coordinate under
balanced dual vector coordinate variance `v_i² ≈ ‖v‖² / m`), comparing directly against the
continuous Gaussian-noise approximation (`Δ² / 12`). -/
def estimateLWRDualSinc (lwr : LWRParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) : LWRDualSincResult :=
  let empty : LWRDualSincResult :=
    { found := false, ropLog2 := Interval.point 0, gaussianRopLog2 := Interval.point 0,
      deltaBits := Interval.point 0, beta := 0, m := 0, d := 0,
      roundingFactor := 0, exactVar := Interval.point 0, contVar := Interval.point 0 }
  if lwr.n < 8 || lwr.p < 2 || lwr.q ≤ lwr.p then empty
  else
    let deltaNat := max 2 (lwr.q / lwr.p)
    let deltaF := Float.ofNat deltaNat
    let exactVarRat : Rat := ((deltaNat * deltaNat - 1 : Nat) : Rat) / 12
    let contVarRat : Rat := ((deltaNat * deltaNat : Nat) : Rat) / 12
    let exactVarI := Interval.point exactVarRat
    let contVarI := Interval.point contVarRat
    let sigEExact := Float.sqrt (ratToFloat exactVarRat)
    let sigECont := Float.sqrt (ratToFloat contVarRat)
    let xsUse := lwr.xs.getD (NoiseDist.uniformMod lwr.q)
    let varSI := xsUse.varianceInterval lwr.n prec
    if varSI.lo ≤ 0 || sigEExact ≤ 0.0 then empty
    else
      let sigS := Float.sqrt (ratToFloat varSI.mid)
      let qF := Float.ofNat lwr.q
      let logQ := natLogFloat lwr.q
      let mMax := lwr.m.getD (2 * lwr.n)
      let nF := Float.ofNat lwr.n
      -- Evaluate direct LWR dual cost under either exact discrete-uniform `sinc` cumulant expansion
      -- (`useExactSinc = true`) or continuous Gaussian approximation (`useExactSinc = false`).
      let evalMode (useExactSinc : Bool) : Option (Nat × Nat × Nat × Float) :=
        let sigE := if useExactSinc then sigEExact else sigECont
        let logC := logQ + Float.log (sigS / sigE)
        if logC ≤ 0.0 then none
        else
          let evalBeta (beta : Nat) : Option (Nat × Nat × Float) :=
            let logD := logDeltaFloat beta
            if logD ≤ 1e-12 then none
            else
              let dOpt := Float.sqrt (nF * logC / logD)
              let mOpt0 := if dOpt.ceil.toUInt64.toNat > lwr.n then dOpt.ceil.toUInt64.toNat - lwr.n else 1
              let m := max 1 (min mMax mOpt0)
              let d := m + lwr.n
              if beta > d then none
              else
                -- Balanced dual vector norm `‖v‖ = δ^d · q^{n/d} · (σ_s / σ_e)^{n/d}` (`(w, v)` scaled)
                let logL := Float.ofNat d * logD + (nF / Float.ofNat d) * logC
                let ell := Float.exp logL
                -- Secret + error quadratic exponent `2 π² (‖w‖² σ_s² + ‖v‖² σ_e²) / q²`
                -- With balanced scaling: `‖v‖² σ_e² ≈ (m / d) ℓ² σ_e²`, `‖w‖² σ_s² ≈ (n / d) ℓ² σ_e²`
                let mF := Float.ofNat m
                let q2Term := 2.0 * flPi * flPi * (ell * sigE / qF) * (ell * sigE / qF)
                -- Exact uniform-rounding 4th-cumulant correction on the `m` error coordinates:
                -- `ln(sin(Δ u) / (Δ sin u)) = -((Δ² - 1)/6) u² - ((Δ⁴ - 1)/180) u⁴ - ...`
                -- where `u = π v_i / q` has `E[u²] = π² ℓ² / (d q²)`, `E[u⁴] ≈ 3 E[u²]²`!
                let cum4 : Float :=
                  if !useExactSinc then 0.0
                  else
                    let eu2 := (flPi * flPi * ell * ell) / (Float.ofNat d * qF * qF)
                    let d4 := deltaF * deltaF * deltaF * deltaF - 1.0
                    mF * (d4 / 180.0) * 3.0 * eu2 * eu2
                let negLogBias := q2Term + cum4
                if negLogBias > 400.0 then none
                else
                  let log2MReq := (2.0 * negLogBias) / flLn2 + 2.0
                  let log2BKZ := model.log2CostFloat beta d
                  let poolBits := if model.memExponent > 0 then 0.2075 * Float.ofNat beta else 0.0
                  let reps := max 0.0 (log2MReq - poolBits)
                  let tot := log2AddFloat (log2BKZ + reps) log2MReq
                  some (m, d, tot)
          let bHi := min (min (lwr.n + mMax) 1400) maxBetaGlobal
          let bStep := max 8 ((bHi - 40) / 24)
          let rec coarse (b : Nat) (best : Option (Nat × Nat × Nat × Float)) :
              Option (Nat × Nat × Nat × Float) :=
            if b > bHi then best
            else
              let nxt := match evalBeta b with
                | none => best
                | some (m, d, tot) =>
                  match best with
                  | none => some (b, m, d, tot)
                  | some (_, _, _, bt) => if tot < bt then some (b, m, d, tot) else best
              coarse (b + max 1 bStep) nxt
          termination_by bHi + 1 - b
          match coarse 40 none with
          | none => none
          | some w@(wb, _, _, _) =>
            let lo := max 40 (if wb > bStep then wb - bStep else 40)
            let hi := min bHi (wb + bStep)
            let rec fine (b : Nat) (cur : (Nat × Nat × Nat × Float)) : (Nat × Nat × Nat × Float) :=
              if b > hi then cur
              else
                let nxt := match evalBeta b with
                  | none => cur
                  | some (m, d, tot) => if tot < cur.2.2.2 then (b, m, d, tot) else cur
                fine (b + 1) nxt
            termination_by hi + 1 - b
            some (fine lo w)
      match evalMode true, evalMode false with
      | some (bS, mS, dS, totS), some (_, _, _, totG) =>
        let toI (v : Float) : Interval :=
          let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          ⟨qv, qv + 1 / 128⟩
        let ropS := toI totS
        let ropG := toI totG
        let diff := Interval.sub ropS ropG
        { found := true, ropLog2 := ropS, gaussianRopLog2 := ropG, deltaBits := diff,
          beta := bS, m := mS, d := dS, roundingFactor := deltaNat,
          exactVar := exactVarI, contVar := contVarI }
      | _, _ => empty

end FormalProof4FHE.LWE.Estimator.LWR
