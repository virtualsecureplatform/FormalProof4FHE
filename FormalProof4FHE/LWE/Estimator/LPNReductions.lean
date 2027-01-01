/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Interval
public import FormalProof4FHE.LWE.Estimator.Parameters
public import FormalProof4FHE.LWE.Estimator.Reduction
public import FormalProof4FHE.LWE.Estimator.LWR

@[expose] public section

/-!
# Verified Concrete LPN ↔ LWE Parameter & Security Reductions (`000063` & `LWYY24`)

Pure `Std`-only (`Rat` / `Interval`, zero `Float`, zero Mathlib imports, `decide +kernel`-ready)
concrete parameter translators, loss evaluators, and decidable bit-security certifiers for the
LPN / LWE / Hybrid LWE+LPN reduction toolkit.

### Provenance & Attribution
The concrete game-hybrid reductions formalized here and proved over finite PMFs in
`FormalProof4FHE.LWE.Estimator.LPNReductionsTheory` are natively re-formalized from:
1. **`anthropics/crypto-notes`, `notes/000063-lpn-lwe-reduction-toolkit`**
   (*"A Toolkit of Reductions from LPN and LWE"*,
   <https://github.com/anthropics/crypto-notes>, dual-licensed under MIT / CC0 1.0,
   Copyright Anthropic PBC), without any external submodule dependency:
   - **Theorem 4.4 (`SyndromeForm`)**: Primal-LPN ↔ Dual-LPN (Syndrome Decoding) equivalence
     (`r = m - n`, local-ring statistical overhead `ρ^{-n} / (ρ - 1)`).
   - **Theorem 5.1 (`ExactEquations`)**: `k` fixed linear equations leaked on the secret cost
     exactly `k` unknowns (`n_src = n - k`, `0` bits advantage loss).
   - **Theorem 5.2 (`NoiseHints`)**: `k` fixed linear equations leaked on the error over a finite
     field `F_q` cost multiplicative factor `q^k` (`k · log₂ q` bits, plus rank-deficiency
     overhead `q^{k - n}`).
   - **Theorem 6.1 (`SmallPlusSparse`)**: Hybrid LWE+LPN over `Z_{w · 2^k}` reduces from LWE with
     exact bound `ε` (`0` bits loss) AND from binary LPN with bound `k · ε` (`log₂ k` bits loss).
   - **Lemma 6.2**: Error-free samples cost `J` unknowns with overhead `ρ^{-n} / (ρ - 1)` (local
     ring) or `2 J ν^{n - J + 1}` (general ring).
   - **Lemma 6.3 & Theorem 6.4 (`OtherLaw`)**: Two-call rank-one-update Rényi-2 decision transfer
     `√(2 K L (ε + ρ^{-n} / (ρ - 1)))`.
   - **Theorem 6.5 (`CheapSampler`)**: Single-call probabilistic error cancellation via signed
     shift decomposition `L^m (ε + 2 J ν^{n - J + 1}) + (L + β (θ - 1))^m / θ^{J + 1}`, including
     discrete Gaussian tail-cut certification (`n = 1024, m = 2048, J = 18, σ = 3.2, B = 13`).
2. **Liu–Wang–Yang–Yu (`LWYY24`, EUROCRYPT 2024, ePrint `2022/712`)**:
   - **Theorem 2**: Parameterized reduction from exact-noise LPN`(N, k, t)` to regular-noise
     LPN`(N + α t, k + α t, α t)` with security loss `2^{t / α}` (`t / α` bits).
   - **Theorem 5**: Bit-by-bit lift from `F_2`-LPN to `Z_{2^λ}`-LPN (`w = 1, k = λ` special case
     of Theorem 6.1(b), losing `log₂ λ` bits).

All mathematical soundness and finite-PMF game-hybrid proofs live in
`FormalProof4FHE.LWE.Estimator.LPNReductionsTheory`.
-/

namespace FormalProof4FHE.LWE.Estimator.LPNReductions

/-! ### 1. Primal-LPN ↔ Dual-LPN (Syndrome Decoding) Equivalence (`000063` Thm 4.4) -/

/-- Parameters of a Dual-LPN / Syndrome Decoding instance `(H, H e)` with `H ∈ R^{r × m}`
corresponding to a Primal-LPN instance `(A, A s + e)` with `A ∈ R^{m × n}` (`m = n + r`). -/
structure DualLPNParams where
  /-- Number of parity-check equations `r = m - n`. -/
  r : Nat
  /-- Code length / number of samples `m`. -/
  m : Nat
  /-- Primal secret dimension `n = m - r`. -/
  n : Nat
  deriving Repr, BEq, DecidableEq

/-- Exact parameter map from Primal-LPN`(n, m)` to Dual-LPN`(r = m - n, m)` (`000063` Thm 4.4). -/
def primalToDualParams (n m : Nat) : DualLPNParams :=
  { r := m - n, m := m, n := n }

/-- Inverse parameter map from Dual-LPN`(r, m)` to Primal-LPN`(n = m - r, m)`. -/
def dualToPrimalParams (r m : Nat) : Nat × Nat :=
  (m - r, m)

/-- Certified interval for `log₂(ρ^{-n} / (ρ - 1)) = -(n · log₂ ρ + log₂(ρ - 1))`,
the exact local-ring non-full-rank statistical overhead in `000063` Theorem 4.4 Eq. (4.2)
and Lemma 6.2(a) for residue field size `ρ ≥ 2`. -/
def localRingOverheadLog2 (n rho : Nat) (prec : Nat := 16) : Interval :=
  if rho < 2 then Interval.point 0
  else
    let nLogRho := Interval.scaleNonneg (n : Rat) (Interval.log2 (Interval.ofNat rho) prec)
    let logRhoM1 := Interval.log2 (Interval.ofNat (rho - 1)) prec
    Interval.neg (Interval.add nLogRho logRhoM1)

/-- Concrete security-bit translation for `000063` Theorem 4.4 (`SyndromeForm`):
given source Primal-LPN security `srcBits` (so `ε ≤ 2^{-srcBits}`), dimension `n`,
parity-check rows `r ≥ 11`, and local-ring residue size `ρ ≥ 2`, certifies target Dual-LPN
bit-security against `1.001 · ε + ρ^{-n} / (ρ - 1)`.
(For fixed full-rank parity-check matrix `H`, the exact algebraic equivalence loses `0` bits.) -/
def translatePrimalToDualBits (srcBits : Rat) (n r rho : Nat) (prec : Nat := 16) : Rat :=
  if r < 11 || rho < 2 then 0
  else
    let multLog2 := Interval.log2 (Interval.point (1001 / 1000)) prec
    let term1Log2 := Interval.sub multLog2 (Interval.point srcBits)
    let term2Log2 := localRingOverheadLog2 n rho prec
    let totalAdvLog2 := RedCostModel.log2Add term1Log2 term2Log2 prec
    (-totalAdvLog2.hi)

/-- Decidable certifier for Primal-LPN → Dual-LPN (`000063` Thm 4.4):
returns `true` iff `r ≥ 11`, `ρ ≥ 2`, and `targetBits ≤ translatePrimalToDualBits srcBits n r rho prec`. -/
def certifyPrimalToDualSecurity (srcBits targetBits : Rat) (n r rho : Nat)
    (prec : Nat := 16) : Bool :=
  r ≥ 11 && rho ≥ 2 && decide (targetBits ≤ translatePrimalToDualBits srcBits n r rho prec)

/-! ### 2. Hybrid LWE+LPN & `F_2`-LPN → `Z_{2^λ}`-LPN Bit-by-Bit Lift (`000063` Thm 6.1 & `LWYY24` Thm 5) -/

/-- Parameters for a Hybrid LWE+LPN instance over `Z_q` (`q = 2^{wBits} · 2^{kBits}`)
with small LWE error `u ← lweErrDist` in the low `wBits` bits and `kBits` independent
binary LPN bit-planes of rate `lpnTau` in the upper bits (`000063` Thm 6.1).
Setting `wBits = 0` (`w = 1`, `lweErrDist = uniform 0 0`) specializes to `LWYY24` Theorem 5
(`F_2`-LPN → `Z_{2^λ}`-LPN with `λ = kBits`). -/
structure HybridLWELPNParams where
  /-- Secret dimension `n`. -/
  n : Nat
  /-- Number of samples `m`. -/
  m : Nat
  /-- Low LWE error bit-width `wBits` (interval size `w = 2^{wBits}`). -/
  wBits : Nat
  /-- Number of upper binary LPN bit-layers `kBits` (`k ≥ 1`). -/
  kBits : Nat
  /-- Low-order small LWE error distribution `ψ` (uniform on `w` consecutive integers for Thm 6.1). -/
  lweErrDist : NoiseDist
  /-- Per-bit binary LPN noise rate `τ ∈ (0, 1/2)`. -/
  lpnTau : Rat
  /-- Optional human-readable label. -/
  tag : String := ""
  deriving Repr, BEq

/-- Low-bit width `w = 2^{wBits}`. -/
def HybridLWELPNParams.w (p : HybridLWELPNParams) : Nat :=
  2 ^ p.wBits

/-- Total hybrid modulus `q = w · 2^{kBits} = 2^{wBits + kBits}`. -/
def HybridLWELPNParams.q (p : HybridLWELPNParams) : Nat :=
  p.w * (2 ^ p.kBits)

/-- Construct the `LWYY24` Theorem 5 specialization (`F_2`-LPN → `Z_{2^λ}`-LPN, `w = 1`). -/
def HybridLWELPNParams.mkF2ToZ2k (n m lam : Nat) (tau : Rat) (tag : String := "") :
    HybridLWELPNParams :=
  { n, m, wBits := 0, kBits := lam, lweErrDist := NoiseDist.uniform 0 0, lpnTau := tau, tag }

/-- Flagship numerical case from `000063` Theorem 6.1 (`q = 2^16, w = 16, k = 12, τ = 1/256`). -/
def HybridLWELPNParams.example000063 : HybridLWELPNParams :=
  { n := 2 ^ 15
  , m := 2 ^ 16
  , wBits := 4
  , kBits := 12
  , lweErrDist := NoiseDist.uniform (-8) 7
  , lpnTau := 1 / 256
  , tag := "000063_Thm6.1_SmallPlusSparse" }

/-- Concrete security-bit translation from LWE to Hybrid LWE+LPN (`000063` Thm 6.1(a)):
exact bound `ε` (`0` bits loss). -/
def translateHybridFromLWEBits (lweBits : Rat) : Rat :=
  lweBits

/-- Concrete security-bit translation from binary `F_2`-LPN to Hybrid LWE+LPN (`000063` Thm 6.1(b))
and to `Z_{2^λ}`-LPN (`LWYY24` Thm 5): bound `k · ε`, losing `log₂ k` bits. -/
def translateHybridFromLPNBits (lpnBits : Rat) (kBits : Nat) (prec : Nat := 16) : Rat :=
  if kBits == 0 then 0
  else lpnBits - (Interval.log2 (Interval.ofNat kBits) prec).hi

/-- Decidable certifier for Hybrid LWE+LPN from LWE alone (`000063` Thm 6.1(a)):
certifies `targetBits ≤ lweBits` (`0` bits loss). -/
def certifyHybridFromLWE (lweBits targetBits : Rat) : Bool :=
  decide (targetBits ≤ translateHybridFromLWEBits lweBits)

/-- Decidable certifier for Hybrid LWE+LPN from binary `F_2`-LPN alone (`000063` Thm 6.1(b)
& `LWYY24` Thm 5): certifies `kBits ≥ 1` and `targetBits ≤ lpnBits - log₂ kBits`. -/
def certifyHybridFromLPN (lpnBits targetBits : Rat) (kBits : Nat) (prec : Nat := 16) : Bool :=
  kBits ≥ 1 && decide (targetBits ≤ translateHybridFromLPNBits lpnBits kBits prec)

/-- Decidable **true hedged** ("either LWE OR LPN") certifier for Hybrid LWE+LPN (`000063` Thm 6.1):
certifies `kBits ≥ 1` and `targetBits ≤ min(lweBits, lpnBits - log₂ kBits)`, guaranteeing
`Adv_hybrid ≤ 2^{-targetBits}` whenever **EITHER** LWE achieves `lweBits` **OR** binary LPN
achieves `lpnBits`! -/
def certifyHybridLWELPNHedged (lweBits lpnBits targetBits : Rat) (kBits : Nat)
    (prec : Nat := 16) : Bool :=
  certifyHybridFromLWE lweBits targetBits &&
  certifyHybridFromLPN lpnBits targetBits kBits prec

/-- Parameter-consistency checker for Hybrid LWE+LPN (`000063` Thm 6.1):
verifies `kBits ≥ 1`, `lweP.q == 2 ^ (wBits + kBits)`, and `lweP.xe` is a uniform interval
`[a, b]` with `a ≤ b` of exact width `b - a + 1 = 2 ^ wBits`. -/
def checkHybridLWELPNConsistency (lweP : LWEParams) (wBits kBits : Nat) : Bool :=
  kBits ≥ 1 &&
  lweP.q == 2 ^ (wBits + kBits) &&
  match lweP.xe with
  | .uniform a b => decide (a ≤ b) && ((b - a + 1).toNat == 2 ^ wBits)
  | _ => false

/-- Decidable certifier for Hybrid LWE+LPN (`000063` Thm 6.1) and `F_2`-LPN → `Z_{2^λ}`-LPN
(`LWYY24` Thm 5): certifies `targetBits ≤ max(lweBits, lpnBits - log₂ kBits)` in pure `Rat`
interval arithmetic (valid whenever `kBits ≥ 1` and BOTH LWE and LPN bounds hold). -/
def certifyHybridLWELPNSecurity (lweBits lpnBits targetBits : Rat) (kBits : Nat)
    (prec : Nat := 16) : Bool :=
  kBits ≥ 1 &&
  decide (targetBits ≤ max (translateHybridFromLWEBits lweBits)
                           (translateHybridFromLPNBits lpnBits kBits prec))

/-! ### 3. Leaked Linear Equations on Secret (`000063` Thm 5.1) & Error (`000063` Thm 5.2) -/

/-- Source dimension for `kSecretLeaks` fixed linear equations leaked on the secret (`000063` Thm 5.1):
each equation costs exactly `1` unknown (`n_src = n - kSecretLeaks`) with `0` bits advantage loss. -/
def secretLeakSourceDim (n kSecretLeaks : Nat) : Nat :=
  n - kSecretLeaks

/-- Concrete security-bit translation for `k` fixed linear equations leaked on the secret
(`000063` Thm 5.1): exact bound `ε` (`0` bits loss). -/
def translateSecretLeakBits (srcBits : Rat) : Rat :=
  srcBits

/-- Concrete security-bit translation for `kErrorLeaks` fixed linear equations leaked on the
error over a finite field `F_q` (`000063` Thm 5.2): multiplicative loss `q^{kErrorLeaks}`
(`kErrorLeaks · log₂ q` bits, same dimension `n`). -/
def translateErrorLeakBits (srcBits : Rat) (q kErrorLeaks : Nat) (prec : Nat := 16) : Rat :=
  if kErrorLeaks == 0 then srcBits
  else if q < 2 then 0
  else srcBits - (kErrorLeaks : Rat) * (Interval.log2 (Interval.ofNat q) prec).hi

/-- Full `000063` Theorem 5.2 security-bit translation including the finite-field rank-deficiency
additive term `q^{k - n}` (`Adv_leaky ≤ q^k · (ε + q^{k - n})`). -/
def translateErrorLeakFullBits (srcBits : Rat) (n q kErrorLeaks : Nat)
    (prec : Nat := 16) : Rat :=
  if kErrorLeaks == 0 then srcBits
  else if q < 2 || n < kErrorLeaks then 0
  else
    let logQ := Interval.log2 (Interval.ofNat q) prec
    let multLoss := Interval.scaleNonneg (kErrorLeaks : Rat) logQ
    let rankLoss := Interval.neg (Interval.scaleNonneg ((n - kErrorLeaks : Nat) : Rat) logQ)
    let innerLog2 := RedCostModel.log2Add (Interval.point (-srcBits)) rankLoss prec
    let totalAdvLog2 := Interval.add multLoss innerLog2
    (-totalAdvLog2.hi)

/-- Decidable certifier for leaked linear equations on the error over `F_q` (`000063` Thm 5.2):
certifies `targetBits ≤ srcBits - kErrorLeaks · log₂ q`. -/
def certifyLeakySecurity (srcBits targetBits : Rat) (q kErrorLeaks : Nat)
    (prec : Nat := 16) : Bool :=
  (kErrorLeaks == 0 || q ≥ 2) &&
  decide (targetBits ≤ translateErrorLeakBits srcBits q kErrorLeaks prec)

/-- Decidable certifier for `000063` Theorem 5.2 including the `q^{k - n}` rank-deficiency term:
certifies `Adv_leaky ≤ q^k · (2^{-srcBits} + q^{k - n}) ≤ 2^{-targetBits}`. -/
def certifyLeakySecurityFull (srcBits targetBits : Rat) (n q kErrorLeaks : Nat)
    (prec : Nat := 16) : Bool :=
  (kErrorLeaks == 0 || (q ≥ 2 && kErrorLeaks ≤ n)) &&
  decide (targetBits ≤ translateErrorLeakFullBits srcBits n q kErrorLeaks prec)

/-! ### 4. Error-Free Samples (`000063` Lemma 6.2) & Exact→Regular LPN (`LWYY24` Thm 2) -/

/-- Certified interval for `log₂(overhead)` of creating `j` error-free samples from source
dimension `nSrc` (yielding target dimension `nSrc + j`, `000063` Lemma 6.2):
- For a local ring with residue field size `rho ≥ 2` (Lemma 6.2(a)):
  encloses `log₂(ρ^{-nSrc} / (ρ - 1)) = -(nSrc · log₂ ρ + log₂(ρ - 1))`.
- For `rho < 2` with `j ≥ 1` (general-ring fallback at `ν = 1/2`, Lemma 6.2(b)):
  encloses `log₂(2 j · (1/2)^{nSrc}) = log₂(2 j) - nSrc`. -/
def errorFreeSampleOverheadLog2 (nSrc j rho : Nat) (prec : Nat := 16) : Interval :=
  if rho ≥ 2 then
    localRingOverheadLog2 nSrc rho prec
  else if j ≥ 1 then
    let log2J := Interval.log2 (Interval.ofNat (2 * j)) prec
    Interval.sub log2J (Interval.ofNat nSrc)
  else
    Interval.point 0

/-- Certified interval for `log₂(2 j · ν^{nSrc})`, the general-ring error-free sample
overhead from `000063` Lemma 6.2(b) when lifting source dimension `nSrc` to target dimension
`nSrc + j` (`j ≥ 1`, `0 < ν ≤ 1`). -/
def errorFreeSampleGeneralOverheadLog2 (nSrc j : Nat) (nu : Rat) (prec : Nat := 16) : Interval :=
  if j == 0 || nu ≤ 0 then Interval.point 0
  else
    let log2J := Interval.log2 (Interval.ofNat (2 * j)) prec
    let logNu := Interval.log2 (Interval.point nu) prec
    Interval.add log2J (Interval.scaleNonneg (nSrc : Rat) logNu)

/-- Parameters produced by `LWYY24` Theorem 2 reducing Exact-LPN`(n, m, t)` to
Regular-LPN`(n + α t, m + α t, α t)` (`α ≥ 2`). -/
structure RegularLPNTargetParams where
  /-- Target dimension `n' = n + α t`. -/
  nTarget : Nat
  /-- Target number of samples `m' = m + α t`. -/
  mTarget : Nat
  /-- Target regular block count / Hamming weight `t' = α t`. -/
  tTarget : Nat
  /-- Security-loss bits `t / α` (`2^{t / α}` factor). -/
  lossBits : Rat
  deriving Repr, BEq

/-- Exact parameter map for `LWYY24` Theorem 2 (Exact-LPN → Regular-LPN with tunable `α ≥ 2`). -/
def exactToRegularLPNParams (n m t alpha : Nat) : RegularLPNTargetParams :=
  let extra := alpha * t
  let loss : Rat := if alpha == 0 then 0 else (t : Rat) / (alpha : Rat)
  { nTarget := n + extra, mTarget := m + extra, tTarget := extra, lossBits := loss }

/-- Concrete security-bit translation for `LWYY24` Theorem 2 (`2^{t / α}` multiplicative loss). -/
def translateExactToRegularLPNBits (srcBits : Rat) (t alpha : Nat) : Rat :=
  if alpha < 2 then 0
  else srcBits - (t : Rat) / (alpha : Rat)

/-- Decidable certifier for `LWYY24` Theorem 2 (Exact-LPN → Regular-LPN). -/
def certifyExactToRegularLPNSecurity (srcBits targetBits : Rat) (t alpha : Nat) : Bool :=
  alpha ≥ 2 && decide (targetBits ≤ translateExactToRegularLPNBits srcBits t alpha)

/-! ### 5. Two-Call Rényi-2 Decision Transfer (`000063` Thm 6.4 `OtherLaw`) -/

/-- Concrete decision-mode Rényi-2 security-bit translation (`000063` Theorem 6.4 `OtherLaw`):
given source security `srcBits` (`ε ≤ 2^{-srcBits}`), `log2KL ≥ log₂(K L)` where
`R₂(χ' ‖ χ) ≤ K` and `R₂(σ ‖ U) ≤ L`, source dimension `n`, and local-ring residue size `ρ ≥ 2`,
certifies a lower bound on `-log₂(√(2 K L (ε + ρ^{-n} / (ρ - 1))))`:
- bounded by `(1/2) · (srcBits - 1 - log2KL)` (source security halved after `2 K L` factor)
- and capped by `(1/2) · (n · log₂ ρ + log₂(ρ - 1) - 1 - log2KL)` (local-ring statistical cap),
combined tightly via `RedCostModel.log2Add` with zero missing factor of `√2`. -/
def translateOtherLawBits (srcBits : Rat) (log2KL : Rat) (n rho : Nat)
    (prec : Nat := 16) : Rat :=
  if rho < 2 then 0
  else
    let overheadLog2 := localRingOverheadLog2 n rho prec
    let sumLog2 := RedCostModel.log2Add (Interval.point (-srcBits)) overheadLog2 prec
    let totalAdvLog2 := Interval.scaleNonneg (1 / 2)
      (Interval.add (Interval.point (1 + log2KL)) sumLog2)
    (-totalAdvLog2.hi)

/-- Decidable certifier for `000063` Theorem 6.4 (`OtherLaw`):
returns `true` iff `rho ≥ 2` and `targetBits ≤ translateOtherLawBits srcBits log2KL n rho prec`. -/
def certifyOtherLawSecurity (srcBits log2KL targetBits : Rat) (n rho : Nat)
    (prec : Nat := 16) : Bool :=
  rho ≥ 2 && decide (targetBits ≤ translateOtherLawBits srcBits log2KL n rho prec)

/-! ### 6. Probabilistic Error Cancellation `CheapSampler` (`000063` Thm 6.5) -/

/-- Exact pure-`Rat` `Interval` evaluator for `000063` Theorem 6.5 (`CheapSampler`):
given source dimension `nSrc` (so target dimension is `nSrc + J`), samples `m`, extra unknowns `J`,
ring non-unit fraction `ν`, signed-decomposition `L¹` norm bound `L > 0`, remainder mass bound
`β ≥ 0`, and Chernoff parameter `θ ≥ 1`, returns `(log2MultLoss, negLog2AddTail)` enclosing:
- `log2MultLoss = m · log₂ L = log₂(L^m)`
- `negLog2AddTail = -log₂(L^m · 2 J ν^{nSrc} + (L + β (θ - 1))^m / θ^{J + 1})`. -/
def cheapSamplerBounds (nSrc m J : Nat) (nu L beta theta : Rat)
    (prec : Nat := 16) : Interval × Interval :=
  if L ≤ 0 || beta < 0 || theta < 1 || nu < 0 then
    (Interval.point 0, Interval.point 0)
  else
    let log2L := Interval.log2 (Interval.point L) prec
    let log2MultLoss := Interval.scaleNonneg (m : Rat) log2L
    -- Term 2 (Chernoff tail): `(L + β(θ - 1))^m / θ^{J + 1}`
    let chernoffBase : Rat := L + beta * (theta - 1)
    let log2Chernoff := Interval.sub
      (Interval.scaleNonneg (m : Rat) (Interval.log2 (Interval.point chernoffBase) prec))
      (Interval.scaleNonneg ((J + 1 : Nat) : Rat) (Interval.log2 (Interval.point theta) prec))
    -- Term 1 (error-free sample non-invertibility): `L^m · 2 J ν^{nSrc}`
    let log2AddTail : Interval :=
      if J == 0 || (nu == 0 && nSrc > 0) then
        log2Chernoff
      else if nu == 0 then
        let log2Term1 := Interval.add log2MultLoss (Interval.log2 (Interval.ofNat (2 * J)) prec)
        RedCostModel.log2Add log2Term1 log2Chernoff prec
      else
        let log2NonInv := errorFreeSampleGeneralOverheadLog2 nSrc J nu prec
        let log2Term1 := Interval.add log2MultLoss log2NonInv
        RedCostModel.log2Add log2Term1 log2Chernoff prec
    (log2MultLoss, Interval.neg log2AddTail)

/-- Concrete security-bit translation for `000063` Theorem 6.5 (`CheapSampler`):
given source dimension `nSrc` (target dimension `nSrc + J`), returns a certified lower bound on
`-log₂(L^m (2^{-srcBits} + 2 J ν^{nSrc}) + (L + β(θ - 1))^m / θ^{J + 1})`. -/
def translateCheapSamplerBits (srcBits : Rat) (nSrc m J : Nat) (nu L beta theta : Rat)
    (prec : Nat := 16) : Rat :=
  if L ≤ 0 || beta < 0 || theta < 1 || nu < 0 then 0
  else
    let (log2MultLoss, negLog2AddTail) := cheapSamplerBounds nSrc m J nu L beta theta prec
    let srcScaledLog2 := Interval.sub log2MultLoss (Interval.point srcBits)
    let totalAdvLog2 := RedCostModel.log2Add srcScaledLog2 (Interval.neg negLog2AddTail) prec
    (-totalAdvLog2.hi)

/-- Decidable certifier for `000063` Theorem 6.5 (`CheapSampler`):
given source dimension `nSrc` (target dimension `nSrc + J`), certifies
`Adv_target ≤ L^m (2^{-srcBits} + 2 J ν^{nSrc}) + (L + β(θ - 1))^m / θ^{J + 1} ≤ 2^{-targetBits}`
in pure `Rat` `Interval` arithmetic (`decide +kernel`-ready). -/
def certifyCheapSamplerSecurity (srcBits targetBits : Rat) (nSrc m J : Nat)
    (nu L beta theta : Rat) (prec : Nat := 16) : Bool :=
  decide (0 ≤ nu) && decide (0 < L) && decide (0 ≤ beta) && decide (1 ≤ theta) &&
  decide (targetBits ≤ translateCheapSamplerBits srcBits nSrc m J nu L beta theta prec)

/-- Certified upper bound on the discrete Gaussian tail mass `δ = Pr_{X ← D_σ}[|X| > B]`:
using Poisson summation `∑_{x ∈ ℤ} exp(-x² / (2 σ²)) ≥ √(2π) σ` and geometric decay
`exp(-x² / (2 σ²)) ≤ exp(-(B + 1)² / (2 σ²)) · r^{x - (B + 1)}` for `x ≥ B + 1` with
`r = exp(-(2 B + 3) / (2 σ²))`, giving
`δ ≤ 2 · exp(-(B + 1)² / (2 σ²)) / ((1 - r) · √(2π) · σ)`. -/
def discreteGaussianTailUpper (sigma : Rat) (B : Nat) (prec : Nat := 16) : Rat :=
  if sigma ≤ 0 then 1
  else
    let twoSig2 : Rat := 2 * sigma * sigma
    let numExp : Rat := max (-1000000) (-(((B + 1) * (B + 1) : Nat) : Rat) / twoSig2)
    let stepExp : Rat := max (-1000000) (-((2 * B + 3 : Nat) : Rat) / twoSig2)
    let tail0 := Interval.expRat numExp prec
    let rI := Interval.expRat stepExp prec
    if rI.hi ≥ 1 then 1
    else
      let denom := Interval.mulRound
        (Interval.sub (Interval.point 1) rI)
        (Interval.mulRound Interval.sqrtTwoPi (Interval.point sigma) prec) prec
      if denom.lo ≤ 0 then 1
      else
        let bound := Interval.divPos (Interval.scaleNonneg 2 tail0) denom prec
        min 1 bound.hi

/-- Exact `CheapSampler` `(L, β, θ)` parameters for cutting a distribution with tail mass `≤ δ`
at `±B` (`μ(0) = 1 / (1 - δ)`):
- `β = δ / (1 - δ)`
- `L = (1 + δ) / (1 - δ)`
- optimal Chernoff `θ = max 1 ((J + 1) / ((m - J - 1) · δ))` (when `J + 1 < m` and `δ > 0`). -/
def truncatedGaussianTailCutParams (delta : Rat) (m J : Nat) : Rat × Rat × Rat :=
  if delta ≤ 0 || delta ≥ 1 then (1, 0, 1)
  else
    let beta : Rat := delta / (1 - delta)
    let L : Rat := (1 + delta) / (1 - delta)
    let theta : Rat :=
      if J + 1 < m then
        let raw := ((J + 1 : Nat) : Rat) / (((m - J - 1 : Nat) : Rat) * delta)
        max 1 raw
      else 1
    (L, beta, theta)

/-- Built-in helper certifying a discrete Gaussian tail cut at `±B` via `000063` Theorem 6.5
(`CheapSampler`), computing the certified tail mass `δ`, exact `(L, β, θ)` parameters, and
verifying `certifyCheapSamplerSecurity` from source dimension `nSrc` to target dimension `nSrc + J`.
Reproduces `000063`'s flagship numerical example (`nSrc = 1024, nTgt = 1042, m = 2048, J = 18,
σ = 3.2, B = 13, ν = 1/2`, costing `< 0.19` bits and `18` unknowns with tail `≤ 2^{-128}`). -/
def certifyTruncatedGaussianTailCut (srcBits targetBits : Rat) (nSrc m J : Nat)
    (nu sigma : Rat) (B : Nat) (prec : Nat := 16) : Bool :=
  let delta := discreteGaussianTailUpper sigma B prec
  if delta ≥ 1 then false
  else
    let (L, beta, theta) := truncatedGaussianTailCutParams delta m J
    certifyCheapSamplerSecurity srcBits targetBits nSrc m J nu L beta theta prec

end FormalProof4FHE.LWE.Estimator.LPNReductions
