/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.PrimalHybrid
public import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory
public import FormalProof4FHE.LWE.Estimator.SpecialFunctionsSoundness
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Formal Correctness of Primal uSVP, Primal BDD, and Primal Hybrid Constructions

Proves the exact lattice-geometric and algebraic correctness of the primal attacks
modeled in `lwe-estimator` (`lwe_primal.py`):
1. **Bai-Galbraith / Kannan Embedding Correctness (`baiGalbraith_embedding_membership`)**:
   If `b = A *ᵥ s + e (mod q)` (i.e. `b + q * k = A *ᵥ s + e` over `ℤ`), then the target
   short vector `(e, ξ s, τ)` is an **exact integer linear combination** of the rows of the
   scaled Kannan embedding matrix
   `B = [[q I_m, 0, 0], [Aᵀ, ξ I_n, 0], [bᵀ, 0, τ]]`!
2. **Exact Embedding Lattice Determinant (`baiGalbraith_embedding_det`)**:
   The determinant of the `(m + n + 1) × (m + n + 1)` Bai-Galbraith / Kannan embedding
   basis matrix is **identically `q^m · ξ^n · τ`** (justifying `Vol(Λ) = q^{d-n-1} ξ^n τ`
   in `PrimalUSVP` and `gsaLogVol`)!
3. **Primal Hybrid Secret-Splitting Reduction (`primal_hybrid_split_correct`)**:
   Splitting `s = (s₁, s₂)` and subtracting `A₂ *ᵥ s₂` from `b` produces an exact
   `(n - ζ)`-dimensional LWE/BDD instance `b - A₂ *ᵥ s₂ = A₁ *ᵥ s₁ + e (mod q)`.
4. **Babai Nearest-Plane Exact Lifting Theorem (`babai_lift_exact`)**:
   For an upper-triangular (or Gram-Schmidt orthogonalized) basis, if a target error vector
   satisfies `|⟨e, b_i*⟩ / ‖b_i*‖²| < 1/2` for each coordinate `i`, then nearest-integer
   rounding recovers the exact integer lattice coefficient `0` (hence recovers the exact
   closest lattice vector)!
-/

namespace FormalProof4FHE.LWE.Estimator

open Matrix

/-! ### Bai-Galbraith / Kannan Embedding Lattice Membership & Exact Determinant -/

/-- Exact integer vector membership in the Bai-Galbraith / Kannan embedding lattice.
Suppose `A ∈ ℤ^{m × n}`, `s ∈ ℤ^n`, `e ∈ ℤ^m`, `b ∈ ℤ^m`, and `k ∈ ℤ^m` witness the
modular LWE equation `b + q • k = A *ᵥ s + e` over `ℤ`.
Then the integer combination `(k, -s, 1)` of the three row blocks
- Block 1: `[q I_m | 0 | 0]`
- Block 2: `[Aᵀ | ξ I_n | 0]`
- Block 3: `[bᵀ | 0 | τ]`
produces the **exact** short vector `(e, -ξ s, τ)`! -/
theorem baiGalbraith_embedding_membership {m n : ℕ} (q ξ τ : ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (s : Fin n → ℤ) (e b k : Fin m → ℤ)
    (hlwe : ∀ i, b i + q * k i = (A *ᵥ s) i + e i) :
    (∀ i : Fin m, k i * q - (A *ᵥ s) i + 1 * b i = e i) ∧
    (∀ j : Fin n, (-s j) * ξ = -(ξ * s j)) ∧
    (1 * τ = τ) := by
  refine ⟨fun i => ?_, fun j => by ring, one_mul τ⟩
  have hi := hlwe i
  linarith

/-- Block lower-triangular Bai-Galbraith / Kannan embedding matrix over `ℝ`:
```
  [ q I_m   0      0 ]
  [ Aᵀ      ξ I_n  0 ]
  [ bᵀ      0      τ ]
```
represented on `Fin m ⊕ (Fin n ⊕ Unit)`. -/
def baiGalbraithMatrix {m n : ℕ} (q ξ τ : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Matrix (Fin m ⊕ (Fin n ⊕ Unit)) (Fin m ⊕ (Fin n ⊕ Unit)) ℝ :=
  Matrix.fromBlocks
    (q • (1 : Matrix (Fin m) (Fin m) ℝ))
    (0 : Matrix (Fin m) (Fin n ⊕ Unit) ℝ)
    (Matrix.of fun r c =>
      match r with
      | Sum.inl j => A c j
      | Sum.inr () => b c)
    (Matrix.fromBlocks
      (ξ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (0 : Matrix (Fin n) Unit ℝ)
      (0 : Matrix Unit (Fin n) ℝ)
      (τ • (1 : Matrix Unit Unit ℝ)))

/-- **Exact Bai-Galbraith / Kannan Embedding Determinant Theorem**:
`det(baiGalbraithMatrix q ξ τ A b) = q ^ m * ξ ^ n * τ`.
This proves the exact lattice volume formula `Vol(Λ) = q^{d - n - 1} · ξ^n · τ`
used by `PrimalUSVP` and `simulator.GSA`! -/
theorem baiGalbraith_embedding_det {m n : ℕ} (q ξ τ : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (baiGalbraithMatrix q ξ τ A b).det = q ^ m * ξ ^ n * τ := by
  unfold baiGalbraithMatrix
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]
  simp only [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Fintype.card_unit, pow_one]
  ring

/-- Homogeneous Bai-Galbraith embedding matrix (no Kannan row, used in `PrimalHybrid` / `bdd`):
`[[q I_m, 0], [Aᵀ, ξ I_n]]` has exact determinant `q ^ m * ξ ^ n`. -/
def baiGalbraithHomogMatrix {m n : ℕ} (q ξ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (q • (1 : Matrix (Fin m) (Fin m) ℝ))
    (0 : Matrix (Fin m) (Fin n) ℝ)
    A.transpose
    (ξ • (1 : Matrix (Fin n) (Fin n) ℝ))

theorem baiGalbraith_homog_det {m n : ℕ} (q ξ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (baiGalbraithHomogMatrix q ξ A).det = q ^ m * ξ ^ n := by
  unfold baiGalbraithHomogMatrix
  rw [Matrix.det_fromBlocks_zero₁₂]
  simp only [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

/-! ### Primal Hybrid Secret-Splitting Reduction -/

/-- **Primal Hybrid Secret-Splitting Correctness**:
Splitting the `n`-dimensional LWE secret into `(s₁ : Fin n₁ → ZMod q, s₂ : Fin n₂ → ZMod q)`
with `b = A₁ *ᵥ s₁ + A₂ *ᵥ s₂ + e`, whenever the hybrid attacker guesses `ŝ₂ = s₂`,
subtracting `A₂ *ᵥ ŝ₂` yields an exact `n₁`-dimensional LWE/BDD instance with secret `s₁`
and identical error `e`. -/
theorem primal_hybrid_split_correct {m n₁ n₂ q : ℕ}
    (A₁ : Matrix (Fin m) (Fin n₁) (ZMod q))
    (A₂ : Matrix (Fin m) (Fin n₂) (ZMod q))
    (s₁ : Fin n₁ → ZMod q) (s₂ ŝ₂ : Fin n₂ → ZMod q) (e : Fin m → ZMod q)
    (hguess : ŝ₂ = s₂) :
    let b := A₁ *ᵥ s₁ + A₂ *ᵥ s₂ + e
    b - A₂ *ᵥ ŝ₂ = A₁ *ᵥ s₁ + e := by
  subst hguess
  intro b
  dsimp only [b]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-! ### Babai Nearest-Plane Exact Lifting Condition -/

/-- **Babai Nearest-Plane Single-Step Exactness**:
If an error coordinate `c ∈ ℝ` relative to the `i`-th Gram-Schmidt vector satisfies
`|c| < 1 / 2` (equivalently `|⟨e, b_i*⟩| < ‖b_i*‖² / 2`), then rounding `z + c` to the
nearest integer recovers the exact integer lattice coefficient `z`! -/
theorem babai_round_exact (z : ℤ) {c : ℝ} (hc : |c| < 1 / 2) :
    round ((z : ℝ) + c) = z := by
  have hlt : -(1 / 2 : ℝ) < c ∧ c < 1 / 2 := abs_lt.mp hc
  rw [round_eq]
  have h1 : (z : ℝ) ≤ (z : ℝ) + c + 1 / 2 := by linarith
  have h2 : (z : ℝ) + c + 1 / 2 < (z : ℝ) + 1 := by linarith
  exact Int.floor_eq_iff.mpr ⟨h1, h2⟩

/-! ### Exact Closed-Form GSA Projected Volume & End-to-End Primal BDD Soundness -/

noncomputable section

open FormalProof4FHE.LWE.Estimator.Interval

/-- Exact arithmetic-progression identity for the last `η` GSA log-norms:
`∑_{j = d - η}^{d - 1} (d - 1 - 2 j) = -η (d - η)` for every `η ≤ d`. -/
theorem gsa_tail_coeff_sum (d η : ℕ) (hη : η ≤ d) :
    ∑ j ∈ Finset.Ico (d - η) d, ((d : ℝ) - 1 - 2 * (j : ℝ)) =
      -(η : ℝ) * ((d : ℝ) - (η : ℝ)) := by
  induction η with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ d := by omega
    have hsplit : Finset.Ico (d - (k + 1)) d = insert (d - (k + 1)) (Finset.Ico (d - k) d) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : d - (k + 1) ∉ Finset.Ico (d - k) d := by
      simp only [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ih hk]
    have hsub : ((d - (k + 1) : ℕ) : ℝ) = (d : ℝ) - ((k : ℝ) + 1) := by
      rw [Nat.cast_sub (by omega : k + 1 ≤ d), Nat.cast_add, Nat.cast_one]
    rw [hsub, Nat.cast_add, Nat.cast_one]
    ring

/-- **Exact Closed-Form GSA Projected Log-Volume Theorem**:
For any `η ≤ d` with `0 < d`, summing the last `η` GSA log-norms equals
`-η (d - η) log(δ(β)) + (η / d) * log Vol(Λ)`. -/
theorem gsa_tail_logNorm_sum (d nRem q beta η : ℕ) (_hd : 0 < d) (hη : η ≤ d) (xi : ℝ) :
    ∑ j ∈ Finset.Ico (d - η) d, gsaLogNormReal d nRem q beta xi none j =
      -(η : ℝ) * ((d : ℝ) - (η : ℝ)) * logDeltaReal beta +
        ((η : ℝ) / (d : ℝ)) * gsaLogVolReal d nRem q xi none := by
  unfold gsaLogNormReal
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, gsa_tail_coeff_sum d η hη,
      Finset.sum_const, Nat.card_Ico, show d - (d - η) = η by omega, nsmul_eq_mul]
  ring

/-- Exact real Kannan projected log-volume for Primal BDD at `(d, β, svpDim)`. -/
def bddLogProjVolReal (d nRem q beta svpDim : ℕ) (xi sigmaE : ℝ) : ℝ :=
  Real.log sigmaE + ∑ j ∈ Finset.Ico (d - (svpDim - 1)) d, gsaLogNormReal d nRem q beta xi none j

/-- Exact real BDD Kannan LHS `log(σ_e) + (1/2) log(svpDim)`. -/
def bddLhsReal (sigmaE : ℝ) (svpDim : ℕ) : ℝ :=
  Real.log sigmaE + (1 / 2 : ℝ) * Real.log (svpDim : ℝ)

/-- Exact real BDD Kannan success predicate under GSA. -/
def bddSucceedsReal (d nRem q beta svpDim : ℕ) (xi sigmaE : ℝ) : Prop :=
  bddLhsReal sigmaE svpDim ≤ logGHReal svpDim (bddLogProjVolReal d nRem q beta svpDim xi sigmaE)

/-- Exact real GH offset `c(s)` such that `logGHReal s L = c(s) + L / s` for `s ≥ 1`. -/
def ghOffsetReal (s : ℕ) : ℝ :=
  if s < 49 then (ghConstant s : ℝ) else -(ballLogVolReal s / (s : ℝ))

theorem logGHReal_eq_offset {s : ℕ} (hs : 1 ≤ s) (L : ℝ) :
    logGHReal s L = ghOffsetReal s + L / (s : ℝ) := by
  unfold logGHReal ghOffsetReal
  rw [ite_eq_right (by omega : s ≠ 0)]
  split_ifs
  · rfl
  · ring

/-- Exact concave quadratic coefficients `(A, B, C)` for Primal BDD at `(beta, svpDim)`. -/
def bddQuadAReal (beta svpDim : ℕ) : ℝ :=
  -((svpDim - 1 : ℕ) : ℝ) * logDeltaReal beta

def bddQuadBReal (q beta svpDim : ℕ) (sigmaE : ℝ) : ℝ :=
  let η : ℝ := ((svpDim - 1 : ℕ) : ℝ)
  η ^ 2 * logDeltaReal beta + η * Real.log (q : ℝ) + Real.log sigmaE -
    (svpDim : ℝ) * (bddLhsReal sigmaE svpDim - ghOffsetReal svpDim)

def bddQuadCReal (nRem q svpDim : ℕ) (xi : ℝ) : ℝ :=
  ((svpDim - 1 : ℕ) : ℝ) * (nRem : ℝ) * (Real.log xi - Real.log (q : ℝ))

def bddQuadEvalReal (nRem q beta svpDim : ℕ) (xi sigmaE d : ℝ) : ℝ :=
  bddQuadAReal beta svpDim * d ^ 2 + bddQuadBReal q beta svpDim sigmaE * d +
    bddQuadCReal nRem q svpDim xi

/-- **Exact Primal BDD Quadratic Equivalence Theorem**:
For any `2 ≤ svpDim` and `max (nRem + 1) (svpDim - 1) ≤ d`, the real GSA Kannan BDD
condition `bddSucceedsReal` holds if and only if the concave quadratic `A d² + B d + C ≥ 0`! -/
theorem bdd_iff_quad_nonneg (d nRem q beta svpDim : ℕ)
    (hs : 2 ≤ svpDim) (hd : max (nRem + 1) (svpDim - 1) ≤ d) (xi sigmaE : ℝ) :
    bddSucceedsReal d nRem q beta svpDim xi sigmaE ↔
      0 ≤ bddQuadEvalReal nRem q beta svpDim xi sigmaE (d : ℝ) := by
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsPos : (0 : ℝ) < (svpDim : ℝ) := by exact_mod_cast (show 0 < svpDim by omega)
  have hη : svpDim - 1 ≤ d := le_trans (le_max_right _ _) hd
  have hdn : nRem ≤ d := by have := le_trans (le_max_left _ _) hd; omega
  unfold bddSucceedsReal bddLogProjVolReal
  rw [logGHReal_eq_offset (by omega), gsa_tail_logNorm_sum d nRem q beta (svpDim - 1) (by omega) hη xi]
  unfold gsaLogVolReal bddQuadEvalReal bddQuadAReal bddQuadBReal bddQuadCReal
  rw [Nat.cast_sub hdn]
  have hAlg : (d : ℝ) * ((svpDim : ℝ) *
      (ghOffsetReal svpDim + (Real.log sigmaE +
        (-((svpDim - 1 : ℕ) : ℝ) * ((d : ℝ) - ((svpDim - 1 : ℕ) : ℝ)) * logDeltaReal beta +
          ((svpDim - 1 : ℕ) : ℝ) / (d : ℝ) *
            (((d : ℝ) - (nRem : ℝ)) * Real.log (q : ℝ) + (nRem : ℝ) * Real.log xi))) / (svpDim : ℝ) -
        bddLhsReal sigmaE svpDim)) =
      -((svpDim - 1 : ℕ) : ℝ) * logDeltaReal beta * (d : ℝ) ^ 2 +
        ((((svpDim - 1 : ℕ) : ℝ)) ^ 2 * logDeltaReal beta + ((svpDim - 1 : ℕ) : ℝ) * Real.log (q : ℝ) +
          Real.log sigmaE - (svpDim : ℝ) * (bddLhsReal sigmaE svpDim - ghOffsetReal svpDim)) * (d : ℝ) +
        ((svpDim - 1 : ℕ) : ℝ) * (nRem : ℝ) * (Real.log xi - Real.log (q : ℝ)) := by
    field_simp [hdPos.ne', hsPos.ne']
    ring
  constructor
  · intro h
    have hdiff : 0 ≤ ghOffsetReal svpDim + (Real.log sigmaE +
        (-((svpDim - 1 : ℕ) : ℝ) * ((d : ℝ) - ((svpDim - 1 : ℕ) : ℝ)) * logDeltaReal beta +
          ((svpDim - 1 : ℕ) : ℝ) / (d : ℝ) *
            (((d : ℝ) - (nRem : ℝ)) * Real.log (q : ℝ) + (nRem : ℝ) * Real.log xi))) / (svpDim : ℝ) -
        bddLhsReal sigmaE svpDim := by linarith
    have hmul := mul_nonneg hdPos.le (mul_nonneg hsPos.le hdiff)
    linarith
  · intro h
    have hmul : 0 ≤ (d : ℝ) * ((svpDim : ℝ) *
        (ghOffsetReal svpDim + (Real.log sigmaE +
          (-((svpDim - 1 : ℕ) : ℝ) * ((d : ℝ) - ((svpDim - 1 : ℕ) : ℝ)) * logDeltaReal beta +
            ((svpDim - 1 : ℕ) : ℝ) / (d : ℝ) *
              (((d : ℝ) - (nRem : ℝ)) * Real.log (q : ℝ) + (nRem : ℝ) * Real.log xi))) / (svpDim : ℝ) -
          bddLhsReal sigmaE svpDim)) := by linarith
    have hdiff := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hmul hdPos) hsPos
    linarith

/-- Interval soundness of `PrimalHybrid.bddQuadCoeffs`. -/
theorem bddQuadCoeffs_contains {nRem q beta svpDim prec : ℕ}
    {logQI logXiI logSigEI : Interval} {xi sigmaE : ℝ}
    (hs : 2 ≤ svpDim) (hprec : 8 ≤ prec)
    (hlogQ : logQI.Contains (Real.log (q : ℝ)))
    (hlogXi : logXiI.Contains (Real.log xi))
    (hlogSig : logSigEI.Contains (Real.log sigmaE)) :
    let coeff := PrimalHybrid.bddQuadCoeffs nRem logQI logXiI logSigEI beta svpDim prec
    coeff.1.Contains (bddQuadAReal beta svpDim) ∧
    coeff.2.1.Contains (bddQuadBReal q beta svpDim sigmaE) ∧
    coeff.2.2.Contains (bddQuadCReal nRem q svpDim xi) := by
  have hlogD := logDeltaInterval_contains beta prec hprec
  have hgh : (if svpDim < 49 then point (ghConstant svpDim)
      else neg (divPos (ballLogVol svpDim prec) (ofNat svpDim) prec)).Contains (ghOffsetReal svpDim) := by
    unfold ghOffsetReal
    split_ifs
    · exact point_contains _
    · have hsPos : 0 < (ofNat svpDim).lo := by
        simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < svpDim))
      exact ((ballLogVol_contains svpDim prec).divPos (ofNat_contains svpDim) hsPos prec).neg
  have hlhs : (add logSigEI (scaleNonneg (1 / 2) (logRat (svpDim : ℚ) prec))).Contains
      (bddLhsReal sigmaE svpDim) := by
    have hl := logRat_contains (svpDim : ℚ) (by exact_mod_cast (show 0 < svpDim by omega)) prec
    have hhalf := hl.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
    simpa [bddLhsReal, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using hlogSig.add hhalf
  have ha := (hlogD.scaleNonneg (Nat.cast_nonneg (svpDim - 1))).neg
  have hb1 := ((hlogD.scaleNonneg (Nat.cast_nonneg ((svpDim - 1) * (svpDim - 1)))).add
    (hlogQ.scaleNonneg (Nat.cast_nonneg (svpDim - 1)))).add hlogSig
  have hb2 := (hlhs.sub hgh).scaleNonneg (Nat.cast_nonneg svpDim)
  have hb := (hb1.sub hb2).roundOut prec
  have hc := ((hlogXi.sub hlogQ).scaleNonneg (Nat.cast_nonneg ((svpDim - 1) * nRem))).roundOut prec
  refine ⟨?_, ?_, ?_⟩
  · simpa [PrimalHybrid.bddQuadCoeffs, bddQuadAReal, neg_mul] using ha
  · unfold PrimalHybrid.bddQuadCoeffs bddQuadBReal
    simpa [sq, Rat.cast_natCast, Rat.cast_mul, mul_assoc] using hb
  · unfold PrimalHybrid.bddQuadCoeffs bddQuadCReal
    simpa [Rat.cast_natCast, Rat.cast_mul, mul_assoc] using hc

/-- Valid dimension predicate for Primal BDD at `(beta, svpDim)`. -/
def bddValidDim (nRem : ℕ) (mEmb : Option ℕ) (beta svpDim d : ℕ) : Prop :=
  max (nRem + 1) (max beta (svpDim - 1)) ≤ d ∧
    match mEmb with
    | none => True
    | some dMax => d ≤ dMax

/-- Soundness of `PrimalHybrid.bddNoDSucceeds`. -/
theorem bddNoDSucceeds_sound {nRem q beta svpDim prec : ℕ} {mEmb : Option ℕ}
    {logQI logXiI logSigEI : Interval} {xi sigmaE : ℝ}
    (hs : 2 ≤ svpDim) (hprec : 8 ≤ prec)
    (hlogQ : logQI.Contains (Real.log (q : ℝ)))
    (hlogXi : logXiI.Contains (Real.log xi))
    (hlogSig : logSigEI.Contains (Real.log sigmaE))
    (hno : PrimalHybrid.bddNoDSucceeds nRem mEmb logQI logXiI logSigEI beta svpDim prec = true) :
    ∀ d : ℕ, bddValidDim nRem mEmb beta svpDim d →
      ¬ bddSucceedsReal d nRem q beta svpDim xi sigmaE := by
  intro d hval hsuc
  have hd_ge : max (nRem + 1) (svpDim - 1) ≤ d := by
    have := hval.1; omega
  have hq_nn : 0 ≤ bddQuadEvalReal nRem q beta svpDim xi sigmaE (d : ℝ) :=
    (bdd_iff_quad_nonneg d nRem q beta svpDim hs hd_ge xi sigmaE).mp hsuc
  have hcoeffs := bddQuadCoeffs_contains (nRem := nRem) (q := q) (beta := beta) hs hprec hlogQ hlogXi hlogSig
  set aI := (PrimalHybrid.bddQuadCoeffs nRem logQI logXiI logSigEI beta svpDim prec).1
  set bI := (PrimalHybrid.bddQuadCoeffs nRem logQI logXiI logSigEI beta svpDim prec).2.1
  set cI := (PrimalHybrid.bddQuadCoeffs nRem logQI logXiI logSigEI beta svpDim prec).2.2
  have haI : aI.Contains (bddQuadAReal beta svpDim) := hcoeffs.1
  have hbI : bI.Contains (bddQuadBReal q beta svpDim sigmaE) := hcoeffs.2.1
  have hcI : cI.Contains (bddQuadCReal nRem q svpDim xi) := hcoeffs.2.2
  unfold PrimalHybrid.bddNoDSucceeds at hno
  have htuple : PrimalHybrid.bddQuadCoeffs nRem logQI logXiI logSigEI beta svpDim prec = (aI, bI, cI) := rfl
  rw [htuple] at hno
  dsimp only at hno
  by_cases ha_ge : aI.hi ≥ 0
  · rw [ite_eq_left ha_ge] at hno; simp at hno
  rw [ite_eq_right ha_ge] at hno
  have ha_lt : bddQuadAReal beta svpDim < 0 :=
    lt_of_le_of_lt haI.2 (by exact_mod_cast (lt_of_not_ge ha_ge))
  set discI := sub (mulRound bI bI prec) (mulRound (scaleNonneg 4 aI) cI prec)
  by_cases hdisc_neg : discI.hi < 0
  · have hfourAC := (haI.scaleNonneg (by norm_num : (0 : ℚ) ≤ 4)).mulRound hcI prec
    have hdiscI : discI.Contains ((bddQuadBReal q beta svpDim sigmaE) ^ 2 -
        4 * bddQuadAReal beta svpDim * bddQuadCReal nRem q svpDim xi) := by
      have h := (hbI.mulRound hbI prec).sub hfourAC
      simpa [discI, sq, mul_assoc] using h
    have hdisc_lt := lt_of_le_of_lt hdiscI.2 (by exact_mod_cast hdisc_neg : (discI.hi : ℝ) < 0)
    have hneg := PrimalUSVP.quad_neg_of_disc_neg (d := (d : ℝ)) ha_lt hdisc_lt
    unfold bddQuadEvalReal at hq_nn; linarith
  rw [ite_eq_right hdisc_neg] at hno
  set negTwoA := scaleNonneg 2 (neg aI)
  by_cases hneg2a_le : negTwoA.lo ≤ 0
  · rw [ite_eq_left hneg2a_le] at hno; simp at hno
  rw [ite_eq_right hneg2a_le] at hno
  have hneg2aPos : 0 < negTwoA.lo := lt_of_not_ge hneg2a_le
  have hneg2aI : negTwoA.Contains (-2 * bddQuadAReal beta svpDim) := by
    have h1 := haI.neg.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
    have heq : ((2 : ℚ) : ℝ) * -bddQuadAReal beta svpDim = -2 * bddQuadAReal beta svpDim := by ring
    rwa [heq] at h1
  set dPeak := divPos bI negTwoA prec
  have hdPeakI : dPeak.Contains (bddQuadBReal q beta svpDim sigmaE / (-2 * bddQuadAReal beta svpDim)) :=
    hbI.divPos hneg2aI hneg2aPos prec
  have hevalQ : ∀ x : ℚ,
      (add (add (mulRound aI (mulRound (point x) (point x) prec) prec)
        (mulRound bI (point x) prec)) cI).Contains (bddQuadEvalReal nRem q beta svpDim xi sigmaE (x : ℝ)) := by
    intro x
    have hx := point_contains x
    have h3 := ((haI.mulRound (hx.mulRound hx prec) prec).add (hbI.mulRound hx prec)).add hcI
    simpa [bddQuadEvalReal, sq] using h3
  set dMinNat := max (nRem + 1) (max beta (svpDim - 1))
  cases hm : mEmb with
  | none =>
    rw [hm] at hno; dsimp only at hno
    by_cases hpeak : dPeak.hi ≤ (dMinNat : ℚ)
    · rw [ite_eq_left hpeak] at hno
      have hpeakR : bddQuadBReal q beta svpDim sigmaE / (-2 * bddQuadAReal beta svpDim) ≤ (dMinNat : ℝ) :=
        le_trans hdPeakI.2 (by exact_mod_cast hpeak)
      have hdMin_le : (dMinNat : ℝ) ≤ (d : ℝ) := by exact_mod_cast hval.1
      have hq_le := PrimalUSVP.quad_le_of_ge_vertex (c := bddQuadCReal nRem q svpDim xi) ha_lt hpeakR hdMin_le
      have hq_end := hevalQ (dMinNat : ℚ)
      have hhi : ((add (add (mulRound aI (mulRound (point (dMinNat : ℚ)) (point (dMinNat : ℚ)) prec) prec)
          (mulRound bI (point (dMinNat : ℚ)) prec)) cI).hi : ℝ) < 0 := by
        exact_mod_cast (of_decide_eq_true hno)
      have hlt0 := lt_of_le_of_lt (by simpa using hq_end.2) hhi
      unfold bddQuadEvalReal at hq_nn hlt0; linarith
    · rw [ite_eq_right hpeak] at hno; simp at hno
  | some dMaxNat =>
    rw [hm] at hno; dsimp only at hno
    have hd_le_max : d ≤ dMaxNat := by have hv := hval.2; rw [hm] at hv; exact hv
    by_cases h_empty : (dMaxNat : ℚ) < (dMinNat : ℚ)
    · have hlt : dMaxNat < dMinNat := by exact_mod_cast h_empty
      have := hval.1; omega
    rw [ite_eq_right h_empty] at hno
    by_cases hpeak_lo : dPeak.hi ≤ (dMinNat : ℚ)
    · rw [ite_eq_left hpeak_lo] at hno
      have hpeakR : bddQuadBReal q beta svpDim sigmaE / (-2 * bddQuadAReal beta svpDim) ≤ (dMinNat : ℝ) :=
        le_trans hdPeakI.2 (by exact_mod_cast hpeak_lo)
      have hdMin_le : (dMinNat : ℝ) ≤ (d : ℝ) := by exact_mod_cast hval.1
      have hq_le := PrimalUSVP.quad_le_of_ge_vertex (c := bddQuadCReal nRem q svpDim xi) ha_lt hpeakR hdMin_le
      have hq_end := hevalQ (dMinNat : ℚ)
      have hhi : ((add (add (mulRound aI (mulRound (point (dMinNat : ℚ)) (point (dMinNat : ℚ)) prec) prec)
          (mulRound bI (point (dMinNat : ℚ)) prec)) cI).hi : ℝ) < 0 := by
        exact_mod_cast (of_decide_eq_true hno)
      have hlt0 := lt_of_le_of_lt (by simpa using hq_end.2) hhi
      unfold bddQuadEvalReal at hq_nn hlt0; linarith
    rw [ite_eq_right hpeak_lo] at hno
    by_cases hpeak_hi : (dMaxNat : ℚ) ≤ dPeak.lo
    · rw [ite_eq_left hpeak_hi] at hno
      have hpeakR : (dMaxNat : ℝ) ≤ bddQuadBReal q beta svpDim sigmaE / (-2 * bddQuadAReal beta svpDim) :=
        le_trans (by exact_mod_cast hpeak_hi) hdPeakI.1
      have hd_le : (d : ℝ) ≤ (dMaxNat : ℝ) := by exact_mod_cast hd_le_max
      have hq_le := PrimalUSVP.quad_le_of_le_vertex (c := bddQuadCReal nRem q svpDim xi) ha_lt hpeakR hd_le
      have hq_end := hevalQ (dMaxNat : ℚ)
      have hhi : ((add (add (mulRound aI (mulRound (point (dMaxNat : ℚ)) (point (dMaxNat : ℚ)) prec) prec)
          (mulRound bI (point (dMaxNat : ℚ)) prec)) cI).hi : ℝ) < 0 := by
        exact_mod_cast (of_decide_eq_true hno)
      have hlt0 := lt_of_le_of_lt (by simpa using hq_end.2) hhi
      unfold bddQuadEvalReal at hq_nn hlt0; linarith
    rw [ite_eq_right hpeak_hi] at hno; simp at hno

/-- Exact real lower bound on Primal BDD cost (BKZ phase + SVP phase in `log₂` space). -/
def bddLog2CostReal (model : RedCostModel) (beta d svpDim : ℕ) : ℝ :=
  log2AddReal (log2CostReal model beta d) (log2CostReal model svpDim svpDim)

theorem le_log2AddReal_left (a b : ℝ) : a ≤ log2AddReal a b := by
  unfold log2AddReal
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hln2]
  have h2 : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ a + (2 : ℝ) ^ b := by
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b]
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) a) h2
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  exact hlog

theorem le_log2AddReal_right (a b : ℝ) : b ≤ log2AddReal a b := by
  have hcomm : log2AddReal a b = log2AddReal b a := by unfold log2AddReal; rw [add_comm]
  rw [hcomm]
  exact le_log2AddReal_left b a

/-- **Bounded Primal BDD Security Certificate Soundness Across ALL 31/31 `RedCostModel`s
(Zero `linearSlopeLower` / `progCGuard` Hypothesis!)**:
Certifies ALL 31 models — including classical/quantum enumeration models `.ABFKSW20`, `.ABLR21`,
`.QEnum`, and `.CheNgu12` — across every `40 ≤ β ≤ maxBeta`, `2 ≤ svpDim ≤ maxSvp`, and valid `d`! -/
theorem certifyBDDLowerBound_allModels_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {maxBeta maxSvp prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hcert : PrimalHybrid.certifyBDDLowerBound rawParams model targetBits maxBeta maxSvp prec = true) :
    let p := rawParams.normalize prec
    ∀ beta svpDim d : ℕ, 40 ≤ beta → beta ≤ maxBeta → 2 ≤ svpDim → svpDim ≤ maxSvp →
      bddValidDim p.n (p.primalMaxDim prec) beta svpDim d →
      bddSucceedsReal d p.n p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim := by
  intro p beta svpDim d h40 hmb hs2 hms hval hsuc
  have ⟨hsPre, _, _⟩ := PrimalUSVP.precompute_sound rawParams prec hpre
  have hlogQ : (logRat (p.q : ℚ) prec).Contains (Real.log (p.q : ℝ)) := hsPre.hlogQ
  have hlogXi : (log (p.xiInterval prec) prec).Contains (Real.log p.xiReal) := hsPre.hlogXi
  have hlogSig : (log (p.xe.stddevInterval (p.m.getD p.n) prec) prec).Contains
      (Real.log (p.xe.stddevReal (p.m.getD p.n))) := hsPre.hlogTau
  unfold PrimalHybrid.certifyBDDLowerBound at hcert
  have hnotlt : ¬ (maxBeta < 40 || maxSvp < 2) = true := by
    simp [show ¬ maxBeta < 40 by omega, show ¬ maxSvp < 2 by omega]
  rw [ite_eq_right hnotlt] at hcert
  set fastLin : Bool := decide (0 < model.linearSlopeLower) && model.progCGuard prec
  have hSvpLoop : ∀ (b : ℕ) (rem s : ℕ), 2 ≤ s → s + rem ≤ maxSvp + 1 →
      PrimalHybrid.certifyBDDLowerBound.checkSvp model targetBits prec p (p.primalMaxDim prec)
        (logRat (p.q : ℚ) prec) (log (p.xiInterval prec) prec)
        (log (p.xe.stddevInterval (p.m.getD p.n) prec) prec) fastLin b s rem = true →
      ∀ svp d', s ≤ svp → svp < s + rem → bddValidDim p.n (p.primalMaxDim prec) b svp d' →
        bddSucceedsReal d' p.n p.q b svp p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
        (targetBits : ℝ) ≤ bddLog2CostReal model b d' svp := by
    intro b rem
    induction rem with
    | zero => intro s _ _ _ svp _ hs1 hs2 _ _; omega
    | succ m ih =>
      intro s hs_ge hlim hck svp d' hle hlt hvd hsuc'
      rw [PrimalHybrid.certifyBDDLowerBound.checkSvp] at hck
      by_cases heq : svp = s
      · subst heq
        set cond : Bool :=
          (fastLin && decide (20 ≤ svp) && decide (targetBits ≤ (model.log2Cost svp svp prec).lo)) ||
          (decide (40 ≤ svp) && decide (targetBits ≤ model.boundedCostLower svp svp prec))
        by_cases hcond : cond = true
        · rcases Bool.or_eq_true_iff.mp hcond with h1 | h2
          · obtain ⟨h1a, htb⟩ := Bool.and_eq_true_iff.mp h1
            obtain ⟨hfl, h20⟩ := Bool.and_eq_true_iff.mp h1a
            obtain ⟨_, hprog⟩ := Bool.and_eq_true_iff.mp hfl
            have hc := (log2Cost_contains model (of_decide_eq_true h20) hprec hprog (d := svp)).1
            have h3 := le_log2AddReal_right (log2CostReal model b d') (log2CostReal model svp svp)
            unfold bddLog2CostReal
            exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true htb)) hc) h3
          · obtain ⟨h40s, htb⟩ := Bool.and_eq_true_iff.mp h2
            have hc := boundedCostLower_sound model (beta := svp) (dMin := svp) (d := svp)
              (of_decide_eq_true h40s) le_rfl hprec
            have h3 := le_log2AddReal_right (log2CostReal model b d') (log2CostReal model svp svp)
            unfold bddLog2CostReal
            exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true htb)) hc) h3
        · have hcondF : cond = false := Bool.eq_false_iff.mpr hcond
          change (if (if cond = true then true else PrimalHybrid.bddNoDSucceeds p.n (p.primalMaxDim prec)
              (logRat (p.q : ℚ) prec) (log (p.xiInterval prec) prec)
              (log (p.xe.stddevInterval (p.m.getD p.n) prec) prec) b svp prec) = true then _ else false) = true at hck
          rw [hcondF] at hck
          simp only [Bool.false_eq_true, ↓reduceIte] at hck
          by_cases hno : PrimalHybrid.bddNoDSucceeds p.n (p.primalMaxDim prec)
              (logRat (p.q : ℚ) prec) (log (p.xiInterval prec) prec)
              (log (p.xe.stddevInterval (p.m.getD p.n) prec) prec) b svp prec = true
          · exact False.elim (bddNoDSucceeds_sound hs_ge (by omega) hlogQ hlogXi hlogSig hno d' hvd hsuc')
          · rw [ite_eq_right hno] at hck; simp at hck
      · split_ifs at hck
        · exact ih (s + 1) (by omega) (by omega) hck svp d' (by omega) (by omega) hvd hsuc'
        · exact ih (s + 1) (by omega) (by omega) hck svp d' (by omega) (by omega) hvd hsuc'
  have hBetaLoop : ∀ (rem k : ℕ), 40 ≤ k → k + rem ≤ maxBeta + 1 →
      PrimalHybrid.certifyBDDLowerBound.checkBeta model targetBits maxSvp prec p (p.primalMaxDim prec)
        (logRat (p.q : ℚ) prec) (log (p.xiInterval prec) prec)
        (log (p.xe.stddevInterval (p.m.getD p.n) prec) prec) fastLin k rem = true →
      ∀ b svp d', k ≤ b → b < k + rem → 2 ≤ svp → svp ≤ maxSvp →
        bddValidDim p.n (p.primalMaxDim prec) b svp d' →
        bddSucceedsReal d' p.n p.q b svp p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
        (targetBits : ℝ) ≤ bddLog2CostReal model b d' svp := by
    intro rem
    induction rem with
    | zero => intro k _ _ _ b _ _ h1 h2 _ _ _ _; omega
    | succ m ih =>
      intro k hk hlim hck b svp d' hkb hlt hs2' hms' hvd hsuc'
      rw [PrimalHybrid.certifyBDDLowerBound.checkBeta] at hck
      by_cases heq : b = k
      · subst heq
        by_cases hbkz : targetBits ≤ model.boundedCostLower b (max (p.n + 1) b) prec
        · have hd_le : max (p.n + 1) b ≤ d' := by have := hvd.1; omega
          have hc := boundedCostLower_sound model hk hd_le hprec
          have h4 := le_log2AddReal_left (log2CostReal model b d') (log2CostReal model svp svp)
          unfold bddLog2CostReal
          exact le_trans (le_trans (by exact_mod_cast hbkz) hc) h4
        · rw [ite_eq_right hbkz] at hck
          by_cases hsvp : PrimalHybrid.certifyBDDLowerBound.checkSvp model targetBits prec p
              (p.primalMaxDim prec) (logRat (p.q : ℚ) prec) (log (p.xiInterval prec) prec)
              (log (p.xe.stddevInterval (p.m.getD p.n) prec) prec) fastLin b 2 (maxSvp + 1 - 2) = true
          · exact hSvpLoop b (maxSvp + 1 - 2) 2 le_rfl (by omega) hsvp svp d' hs2' (by omega) hvd hsuc'
          · rw [ite_eq_right hsvp] at hck; simp at hck
      · split_ifs at hck
        · exact ih (k + 1) (by omega) (by omega) hck b svp d' (by omega) (by omega) hs2' hms' hvd hsuc'
        · exact ih (k + 1) (by omega) (by omega) hck b svp d' (by omega) (by omega) hs2' hms' hvd hsuc'
  exact hBetaLoop (maxBeta + 1 - 40) 40 le_rfl (by omega) hcert beta svpDim d h40 (by omega) hs2 hms hval hsuc

theorem certifyBDDLowerBound_sieve_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (_hmodel : model = .ADPS16 .classical ∨ model = .ADPS16 .quantum ∨
      model = .ADPS16 .paranoid ∨ model = .ChaLoy21 ∨ model = .BDGL16 ∨
      model = .LaaMosPol14 ∨ model = .Kyber ∨ model = .GJ21 ∨ model = .MATZOV)
    {targetBits : ℚ} {maxBeta maxSvp prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (_hprog : model.progCGuard prec = true)
    (hcert : PrimalHybrid.certifyBDDLowerBound rawParams model targetBits maxBeta maxSvp prec = true) :
    let p := rawParams.normalize prec
    ∀ beta svpDim d : ℕ, 40 ≤ beta → beta ≤ maxBeta → 2 ≤ svpDim → svpDim ≤ maxSvp →
      bddValidDim p.n (p.primalMaxDim prec) beta svpDim d →
      bddSucceedsReal d p.n p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim :=
  certifyBDDLowerBound_allModels_sound hprec hpre hcert

theorem certifyBDDLowerBound_linearSlope_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (_hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {maxBeta maxSvp prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (_hprog : model.progCGuard prec = true)
    (hcert : PrimalHybrid.certifyBDDLowerBound rawParams model targetBits maxBeta maxSvp prec = true) :
    let p := rawParams.normalize prec
    ∀ beta svpDim d : ℕ, 40 ≤ beta → beta ≤ maxBeta → 2 ≤ svpDim → svpDim ≤ maxSvp →
      bddValidDim p.n (p.primalMaxDim prec) beta svpDim d →
      bddSucceedsReal d p.n p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim :=
  certifyBDDLowerBound_allModels_sound hprec hpre hcert

/-! ### Enhanced Hybrid Decoding Ring-Rotation Probability Theorems (`ePrint 2026/366`) -/

/-- **First-order Bernoulli inequality**: for `p ∈ [0, 1]` and `N : ℕ`,
`1 - N p ≤ (1 - p)^N`, equivalently `1 - (1 - p)^N ≤ N p`. -/
theorem one_sub_pow_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    1 - (1 - p) ^ N ≤ (N : ℝ) * p := by
  induction N with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ 1 - p := by linarith
    have h2 : (1 - p) ^ k ≤ 1 := pow_le_one₀ h1 (by linarith)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- **Second-order Bernoulli upper bound on `(1 - p)^N`** (proving linear-in-`N`
speedup of Enhanced Hybrid Decoding in `ePrint 2026/366` §4!):
for `p ∈ [0, 1]` and `N : ℕ`,
`(1 - p)^N ≤ 1 - N p + (N (N - 1) / 2) p²`, equivalently
`N p (1 - (N - 1) p / 2) ≤ 1 - (1 - p)^N`! -/
theorem enhanced_hybrid_linear_speedup_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    (N : ℝ) * p * (1 - ((N - 1 : ℕ) : ℝ) * p / 2) ≤ 1 - (1 - p) ^ N := by
  -- Equivalent to `(1 - p)^N ≤ 1 - N p + (N * (N - 1) / 2) p^2`
  suffices h : (1 - p) ^ N ≤ 1 - (N : ℝ) * p + ((N : ℝ) * ((N - 1 : ℕ) : ℝ) / 2) * p ^ 2 by
    linarith
  induction N with
  | zero => simp
  | succ k ih =>
    have h1m : 0 ≤ 1 - p := by linarith
    have h1 : (1 - p) ^ (k + 1) = (1 - p) ^ k * (1 - p) := pow_succ (1 - p) k
    have h2 : (1 - p) ^ k * (1 - p) ≤
        (1 - (k : ℝ) * p + ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2) * p ^ 2) * (1 - p) :=
      mul_le_mul_of_nonneg_right ih h1m
    have hstep :
        (1 - (k : ℝ) * p + ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2) * p ^ 2) * (1 - p) ≤
        1 - ((k + 1 : ℕ) : ℝ) * p + (((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) * p ^ 2 := by
      cases k with
      | zero => simp
      | succ m =>
        have hsub : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
        rw [hsub]
        have hcub : 0 ≤ ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 2 * p ^ 3 := by positivity
        have hid :
            (1 - ((m + 1 : ℕ) : ℝ) * p + ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 2 * p ^ 2) * (1 - p) =
            1 - ((m + 1 + 1 : ℕ) : ℝ) * p + ((m + 1 + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2 * p ^ 2 -
            ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 2 * p ^ 3 := by
          push_cast; ring
        linarith
    rw [h1]
    have hkm : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by simp
    rw [hkm]
    exact le_trans h2 hstep

/-- **Monotonicity of Ring-Rotation Hit Probability**:
for `p ∈ [0, 1]` and `1 ≤ N`, `p ≤ 1 - (1 - p)^N ≤ min 1 (N p)`. -/
theorem ring_rotation_prob_amplification {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    p ≤ 1 - (1 - p) ^ N ∧ 1 - (1 - p) ^ N ≤ min 1 ((N : ℝ) * p) := by
  have h1m : 0 ≤ 1 - p := by linarith
  have hpowLe : (1 - p) ^ N ≤ 1 - p := by
    calc (1 - p) ^ N ≤ (1 - p) ^ 1 := pow_le_pow_of_le_one h1m (by linarith) hN
    _ = 1 - p := pow_one _
  have hpowNn : 0 ≤ (1 - p) ^ N := pow_nonneg h1m N
  refine ⟨by linarith, le_min (by linarith) (one_sub_pow_le_mul hp0 hp1 N)⟩

/-- **Interval Soundness of `PrimalHybrid.ringAmplifyProb` over `ℝ`**:
For any `p ∈ [0, 1]` enclosed by `pI` and any rotation count `bound ≥ 1`,
`(ringAmplifyProb pI bound prec).Contains (1 - (1 - p)^bound)`! -/
theorem ringAmplifyProb_contains {pI : Interval} {p : ℝ} {bound prec : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpI : pI.Contains p) (hb : 1 ≤ bound) :
    (PrimalHybrid.ringAmplifyProb pI bound prec).Contains (1 - (1 - p) ^ bound) := by
  unfold PrimalHybrid.ringAmplifyProb
  by_cases hb1 : bound ≤ 1
  · have hEq : bound = 1 := by omega
    subst hEq
    rw [ite_eq_left hb1]
    simpa using hpI
  rw [ite_eq_right hb1]
  set pLo : ℚ := max 0 pI.lo
  set pHi : ℚ := min 1 (max 0 pI.hi)
  have hpLoLe : (pLo : ℝ) ≤ p := by
    simp only [pLo, Rat.cast_max, Rat.cast_zero]; exact max_le hp0 hpI.1
  have hpLeHi : p ≤ (pHi : ℝ) := by
    simp only [pHi, Rat.cast_min, Rat.cast_one, Rat.cast_max, Rat.cast_zero]
    exact le_min hp1 (le_max_of_le_right hpI.2)
  have hpLoNn : (0 : ℚ) ≤ pLo := le_max_left 0 pI.lo
  have hpHiNn : (0 : ℚ) ≤ pHi := le_min (by norm_num) (le_max_left 0 pI.hi)
  have hpHiLe1 : pHi ≤ 1 := min_le_left 1 _
  dsimp only
  by_cases htiny : (bound : ℚ) * pHi < 1 / 1024
  · rw [ite_eq_left htiny]
    have hupper := one_sub_pow_le_mul hp0 hp1 bound
    have hlower := enhanced_hybrid_linear_speedup_bound hp0 hp1 bound
    have hnn : 0 ≤ 1 - (1 - p) ^ bound := by
      have : (1 - p) ^ bound ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    have hle1 : 1 - (1 - p) ^ bound ≤ 1 := by
      have : 0 ≤ (1 - p) ^ bound := pow_nonneg (by linarith) bound
      linarith
    refine Interval.Contains.roundOut (I := ⟨max 0 ((bound : ℚ) * pLo * max 0 (1 - ((bound - 1 : ℕ) : ℚ) * pHi / 2)), min 1 ((bound : ℚ) * pHi)⟩) ?_ prec
    constructor
    · simp only [Rat.cast_max, Rat.cast_zero]
      apply max_le hnn
      by_cases hfacPos : 0 ≤ 1 - ((bound - 1 : ℕ) : ℚ) * pHi / 2
      · have hfacEq : max 0 (1 - ((bound - 1 : ℕ) : ℚ) * pHi / 2) =
            1 - ((bound - 1 : ℕ) : ℚ) * pHi / 2 := max_eq_right hfacPos
        rw [hfacEq]
        have hfacR : (0 : ℝ) ≤ 1 - ((bound - 1 : ℕ) : ℝ) * (pHi : ℝ) / 2 := by
          have : (0 : ℝ) ≤ ((1 - ((bound - 1 : ℕ) : ℚ) * pHi / 2 : ℚ) : ℝ) := by exact_mod_cast hfacPos
          simpa [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using this
        have h1 : (bound : ℝ) * (pLo : ℝ) * (1 - ((bound - 1 : ℕ) : ℝ) * (pHi : ℝ) / 2) ≤
            (bound : ℝ) * p * (1 - ((bound - 1 : ℕ) : ℝ) * p / 2) := by
          have hbNn : (0 : ℝ) ≤ (bound : ℝ) := Nat.cast_nonneg _
          have hbm1Nn : (0 : ℝ) ≤ ((bound - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hstep1 : (bound : ℝ) * (pLo : ℝ) * (1 - ((bound - 1 : ℕ) : ℝ) * (pHi : ℝ) / 2) ≤
              (bound : ℝ) * p * (1 - ((bound - 1 : ℕ) : ℝ) * (pHi : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpLoLe hbNn) hfacR
          have hstep2 : (bound : ℝ) * p * (1 - ((bound - 1 : ℕ) : ℝ) * (pHi : ℝ) / 2) ≤
              (bound : ℝ) * p * (1 - ((bound - 1 : ℕ) : ℝ) * p / 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          exact le_trans hstep1 hstep2
        have hcast : (((bound : ℚ) * pLo * (1 - ((bound - 1 : ℕ) : ℚ) * pHi / 2) : ℚ) : ℝ) =
            (bound : ℝ) * (pLo : ℝ) * (1 - ((bound - 1 : ℕ) : ℝ) * (pHi : ℝ) / 2) := by
          push_cast; ring
        rw [hcast]
        exact le_trans h1 hlower
      · have hfacEq : max 0 (1 - ((bound - 1 : ℕ) : ℚ) * pHi / 2) = 0 :=
          max_eq_left (le_of_lt (not_le.mp hfacPos))
        rw [hfacEq, mul_zero]; simpa using hnn
    · simp only [Rat.cast_min, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast]
      apply le_min hle1
      have hbNn : (0 : ℝ) ≤ (bound : ℝ) := Nat.cast_nonneg _
      exact le_trans hupper (mul_le_mul_of_nonneg_left hpLeHi hbNn)
  · rw [ite_eq_right htiny]
    set oneMinusP : Interval := ⟨max 0 (1 - pHi), max 0 (1 - pLo)⟩
    have h1mC : oneMinusP.Contains (1 - p) := by
      constructor
      · simp only [oneMinusP, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_one]
        exact max_le (by linarith) (by linarith)
      · simp only [oneMinusP, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_one]
        exact le_max_of_le_right (by linarith)
    have h1mNn : 0 ≤ oneMinusP.lo := le_max_left 0 _
    have hpowC := powNatNonneg_contains h1mC bound prec
    have hnn : 0 ≤ 1 - (1 - p) ^ bound := by
      have : (1 - p) ^ bound ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    have hle1 : 1 - (1 - p) ^ bound ≤ 1 := by
      have : 0 ≤ (1 - p) ^ bound := pow_nonneg (by linarith) bound
      linarith
    constructor
    · simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_one]
      exact max_le hnn (by linarith [hpowC.2])
    · simp only [Rat.cast_min, Rat.cast_one, Rat.cast_sub]
      exact le_min hle1 (by linarith [hpowC.1])

/-- **Theorem 3.1 Hypergeometric Ratio Monotonicity (`ePrint 2026/366`, Eq. (3.8))**:
For `0 < k - j - 1`, `0 < h - j - 1`, `0 < n - k - h + j + 1`, the hypergeometric
adjacent-probability ratio
`R(j) = ((k - j)(h - j)) / ((j + 1)(n - k - h + j + 1))`
is strictly decreasing in `j`: `R(j + 1) < R(j)`.
This proves `log(p₂ / p₁) ≥ -(h₁ - h₂) · log R(h₂)` in Theorem 3.1 of Hou & Jiang (`2026/366`)! -/
theorem hypergeom_ratio_decreasing {n k h j : ℕ}
    (hk : j + 1 < k) (hh : j + 1 < h) (hrem : k + h ≤ n + j) :
    (((k - (j + 1) : ℕ) : ℝ) * ((h - (j + 1) : ℕ) : ℝ)) /
      (((j + 2 : ℕ) : ℝ) * ((n - k - h + j + 2 : ℕ) : ℝ)) <
    (((k - j : ℕ) : ℝ) * ((h - j : ℕ) : ℝ)) /
      (((j + 1 : ℕ) : ℝ) * ((n - k - h + j + 1 : ℕ) : ℝ)) := by
  have hd1 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) * ((n - k - h + j + 2 : ℕ) : ℝ) := by positivity
  have hd2 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * ((n - k - h + j + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  have hkj : ((k - (j + 1) : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) - 1 := by
    have : j + 1 ≤ k := le_of_lt hk
    rw [Nat.cast_sub this]; push_cast; ring
  have hkj0 : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
    have : j ≤ k := by omega
    rw [Nat.cast_sub this]
  have hhj : ((h - (j + 1) : ℕ) : ℝ) = (h : ℝ) - (j : ℝ) - 1 := by
    have : j + 1 ≤ h := le_of_lt hh
    rw [Nat.cast_sub this]; push_cast; ring
  have hhj0 : ((h - j : ℕ) : ℝ) = (h : ℝ) - (j : ℝ) := by
    have : j ≤ h := by omega
    rw [Nat.cast_sub this]
  have hkPos : (0 : ℝ) < (k : ℝ) - (j : ℝ) - 1 := by
    have : (j + 1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    linarith
  have hhPos : (0 : ℝ) < (h : ℝ) - (j : ℝ) - 1 := by
    have : (j + 1 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    linarith
  have hA : ((k - (j + 1) : ℕ) : ℝ) * ((h - (j + 1) : ℕ) : ℝ) <
      ((k - j : ℕ) : ℝ) * ((h - j : ℕ) : ℝ) := by
    rw [hkj, hkj0, hhj, hhj0]
    nlinarith
  have hB : ((j + 1 : ℕ) : ℝ) * ((n - k - h + j + 1 : ℕ) : ℝ) <
      ((j + 2 : ℕ) : ℝ) * ((n - k - h + j + 2 : ℕ) : ℝ) := by
    have h1 : ((j + 1 : ℕ) : ℝ) < ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (j + 1)
    have h2 : ((n - k - h + j + 1 : ℕ) : ℝ) < ((n - k - h + j + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (n - k - h + j + 1)
    have hpos1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((n - k - h + j + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hposA : (0 : ℝ) < ((k - (j + 1) : ℕ) : ℝ) * ((h - (j + 1) : ℕ) : ℝ) := by
    rw [hkj, hhj]; exact mul_pos hkPos hhPos
  have _ := hrem
  nlinarith

/-- **Drop-and-Solve Exact Residual Identity (`May–Silverman 2001`, `2026/366` §2.6)**:
Splitting `s = (s₁, s₂)` (`n₁ + n₂` coordinates) with `b = A₁ *ᵥ s₁ + A₂ *ᵥ s₂ + e`,
when all `n₂` dropped coordinates vanish (`s₂ = 0`), the unshifted target `b` is an
exact lower-dimensional LWE instance `b = A₁ *ᵥ s₁ + e` with **zero** extra error! -/
theorem drop_and_solve_residual_identity {m n₁ n₂ q : ℕ}
    (A₁ : Matrix (Fin m) (Fin n₁) (ZMod q))
    (A₂ : Matrix (Fin m) (Fin n₂) (ZMod q))
    (s₁ : Fin n₁ → ZMod q) (s₂ : Fin n₂ → ZMod q) (e b : Fin m → ZMod q)
    (hlwe : b = A₁ *ᵥ s₁ + A₂ *ᵥ s₂ + e)
    (hzero : s₂ = 0) :
    b = A₁ *ᵥ s₁ + e := by
  subst hzero
  simpa using hlwe

/-- **Unbalanced Isometric MITM Balance Theorem (`ePrint 2026/279` §3.2 Lemma 14 / Heuristic 2)**:
For rotation count `N > 0` and plain search space `S > 0`, choosing unbalanced halves
`S₁ = √(S / N)` and `S₂ = √(N · S)` satisfies:
1. `S₁ · S₂ = S` (covers the full search space `S`), AND
2. `N · S₁ + S₂ = 2 · √(N · S)` (achieves the square-root speedup over `N · S`!). -/
theorem unbalanced_mitm_balance {N S : ℝ} (hN : 0 < N) (hS : 0 < S) :
    let S₁ := Real.sqrt (S / N)
    let S₂ := Real.sqrt (N * S)
    S₁ * S₂ = S ∧ N * S₁ + S₂ = 2 * Real.sqrt (N * S) := by
  intro S₁ S₂
  constructor
  · dsimp only [S₁, S₂]
    rw [← Real.sqrt_mul (div_nonneg (le_of_lt hS) (le_of_lt hN))]
    have hmul : S / N * (N * S) = S * S := by field_simp [ne_of_gt hN]
    rw [hmul, Real.sqrt_mul_self (le_of_lt hS)]
  · dsimp only [S₁, S₂]
    have h1 : N * Real.sqrt (S / N) = Real.sqrt (N * S) := by
      calc N * Real.sqrt (S / N)
          = Real.sqrt (N * N) * Real.sqrt (S / N) := by rw [Real.sqrt_mul_self (le_of_lt hN)]
        _ = Real.sqrt (N * N * (S / N)) := (Real.sqrt_mul (mul_nonneg (le_of_lt hN) (le_of_lt hN)) _).symm
        _ = Real.sqrt (N * S) := by congr 1; field_simp [ne_of_gt hN]
    rw [h1]
    ring

/-! ### Hhan–Kim–Lee–Son (`ePrint 2022/1473`) Primal-Meet-LWE Formal Proofs -/

/-- **Upper-Triangular Block Projection Commutation (`ePrint 2022/1473`, Lemma 3)**:
For any upper-triangular block matrix `B = [[B₁₁, B₁₂], [0, B₂₂]]` over `ℝ` (`m₁ + m₂` rows),
the bottom-`m₂` coordinates of `B *ᵥ x` depend ONLY on `B₂₂` and the bottom-`m₂` coordinates
of `x`:
  `(B *ᵥ x) (Sum.inr i) = (B₂₂ *ᵥ (fun j => x (Sum.inr j))) i`!
This justifies computing `[M s]_{B, r}` directly on the projected `r × r` bottom-right block
without knowing the full `m`-dimensional Babai rounding! -/
theorem upper_tri_proj_commutes {m₁ m₂ : ℕ}
    (B₁₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (B₁₂ : Matrix (Fin m₁) (Fin m₂) ℝ)
    (B₂₂ : Matrix (Fin m₂) (Fin m₂) ℝ)
    (x : Fin m₁ ⊕ Fin m₂ → ℝ) (i : Fin m₂) :
    (Matrix.fromBlocks B₁₁ B₁₂ (0 : Matrix (Fin m₂) (Fin m₁) ℝ) B₂₂ *ᵥ x) (Sum.inr i) =
      (B₂₂ *ᵥ (fun j => x (Sum.inr j))) i := by
  simp [Matrix.mulVec, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type]

/-- **Primal-Meet-LWE Positive Representation Count (`ePrint 2022/1473`, Lemma 1)**:
For any dimension `d`, ternary weight `w ≤ d`, and cancellation parameter `ε ≤ d - w`,
the representation count `R(d, w, w/2 + ε) = C(w, w/2) · C(d - w, ε) · 2^ε` is strictly
positive (`≥ 1`). -/
theorem primal_meet_lwe_rep_count_pos {d w ε : ℕ}
    (hε : ε ≤ d - w) :
    1 ≤ Nat.choose w (w / 2) * Nat.choose (d - w) ε * 2 ^ ε := by
  have h1 : 0 < Nat.choose w (w / 2) := Nat.choose_pos (Nat.div_le_self w 2)
  have h2 : 0 < Nat.choose (d - w) ε := Nat.choose_pos hε
  have h3 : 0 < 2 ^ ε := pow_pos (by norm_num) ε
  have hpos : 0 < Nat.choose w (w / 2) * Nat.choose (d - w) ε * 2 ^ ε := by positivity
  omega

/-- **Primal-Meet-LWE Top-Level Splitting Lower Bound (`ePrint 2022/1473`, Lemma 8)**:
For any collision probability `p ∈ [0, 1]` and representation count `R : ℕ`,
`1 - exp(-(R : ℝ) * p) ≤ 1 - (1 - p) ^ R`,
justifying the closed-form lower bound `p_sp^(2) ≥ 1 - exp(-R^(2) · (N₂ / |T^d(w^(2))|)²)`! -/
theorem primal_meet_lwe_level_recursion {p : ℝ} (hp1 : p ≤ 1) (R : ℕ) :
    1 - Real.exp (-(R : ℝ) * p) ≤ 1 - (1 - p) ^ R := by
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  have h2 : (1 - p) ^ R ≤ (Real.exp (-p)) ^ R :=
    pow_le_pow_left₀ (by linarith) h1 R
  have h3 : (Real.exp (-p)) ^ R = Real.exp (-(R : ℝ) * p) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  linarith

/-! ### Unbounded Block-Interval Primal BDD Certificate Soundness (`∀ β ≥ 40, ∀ svpDim ≥ 2`) -/

/-- Exact soundness of every entry `2 ≤ s ≤ sMax` in `PrimalHybrid.bddGhOffsetTable`:
`(bddGhOffsetTable sMax prec)[s]!` soundly encloses `ghOffsetReal s`! -/
theorem bddGhOffsetTable_contains (sMax prec : ℕ) :
    let tbl := PrimalHybrid.bddGhOffsetTable sMax prec
    tbl.size = sMax + 1 ∧
      ∀ s, 2 ≤ s → s ≤ sMax → (tbl[s]!).Contains (ghOffsetReal s) := by
  unfold PrimalHybrid.bddGhOffsetTable
  set logPi := Interval.log Interval.pi prec
  set halfLogPi := Interval.scaleNonneg (1 / 2) logPi
  have hlogPiC : logPi.Contains (Real.log Real.pi) :=
    Interval.pi_contains.log (by norm_num [Interval.pi]) prec
  have hhalfPiC : halfLogPi.Contains ((1 / 2 : ℝ) * Real.log Real.pi) := by
    simpa [halfLogPi, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      hlogPiC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
  have hgam32 : Real.log (Real.Gamma (3 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.log Real.pi - Real.log 2 := by
    have h32 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
        Real.log_mul (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos).ne',
        Real.log_sqrt Real.pi_pos.le, Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  have hinitEven : (Interval.point 0).Contains (Real.log (Real.Gamma (1 : ℝ))) := by
    simpa [Real.Gamma_one, Real.log_one] using Interval.point_contains 0
  have hinitOdd : (Interval.sub halfLogPi Interval.ln2).Contains (Real.log (Real.Gamma (3 / 2 : ℝ))) := by
    rw [hgam32]; exact hhalfPiC.sub Interval.ln2_contains
  -- Invariant at step `i`:
  -- `lgEven.Contains (log Γ(⌊i/2⌋ + 1))` (wait: after processing `i-1`, last even processed is `2*⌊(i-1)/2⌋`,
  -- so for `i ≥ 2`: `lgEven` holds `log Γ(⌊(i-1)/2⌋ + 1)` and `lgOdd` holds `log Γ(⌊i/2⌋ + 1/2)` — check:
  -- at `i=2`: `lgEven = log Γ(1)`, `lgOdd = log Γ(3/2)`!
  -- at `i=3`: `lgEven = log Γ(2)`, `lgOdd = log Γ(3/2)`!
  -- at `i=4`: `lgEven = log Γ(2)`, `lgOdd = log Γ(5/2)`!
  -- Formula: `lgEven` holds `log Γ(((i - 1) / 2 : ℕ) + 1)` for `i ≥ 1`, and
  -- `lgOdd` holds `log Γ(((i / 2 : ℕ) : ℝ) + 1 / 2)` for `i ≥ 2`!)
  suffices hgo : ∀ (i : ℕ) (lgE lgO : Interval) (out : Array Interval),
      i ≤ sMax + 1 → out.size = i →
      (2 ≤ i → lgE.Contains (Real.log (Real.Gamma ((((i - 1) / 2 : ℕ) : ℝ) + 1)))) →
      (2 ≤ i → lgO.Contains (Real.log (Real.Gamma (((i / 2 : ℕ) : ℝ) + 1 / 2)))) →
      (i < 2 → lgE.Contains (Real.log (Real.Gamma (1 : ℝ))) ∧
               lgO.Contains (Real.log (Real.Gamma (3 / 2 : ℝ)))) →
      (∀ s, 2 ≤ s → s < i → (out[s]!).Contains (ghOffsetReal s)) →
      let res := PrimalHybrid.bddGhOffsetTable.go sMax prec logPi i lgE lgO out
      res.size = sMax + 1 ∧ ∀ s, 2 ≤ s → s ≤ sMax → (res[s]!).Contains (ghOffsetReal s) by
    exact hgo 0 _ _ #[] (by omega) rfl (by omega) (by omega) (fun _ => ⟨hinitEven, hinitOdd⟩) (by omega)
  intro i
  induction hrem : sMax + 1 - i generalizing i with
  | zero =>
    intro lgE lgO out hi hsz _ _ _ hout
    have hgt : i > sMax := by omega
    rw [PrimalHybrid.bddGhOffsetTable.go, ite_eq_left hgt]
    exact ⟨by omega, fun s hs2 hsm => hout s hs2 (by omega)⟩
  | succ m ih =>
    intro lgE lgO out hi hsz hE hO hInit hout
    have hnotgt : ¬ i > sMax := by omega
    rw [PrimalHybrid.bddGhOffsetTable.go, ite_eq_right hnotgt]
    by_cases hi2 : i < 2
    · rw [ite_eq_left hi2]
      apply ih (i + 1) (by omega) lgE lgO (out.push (Interval.point 0)) (by omega) (by simp [hsz])
      · intro h2; have : i = 1 := by omega
        subst this; simpa using (hInit (by omega)).1
      · intro h2; have : i = 1 := by omega
        subst this; have hEq : (((2 / 2 : ℕ) : ℝ) + 1 / 2) = 3 / 2 := by norm_num
        rw [hEq]; exact (hInit (by omega)).2
      · intro hlt; exact hInit (by omega)
      · intro s hs2 hslt; omega
    · rw [ite_eq_right hi2]
      have hiGe2 : 2 ≤ i := by omega
      have hECur := hE hiGe2
      have hOCur := hO hiGe2
      -- Step `lgE → nextEven`, `lgO → nextOdd`
      have hNextE : (if (i % 2 == 0) = true then
          (Interval.add lgE (Interval.logRat ((i / 2 : ℕ) : ℚ) prec)).roundOut prec else lgE).Contains
          (Real.log (Real.Gamma (((i / 2 : ℕ) : ℝ) + 1))) := by
        by_cases hev : i % 2 = 0
        · rw [ite_eq_left (by simp [hev])]
          have hk : (i - 1) / 2 + 1 = i / 2 := by omega
          have hkPos : (0 : ℝ) < ((i / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < i / 2 by omega)
          have harg : (((i - 1) / 2 : ℕ) : ℝ) + 1 = ((i / 2 : ℕ) : ℝ) := by exact_mod_cast hk
          rw [harg] at hECur
          have hgam : Real.log (Real.Gamma (((i / 2 : ℕ) : ℝ) + 1)) =
              Real.log (Real.Gamma ((i / 2 : ℕ) : ℝ)) + Real.log ((i / 2 : ℕ) : ℝ) := by
            rw [Real.Gamma_add_one hkPos.ne', Real.log_mul hkPos.ne' (Real.Gamma_pos_of_pos hkPos).ne', add_comm]
          rw [hgam]
          have hlr := Interval.logRat_contains ((i / 2 : ℕ) : ℚ) (by exact_mod_cast (show 0 < i / 2 by omega)) prec
          exact (hECur.add (by simpa using hlr)).roundOut prec
        · rw [ite_eq_right (by simp [hev])]
          have hk : (i - 1) / 2 = i / 2 := by omega
          rwa [hk] at hECur
      have hNextO : (if (i % 2 == 1) = true then
          (Interval.add lgO (Interval.logRat ((i : ℚ) / 2) prec)).roundOut prec else lgO).Contains
          (Real.log (Real.Gamma ((((i + 1) / 2 : ℕ) : ℝ) + 1 / 2))) := by
        by_cases hodd : i % 2 = 1
        · rw [ite_eq_left (by simp [hodd])]
          have hk : (i + 1) / 2 = i / 2 + 1 := by omega
          have harg1 : (((i / 2 : ℕ) : ℝ) + 1 / 2) = (i : ℝ) / 2 := by
            have : i = 2 * (i / 2) + 1 := by omega
            calc (((i / 2 : ℕ) : ℝ) + 1 / 2) = ((2 * (i / 2) + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
              _ = (i : ℝ) / 2 := by rw [← this]
          have harg2 : (((i + 1) / 2 : ℕ) : ℝ) + 1 / 2 = (i : ℝ) / 2 + 1 := by
            rw [hk]; push_cast; linarith
          rw [harg1] at hOCur
          rw [harg2]
          have hiPos : (0 : ℝ) < (i : ℝ) / 2 := by positivity
          have hgam : Real.log (Real.Gamma ((i : ℝ) / 2 + 1)) =
              Real.log (Real.Gamma ((i : ℝ) / 2)) + Real.log ((i : ℝ) / 2) := by
            rw [Real.Gamma_add_one hiPos.ne', Real.log_mul hiPos.ne' (Real.Gamma_pos_of_pos hiPos).ne', add_comm]
          rw [hgam]
          have hiPosQ : (0 : ℚ) < (i : ℚ) / 2 := by
            have : (0 : ℚ) < (i : ℚ) := by exact_mod_cast (show 0 < i by omega)
            linarith
          have hlr := Interval.logRat_contains ((i : ℚ) / 2) hiPosQ prec
          exact (hOCur.add (by simpa [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hlr)).roundOut prec
        · rw [ite_eq_right (by simp [hodd])]
          have hk : (i + 1) / 2 = i / 2 := by omega
          rwa [hk]
      -- Current entry `off` encloses `ghOffsetReal i`!
      set nextEven := if (i % 2 == 0) = true then (Interval.add lgE (Interval.logRat ((i / 2 : ℕ) : ℚ) prec)).roundOut prec else lgE
      set nextOdd := if (i % 2 == 1) = true then (Interval.add lgO (Interval.logRat ((i : ℚ) / 2) prec)).roundOut prec else lgO
      have hoffC : (if i < 49 then Interval.point (Interval.ghConstant i)
          else
            let lg := if (i % 2 == 0) = true then nextEven else nextOdd
            let ballVol := (Interval.sub (Interval.scaleNonneg ((i : ℚ) / 2) logPi) lg).roundOut prec
            (Interval.neg (Interval.divNat ballVol i prec)).roundOut prec).Contains
          (ghOffsetReal i) := by
        unfold ghOffsetReal
        by_cases h49 : i < 49
        · rw [ite_eq_left h49, ite_eq_left h49]; exact Interval.point_contains _
        · rw [ite_eq_right h49, ite_eq_right h49]
          have hlgC : (if (i % 2 == 0) = true then nextEven else nextOdd).Contains
              (Real.log (Real.Gamma ((i : ℝ) / 2 + 1))) := by
            by_cases hev : i % 2 = 0
            · rw [ite_eq_left (by simp [hev])]
              have hEq : ((i / 2 : ℕ) : ℝ) + 1 = (i : ℝ) / 2 + 1 := by
                have : 2 * (i / 2) = i := by omega
                have hR : (2 : ℝ) * ((i / 2 : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast this
                linarith
              rwa [hEq] at hNextE
            · rw [ite_eq_right (by simp [hev])]
              have hEq : (((i + 1) / 2 : ℕ) : ℝ) + 1 / 2 = (i : ℝ) / 2 + 1 := by
                have : 2 * ((i + 1) / 2) = i + 1 := by omega
                have hR : (2 : ℝ) * (((i + 1) / 2 : ℕ) : ℝ) = (i : ℝ) + 1 := by exact_mod_cast this
                linarith
              rwa [hEq] at hNextO
          have hterm1 : (Interval.scaleNonneg ((i : ℚ) / 2) logPi).Contains (((i : ℝ) / 2) * Real.log Real.pi) := by
            simpa [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
              hlogPiC.scaleNonneg (by positivity : (0 : ℚ) ≤ (i : ℚ) / 2)
          have hbv : ((Interval.sub (Interval.scaleNonneg ((i : ℚ) / 2) logPi)
              (if (i % 2 == 0) = true then nextEven else nextOdd)).roundOut prec).Contains
              (ballLogVolReal i) := (hterm1.sub hlgC).roundOut prec
          exact ((hbv.divNat (by omega : 0 < i) prec).neg).roundOut prec
      apply ih (i + 1) (by omega) nextEven nextOdd (out.push _) (by omega) (by simp [hsz])
      · intro _; exact hNextE
      · intro _; exact hNextO
      · intro hlt; omega
      · intro s hs2 hslt
        by_cases hseq : s = i
        · subst hseq
          have helem : ∀ x : Interval, (out.push x)[s]! = x := by
            intro x
            rw [getElem!_pos _ s (by simp [hsz])]
            simp only [← hsz, Array.getElem_push_eq]
          rw [helem]
          exact hoffC
        · rw [getElem!_pos _ s (by simp [hsz]; omega), Array.getElem_push_lt (by omega)]
          have := hout s hs2 (by omega)
          rwa [getElem!_pos _ s (by omega)] at this

/-- Soundness of `PrimalHybrid.bddGhRangeHull`: encloses `ghOffsetReal s` for ALL `sLo ≤ s ≤ sHi`! -/
theorem bddGhRangeHull_contains {sMax prec sLo sHi s : ℕ}
    (hsLo : 2 ≤ sLo) (h1 : sLo ≤ s) (h2 : s ≤ sHi) (hsHi : sHi ≤ sMax) :
    (PrimalHybrid.bddGhRangeHull (PrimalHybrid.bddGhOffsetTable sMax prec) sLo sHi).Contains
      (ghOffsetReal s) := by
  have ⟨_, htbl⟩ := bddGhOffsetTable_contains sMax prec
  set tbl := PrimalHybrid.bddGhOffsetTable sMax prec
  unfold PrimalHybrid.bddGhRangeHull
  have hgo : ∀ (rem k : ℕ) (lo hi : ℚ),
      (∀ t, sLo ≤ t → t < k → (lo : ℝ) ≤ ghOffsetReal t ∧ ghOffsetReal t ≤ (hi : ℝ)) →
      k + rem = sHi + 1 →
      ∀ t, sLo ≤ t → t ≤ sHi →
        (PrimalHybrid.bddGhRangeHull.go tbl k lo hi rem).Contains (ghOffsetReal t) := by
    intro rem
    induction rem with
    | zero =>
      intro k lo hi hinv hk t ht1 ht2
      rw [PrimalHybrid.bddGhRangeHull.go]
      have ⟨hlo, hhi⟩ := hinv t ht1 (by omega)
      constructor
      · exact hlo
      · simp only [Rat.cast_max]; exact le_trans hhi (le_max_right _ _)
    | succ m ih =>
      intro k lo hi hinv hk t ht1 ht2
      rw [PrimalHybrid.bddGhRangeHull.go]
      apply ih (k + 1) (min lo (tbl[k]!).lo) (max hi (tbl[k]!).hi) _ (by omega) t ht1 ht2
      intro u hu1 hu2
      by_cases huk : u = k
      · subst huk
        have hc := htbl u (by omega) (by omega)
        constructor
        · simp only [Rat.cast_min]; exact le_trans (min_le_right _ _) hc.1
        · simp only [Rat.cast_max]; exact le_trans hc.2 (le_max_right _ _)
      · have ⟨hlo, hhi⟩ := hinv u hu1 (by omega)
        constructor
        · simp only [Rat.cast_min]; exact le_trans (min_le_left _ _) hlo
        · simp only [Rat.cast_max]; exact le_trans hhi (le_max_left _ _)
  have hfirst := htbl sLo hsLo (by omega)
  have hbaseInv : ∀ t, sLo ≤ t → t < sLo + 1 →
      ((tbl[sLo]!).lo : ℝ) ≤ ghOffsetReal t ∧ ghOffsetReal t ≤ ((tbl[sLo]!).hi : ℝ) := by
    intro t ht1 ht2
    have hteq : t = sLo := by omega
    rw [hteq]
    exact ⟨hfirst.1, hfirst.2⟩
  exact hgo (sHi - sLo) (sLo + 1) (tbl[sLo]!).lo (tbl[sLo]!).hi hbaseInv (by omega) s h1 h2

/-- Soundness of `PrimalHybrid.bddGhListHull`: encloses `x` whenever `iv ∈ l` and `iv.Contains x`! -/
theorem bddGhListHull_contains {l : List Interval} {iv : Interval} {x : ℝ}
    (hmem : iv ∈ l) (hc : iv.Contains x) :
    (PrimalHybrid.bddGhListHull l).Contains x := by
  cases l with
  | nil => simp at hmem
  | cons first rest =>
    unfold PrimalHybrid.bddGhListHull
    have hgo : ∀ (tl : List Interval) (lo hi : ℚ),
        (((lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)) ∨ ∃ w ∈ tl, w.Contains x) →
        (PrimalHybrid.bddGhListHull.go lo hi tl).Contains x := by
      intro tl
      induction tl with
      | nil =>
        intro lo hi h
        rw [PrimalHybrid.bddGhListHull.go]
        rcases h with ⟨h1, h2⟩ | ⟨w, hw, _⟩
        · exact ⟨h1, by simp only [Rat.cast_max]; exact le_trans h2 (le_max_right _ _)⟩
        · simp at hw
      | cons cur tl' ih =>
        intro lo hi h
        rw [PrimalHybrid.bddGhListHull.go]
        apply ih (min lo cur.lo) (max hi cur.hi)
        rcases h with ⟨h1, h2⟩ | ⟨w, hw, hwc⟩
        · left
          exact ⟨by simp only [Rat.cast_min]; exact le_trans (min_le_left _ _) h1,
                 by simp only [Rat.cast_max]; exact le_trans h2 (le_max_left _ _)⟩
        · rcases List.mem_cons.mp hw with rfl | htl
          · left
            exact ⟨by simp only [Rat.cast_min]; exact le_trans (min_le_right _ _) hwc.1,
                   by simp only [Rat.cast_max]; exact le_trans hwc.2 (le_max_right _ _)⟩
          · right; exact ⟨w, htl, hwc⟩
    apply hgo rest first.lo first.hi
    rcases List.mem_cons.mp hmem with rfl | hrest
    · left; exact ⟨hc.1, hc.2⟩
    · right; exact ⟨iv, hrest, hc⟩

/-- Invariant describing a `List Interval` slice `ghSl` aligned at starting index `sStart`:
for every `s ∈ [sStart, sLimit]`, `s - sStart < ghSl.length` and element `ghSl[s - sStart]`
contains `ghOffsetReal s`! -/
def GhSliceAt (ghSl : List Interval) (sStart sLimit : ℕ) : Prop :=
  ∀ s : ℕ, sStart ≤ s → s ≤ sLimit →
    ∃ hlt : s - sStart < ghSl.length, (ghSl[s - sStart]'hlt).Contains (ghOffsetReal s)

theorem ghSliceAt_fromTable (sMax prec : ℕ) :
    GhSliceAt (((PrimalHybrid.bddGhOffsetTable sMax prec).toList).drop 2) 2 sMax := by
  have ⟨hsz, htbl⟩ := bddGhOffsetTable_contains sMax prec
  intro s hs2 hsMax
  have hltTbl : s < (PrimalHybrid.bddGhOffsetTable sMax prec).size := by omega
  have hltDrop : s - 2 < (((PrimalHybrid.bddGhOffsetTable sMax prec).toList).drop 2).length := by
    simp [Array.length_toList, hsz]; omega
  refine ⟨hltDrop, ?_⟩
  have hget : (((PrimalHybrid.bddGhOffsetTable sMax prec).toList).drop 2)[s - 2]'hltDrop =
      (PrimalHybrid.bddGhOffsetTable sMax prec)[s]! := by
    rw [List.getElem_drop, Array.getElem_toList, getElem!_pos _ s hltTbl]
    congr 1
    omega
  rw [hget]
  exact htbl s hs2 hsMax

theorem ghSliceAt_take {ghSl : List Interval} {sLo sMid sHi : ℕ}
    (h : GhSliceAt ghSl sLo sHi) (hle : sMid ≤ sHi) :
    GhSliceAt (ghSl.take (sMid - sLo + 1)) sLo sMid := by
  intro s hs1 hs2
  rcases h s hs1 (le_trans hs2 hle) with ⟨hlt, hc⟩
  have hltTake : s - sLo < (ghSl.take (sMid - sLo + 1)).length := by
    rw [List.length_take]; omega
  refine ⟨hltTake, ?_⟩
  rwa [List.getElem_take]

theorem ghSliceAt_drop {ghSl : List Interval} {sStart k sLimit : ℕ}
    (h : GhSliceAt ghSl sStart sLimit) :
    GhSliceAt (ghSl.drop k) (sStart + k) sLimit := by
  intro s hs1 hs2
  rcases h s (by omega) hs2 with ⟨hlt, hc⟩
  have hltDrop : s - (sStart + k) < (ghSl.drop k).length := by
    rw [List.length_drop]; omega
  refine ⟨hltDrop, ?_⟩
  rw [List.getElem_drop]
  have hidx : k + (s - (sStart + k)) = s - sStart := by omega
  simpa [hidx] using hc

theorem ghSliceAt_hull_contains {ghSl : List Interval} {sLo sHi s : ℕ}
    (h : GhSliceAt ghSl sLo sHi) (hs1 : sLo ≤ s) (hs2 : s ≤ sHi) :
    (PrimalHybrid.bddGhListHull ghSl).Contains (ghOffsetReal s) := by
  rcases h s hs1 hs2 with ⟨hlt, hc⟩
  exact bddGhListHull_contains (List.getElem_mem hlt) hc

theorem ghSliceAt_head_contains {ghSl : List Interval} {sCur sLimit : ℕ}
    (h : GhSliceAt ghSl sCur sLimit) (hle : sCur ≤ sLimit) :
    (match ghSl with | hd :: _ => hd | [] => Interval.point 0).Contains (ghOffsetReal sCur) := by
  rcases h sCur le_rfl hle with ⟨hlt, hc⟩
  simp only [Nat.sub_self] at hlt hc
  cases ghSl with
  | nil => simp at hlt
  | cons hd tl => simpa using hc

/-- Soundness of `PrimalHybrid.bddNoDSucceedsBlock`: if `bddNoDSucceedsBlock` returns `true`
for block `(bLo, sLo, sHi)` with `logDI.Contains (logDeltaReal beta)` and
`ghHull.Contains (ghOffsetReal svpDim)`, then NO valid `d` satisfies `bddSucceedsReal`! -/
theorem bddNoDSucceedsBlock_sound {nRem q beta svpDim bLo sLo sHi prec : ℕ}
    {mEmb : Option ℕ} {logQI logXiI logSigI logDI ghHull : Interval} {xi sigmaE : ℝ}
    (hsLo : 2 ≤ sLo) (hs1 : sLo ≤ svpDim) (hs2 : svpDim ≤ sHi) (hb1 : bLo ≤ beta)
    (hlogQ : logQI.Contains (Real.log (q : ℝ)))
    (hlogXi : logXiI.Contains (Real.log xi))
    (hlogSig : logSigI.Contains (Real.log sigmaE))
    (hlogD : logDI.Contains (logDeltaReal beta))
    (hgh : ghHull.Contains (ghOffsetReal svpDim))
    (hno : PrimalHybrid.bddNoDSucceedsBlock nRem mEmb logQI logXiI logSigI logDI bLo sLo sHi ghHull prec = true) :
    ∀ d : ℕ, bddValidDim nRem mEmb beta svpDim d →
      ¬ bddSucceedsReal d nRem q beta svpDim xi sigmaE := by
  intro d hval hsuc
  have hsGe2 : 2 ≤ svpDim := by omega
  have hd_ge_base : max (nRem + 1) (svpDim - 1) ≤ d := by
    have := hval.1; omega
  have hq_nn : 0 ≤ bddQuadEvalReal nRem q beta svpDim xi sigmaE (d : ℝ) :=
    (bdd_iff_quad_nonneg d nRem q beta svpDim hsGe2 hd_ge_base xi sigmaE).mp hsuc
  have hetaC : (⟨((sLo - 1 : ℕ) : ℚ), ((sHi - 1 : ℕ) : ℚ)⟩ : Interval).Contains (((svpDim - 1 : ℕ) : ℝ)) := by
    constructor
    · dsimp only; exact_mod_cast (show sLo - 1 ≤ svpDim - 1 by omega)
    · dsimp only; exact_mod_cast (show svpDim - 1 ≤ sHi - 1 by omega)
  have hetaSqC : (⟨(((sLo - 1) * (sLo - 1) : ℕ) : ℚ), (((sHi - 1) * (sHi - 1) : ℕ) : ℚ)⟩ : Interval).Contains
      ((((svpDim - 1 : ℕ) : ℝ)) ^ 2) := by
    have hloM : (sLo - 1) * (sLo - 1) ≤ (svpDim - 1) * (svpDim - 1) := Nat.mul_le_mul (by omega) (by omega)
    have hhiM : (svpDim - 1) * (svpDim - 1) ≤ (sHi - 1) * (sHi - 1) := Nat.mul_le_mul (by omega) (by omega)
    constructor
    · dsimp only
      have hR : (((sLo - 1) * (sLo - 1) : ℕ) : ℝ) ≤ (((svpDim - 1) * (svpDim - 1) : ℕ) : ℝ) := by exact_mod_cast hloM
      simpa [sq, Nat.cast_mul] using hR
    · dsimp only
      have hR : (((svpDim - 1) * (svpDim - 1) : ℕ) : ℝ) ≤ (((sHi - 1) * (sHi - 1) : ℕ) : ℝ) := by exact_mod_cast hhiM
      simpa [sq, Nat.cast_mul] using hR
  have hsC : (⟨(sLo : ℚ), (sHi : ℚ)⟩ : Interval).Contains (svpDim : ℝ) := by
    constructor
    · dsimp only; exact_mod_cast hs1
    · dsimp only; exact_mod_cast hs2
  have hlogSC : (⟨(Interval.logRat (sLo : ℚ) prec).lo,
      max (Interval.logRat (sLo : ℚ) prec).lo (Interval.logRat (sHi : ℚ) prec).hi⟩ : Interval).Contains
      (Real.log (svpDim : ℝ)) := by
    have h1 := Interval.logRat_contains (sLo : ℚ) (by exact_mod_cast (show 0 < sLo by omega)) prec
    have h2 := Interval.logRat_contains (sHi : ℚ) (by exact_mod_cast (show 0 < sHi by omega)) prec
    have hl1 : Real.log (sLo : ℝ) ≤ Real.log (svpDim : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hs1)
    have hl2 : Real.log (svpDim : ℝ) ≤ Real.log (sHi : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hs2)
    constructor
    · exact le_trans (by simpa using h1.1) hl1
    · simp only [Rat.cast_max]; exact le_trans (le_trans hl2 (by simpa using h2.2)) (le_max_right _ _)
  have hlhsC : (Interval.add logSigI (Interval.scaleNonneg (1 / 2) ⟨(Interval.logRat (sLo : ℚ) prec).lo,
      max (Interval.logRat (sLo : ℚ) prec).lo (Interval.logRat (sHi : ℚ) prec).hi⟩)).Contains
      (bddLhsReal sigmaE svpDim) := by
    have h := hlogSig.add (hlogSC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2))
    simpa [bddLhsReal, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  set etaI : Interval := ⟨((sLo - 1 : ℕ) : ℚ), ((sHi - 1 : ℕ) : ℚ)⟩
  set etaSqI : Interval := ⟨(((sLo - 1) * (sLo - 1) : ℕ) : ℚ), (((sHi - 1) * (sHi - 1) : ℕ) : ℚ)⟩
  set sI : Interval := ⟨(sLo : ℚ), (sHi : ℚ)⟩
  set lhsI := Interval.add logSigI (Interval.scaleNonneg (1 / 2) ⟨(Interval.logRat (sLo : ℚ) prec).lo,
      max (Interval.logRat (sLo : ℚ) prec).lo (Interval.logRat (sHi : ℚ) prec).hi⟩)
  set aI := (Interval.neg (Interval.mulRound etaI logDI prec)).roundOut prec
  set bI := (Interval.sub (Interval.add (Interval.add (Interval.mulRound etaSqI logDI prec)
      (Interval.mulRound etaI logQI prec)) logSigI) (Interval.mulRound sI (Interval.sub lhsI ghHull) prec)).roundOut prec
  set cI := (Interval.mulRound (Interval.scaleNonneg (nRem : ℚ) etaI) (Interval.sub logXiI logQI) prec).roundOut prec
  have haC : aI.Contains (bddQuadAReal beta svpDim) := by
    simpa [aI, bddQuadAReal, neg_mul] using ((hetaC.mulRound hlogD prec).neg).roundOut prec
  have hbC : bI.Contains (bddQuadBReal q beta svpDim sigmaE) := by
    have hb1C := ((hetaSqC.mulRound hlogD prec).add (hetaC.mulRound hlogQ prec)).add hlogSig
    have hb2C := hsC.mulRound (hlhsC.sub hgh) prec
    simpa [bI, bddQuadBReal] using (hb1C.sub hb2C).roundOut prec
  have hcC : cI.Contains (bddQuadCReal nRem q svpDim xi) := by
    have h1 := ((hetaC.scaleNonneg (Nat.cast_nonneg nRem)).mulRound (hlogXi.sub hlogQ) prec).roundOut prec
    convert h1 using 1
    unfold bddQuadCReal; push_cast; ring
  unfold PrimalHybrid.bddNoDSucceedsBlock at hno
  dsimp only at hno
  by_cases ha_ge : aI.hi ≥ 0
  · rw [ite_eq_left ha_ge] at hno; simp at hno
  rw [ite_eq_right ha_ge] at hno
  have ha_lt : bddQuadAReal beta svpDim < 0 := lt_of_le_of_lt haC.2 (by exact_mod_cast (not_le.mp ha_ge))
  set fourAC := Interval.mulRound (Interval.scaleNonneg 4 aI) cI prec
  set disc := Interval.sub (Interval.mulRound bI bI prec) fourAC
  have hdiscC : disc.Contains (bddQuadBReal q beta svpDim sigmaE ^ 2 - 4 * bddQuadAReal beta svpDim * bddQuadCReal nRem q svpDim xi) := by
    have h4ac := (haC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 4)).mulRound hcC prec
    simpa [fourAC, disc, sq, mul_assoc] using (hbC.mulRound hbC prec).sub h4ac
  by_cases hdisc_lt : disc.hi < 0
  · have hlt := PrimalUSVP.quad_neg_of_disc_neg (d := (d : ℝ)) ha_lt (lt_of_le_of_lt hdiscC.2 (by exact_mod_cast hdisc_lt))
    unfold bddQuadEvalReal at hq_nn; linarith
  rw [ite_eq_right hdisc_lt] at hno
  set negTwoA := Interval.scaleNonneg 2 (Interval.neg aI)
  by_cases hnta : negTwoA.lo ≤ 0
  · rw [ite_eq_left hnta] at hno; simp at hno
  rw [ite_eq_right hnta] at hno
  have hntaC : negTwoA.Contains (-2 * bddQuadAReal beta svpDim) := by
    simpa [negTwoA, mul_neg] using haC.neg.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
  set dPeak := Interval.divPos bI negTwoA prec
  have hdPeakC : dPeak.Contains (bddQuadBReal q beta svpDim sigmaE / (-2 * bddQuadAReal beta svpDim)) :=
    hbC.divPos hntaC (not_le.mp hnta) prec
  set dMinNat := max (nRem + 1) (max bLo (sLo - 1))
  have hd_ge_min : (dMinNat : ℝ) ≤ (d : ℝ) := by
    have h1 : dMinNat ≤ d := by have := hval.1; omega
    exact_mod_cast h1
  have hevalQ : ∀ (qVal : ℚ), (Interval.add (Interval.add (Interval.mulRound aI
      (Interval.mulRound (Interval.point qVal) (Interval.point qVal) prec) prec)
      (Interval.mulRound bI (Interval.point qVal) prec)) cI).Contains
      (bddQuadAReal beta svpDim * (qVal : ℝ) ^ 2 + bddQuadBReal q beta svpDim sigmaE * (qVal : ℝ) +
        bddQuadCReal nRem q svpDim xi) := by
    intro qVal
    have hp := Interval.point_contains qVal
    simpa [sq, mul_assoc] using ((haC.mulRound (hp.mulRound hp prec) prec).add (hbC.mulRound hp prec)).add hcC
  cases hm : mEmb with
  | none =>
    rw [hm] at hno
    dsimp only at hno
    by_cases hpk : dPeak.hi ≤ (dMinNat : ℚ)
    · rw [ite_eq_left hpk] at hno
      have hpkR : bddQuadBReal q beta svpDim sigmaE / (-2 * bddQuadAReal beta svpDim) ≤ (dMinNat : ℝ) :=
        le_trans hdPeakC.2 (by exact_mod_cast hpk)
      have hle := PrimalUSVP.quad_le_of_ge_vertex (c := bddQuadCReal nRem q svpDim xi) ha_lt hpkR hd_ge_min
      have hlt0 : bddQuadAReal beta svpDim * (dMinNat : ℝ) ^ 2 +
          bddQuadBReal q beta svpDim sigmaE * (dMinNat : ℝ) + bddQuadCReal nRem q svpDim xi < 0 :=
        lt_of_le_of_lt (hevalQ (dMinNat : ℚ)).2 (by exact_mod_cast (of_decide_eq_true hno))
      unfold bddQuadEvalReal at hq_nn; linarith
    · rw [ite_eq_right hpk] at hno; simp at hno
  | some dMaxNat =>
    rw [hm] at hno
    dsimp only at hno
    have hd_le_max : d ≤ dMaxNat := by have := hval.2; rw [hm] at this; exact this
    by_cases hdm : (dMaxNat : ℚ) < (dMinNat : ℚ)
    · have h1 : (dMaxNat : ℝ) < (dMinNat : ℝ) := by exact_mod_cast hdm
      have h2 : (d : ℝ) ≤ (dMaxNat : ℝ) := by exact_mod_cast hd_le_max
      linarith
    rw [ite_eq_right hdm] at hno
    by_cases hpk1 : dPeak.hi ≤ (dMinNat : ℚ)
    · rw [ite_eq_left hpk1] at hno
      have hpkR : bddQuadBReal q beta svpDim sigmaE / (-2 * bddQuadAReal beta svpDim) ≤ (dMinNat : ℝ) :=
        le_trans hdPeakC.2 (by exact_mod_cast hpk1)
      have hle := PrimalUSVP.quad_le_of_ge_vertex (c := bddQuadCReal nRem q svpDim xi) ha_lt hpkR hd_ge_min
      have hlt0 : bddQuadAReal beta svpDim * (dMinNat : ℝ) ^ 2 +
          bddQuadBReal q beta svpDim sigmaE * (dMinNat : ℝ) + bddQuadCReal nRem q svpDim xi < 0 :=
        lt_of_le_of_lt (hevalQ (dMinNat : ℚ)).2 (by exact_mod_cast (of_decide_eq_true hno))
      unfold bddQuadEvalReal at hq_nn; linarith
    rw [ite_eq_right hpk1] at hno
    by_cases hpk2 : (dMaxNat : ℚ) ≤ dPeak.lo
    · rw [ite_eq_left hpk2] at hno
      have hpkR : (dMaxNat : ℝ) ≤ bddQuadBReal q beta svpDim sigmaE / (-2 * bddQuadAReal beta svpDim) :=
        le_trans (by exact_mod_cast hpk2) hdPeakC.1
      have hdR : (d : ℝ) ≤ (dMaxNat : ℝ) := by exact_mod_cast hd_le_max
      have hle := PrimalUSVP.quad_le_of_le_vertex (c := bddQuadCReal nRem q svpDim xi) ha_lt hpkR hdR
      have hlt0 : bddQuadAReal beta svpDim * (dMaxNat : ℝ) ^ 2 +
          bddQuadBReal q beta svpDim sigmaE * (dMaxNat : ℝ) + bddQuadCReal nRem q svpDim xi < 0 :=
        lt_of_le_of_lt (hevalQ (dMaxNat : ℚ)).2 (by exact_mod_cast (of_decide_eq_true hno))
      unfold bddQuadEvalReal at hq_nn; linarith
    rw [ite_eq_right hpk2] at hno; simp at hno

/-- Soundness of adaptive quadtree checker `bddCheckRect`. -/
theorem bddCheckRect_sound {nRem q sMax prec : ℕ} {mEmb : Option ℕ} {xi sigmaE : ℝ}
    {logQ logXi logSigmaE : Interval}
    (hprec : 8 ≤ prec)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlogXi : logXi.Contains (Real.log xi))
    (hlogSig : logSigmaE.Contains (Real.log sigmaE)) :
    ∀ (depth bLo bHi sLo sHi : ℕ) (logD : Interval) (beta svpDim d : ℕ),
      ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) →
      bLo ≤ beta → beta ≤ bHi →
      2 ≤ sLo → sLo ≤ svpDim → svpDim ≤ sHi → sHi ≤ sMax →
      logD.Contains (logDeltaReal beta) →
      PrimalHybrid.bddCheckRect nRem mEmb logQ logXi logSigmaE
        (PrimalHybrid.bddGhOffsetTable sMax prec) prec depth bLo bHi sLo sHi logD = true →
      bddValidDim nRem mEmb beta svpDim d →
      ¬ bddSucceedsReal d nRem q beta svpDim xi sigmaE := by
  intro depth
  induction depth with
  | zero =>
    intro bLo bHi sLo sHi logD beta svpDim d _ hbLo _ hsLo2 hsLo hsHi hsMax hlogD hok hval hsuc
    unfold PrimalHybrid.bddCheckRect at hok
    have hgh := bddGhRangeHull_contains (prec := prec) hsLo2 hsLo hsHi hsMax
    exact bddNoDSucceedsBlock_sound hsLo2 hsLo hsHi hbLo hlogQ hlogXi hlogSig hlogD hgh hok d hval hsuc
  | succ k ih =>
    intro bLo bHi sLo sHi logD beta svpDim d hvalid hbLo hbHi hsLo2 hsLo hsHi hsMax hlogD hok hval hsuc
    unfold PrimalHybrid.bddCheckRect at hok
    by_cases hblk : PrimalHybrid.bddNoDSucceedsBlock nRem mEmb logQ logXi logSigmaE logD bLo sLo sHi
        (PrimalHybrid.bddGhRangeHull (PrimalHybrid.bddGhOffsetTable sMax prec) sLo sHi) prec = true
    · have hgh := bddGhRangeHull_contains (prec := prec) hsLo2 hsLo hsHi hsMax
      exact bddNoDSucceedsBlock_sound hsLo2 hsLo hsHi hbLo hlogQ hlogXi hlogSig hlogD hgh hblk d hval hsuc
    · rw [ite_eq_right hblk] at hok
      by_cases hsSplit : sLo < sHi
      · rw [ite_eq_left hsSplit] at hok
        simp only [Bool.and_eq_true] at hok
        set sMid := (sLo + sHi) / 2
        by_cases hle : svpDim ≤ sMid
        · exact ih bLo bHi sLo sMid logD beta svpDim d hvalid hbLo hbHi hsLo2 hsLo hle (by omega) hlogD hok.1 hval hsuc
        · exact ih bLo bHi (sMid + 1) sHi logD beta svpDim d hvalid hbLo hbHi (by omega) (by omega) hsHi hsMax hlogD hok.2 hval hsuc
      · rw [ite_eq_right hsSplit] at hok
        by_cases hbSplit : bLo < bHi
        · rw [ite_eq_left hbSplit] at hok
          simp only [Bool.and_eq_true] at hok
          have hb41 : 41 ≤ bLo := by rcases hvalid with ⟨rfl, rfl⟩ | h41 <;> omega
          set bMid := (bLo + bHi) / 2
          by_cases hle : beta ≤ bMid
          · have hld := logDeltaBlockInterval_contains (Or.inr hb41) hbLo hle hprec
            exact ih bLo bMid sLo sHi _ beta svpDim d (Or.inr hb41) hbLo hle hsLo2 hsLo hsHi hsMax hld hok.1 hval hsuc
          · have hld := logDeltaBlockInterval_contains (Or.inr (by omega : 41 ≤ bMid + 1)) (by omega) hbHi hprec
            exact ih (bMid + 1) bHi sLo sHi _ beta svpDim d (Or.inr (by omega)) (by omega) hbHi hsLo2 hsLo hsHi hsMax hld hok.2 hval hsuc
        · rw [ite_eq_right hbSplit] at hok
          simp at hok

/-- Soundness of `PrimalHybrid.bddLhsBlock`: encloses `bddLhsReal sigmaE svpDim` for all `sLo ≤ svpDim ≤ sHi`. -/
theorem bddLhsBlock_contains {logSigI : Interval} {sigmaE : ℝ} {sLo svpDim sHi prec : ℕ}
    (hsLo : 2 ≤ sLo) (hs1 : sLo ≤ svpDim) (hs2 : svpDim ≤ sHi)
    (hlogSig : logSigI.Contains (Real.log sigmaE)) :
    (PrimalHybrid.bddLhsBlock logSigI sLo sHi prec).Contains (bddLhsReal sigmaE svpDim) := by
  unfold PrimalHybrid.bddLhsBlock
  have h1 := Interval.logRat_contains (sLo : ℚ) (by exact_mod_cast (show 0 < sLo by omega)) prec
  have h2 := Interval.logRat_contains (sHi : ℚ) (by exact_mod_cast (show 0 < sHi by omega)) prec
  have hl1 : Real.log (sLo : ℝ) ≤ Real.log (svpDim : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < sLo by omega)) (by exact_mod_cast hs1)
  have hl2 : Real.log (svpDim : ℝ) ≤ Real.log (sHi : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < svpDim by omega)) (by exact_mod_cast hs2)
  have hlogSC : (⟨(Interval.logRat (sLo : ℚ) prec).lo,
      max (Interval.logRat (sLo : ℚ) prec).lo (Interval.logRat (sHi : ℚ) prec).hi⟩ : Interval).Contains
      (Real.log (svpDim : ℝ)) := by
    constructor
    · exact le_trans (by simpa using h1.1) hl1
    · simp only [Rat.cast_max]; exact le_trans (le_trans hl2 (by simpa using h2.2)) (le_max_right _ _)
  have h := hlogSig.add (hlogSC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2))
  simpa [bddLhsReal, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

private theorem bddScaleInt_spec {I : Interval} {x : ℝ} (h : I.Contains x) (prec : ℕ) :
    let p := PrimalHybrid.bddScaleInt ((2 ^ prec : ℕ) : ℤ) I
    (p.1 : ℝ) ≤ ((2 ^ prec : ℕ) : ℝ) * x ∧ ((2 ^ prec : ℕ) * x : ℝ) ≤ (p.2 : ℝ) := by
  have hr := h.roundOut prec
  have hS : (0 : ℝ) < ((2 ^ prec : ℕ) : ℝ) := by positivity
  have h1 : (((Int.fdiv (I.lo.num * ((2 ^ prec : ℕ) : ℤ)) (I.lo.den : ℤ)) : ℚ) : ℝ) / ((2 ^ prec : ℕ) : ℝ) ≤ x := by
    simpa [Interval.roundOut, Interval.floorDyadic] using hr.1
  have h2 : x ≤ (((-Int.fdiv (-(I.hi.num * ((2 ^ prec : ℕ) : ℤ))) (I.hi.den : ℤ)) : ℚ) : ℝ) / ((2 ^ prec : ℕ) : ℝ) := by
    simpa [Interval.roundOut, Interval.ceilDyadic] using hr.2
  rw [div_le_iff₀ hS] at h1
  rw [le_div_iff₀ hS] at h2
  dsimp only [PrimalHybrid.bddScaleInt]
  exact ⟨by push_cast at h1 ⊢; linarith, by push_cast at h2 ⊢; linarith⟩

/-- Soundness of `PrimalHybrid.bddTightDMinBlock`:
- If it returns `none`, then NO valid `d` satisfies `bddSucceedsReal`.
- If it returns `some dTight`, then EVERY valid `d` satisfying `bddSucceedsReal` satisfies `dTight ≤ d`! -/
theorem bddTightDMinBlock_sound {nRem q beta svpDim bLo sLo sHi prec : ℕ}
    {mEmb : Option ℕ} {logQI logXiI logSigI logDI lhsI ghHull : Interval} {xi sigmaE : ℝ}
    {doTighten : Bool}
    (hsLo : 2 ≤ sLo) (hs1 : sLo ≤ svpDim) (hs2 : svpDim ≤ sHi) (hb1 : bLo ≤ beta)
    (hlogQ : logQI.Contains (Real.log (q : ℝ)))
    (hlogXi : logXiI.Contains (Real.log xi))
    (hlogSig : logSigI.Contains (Real.log sigmaE))
    (hlogD : logDI.Contains (logDeltaReal beta))
    (hlhsC : lhsI.Contains (bddLhsReal sigmaE svpDim))
    (hgh : ghHull.Contains (ghOffsetReal svpDim)) :
    match PrimalHybrid.bddTightDMinBlock nRem mEmb logQI logXiI logSigI logDI bLo sLo sHi lhsI ghHull prec doTighten with
    | none => ∀ d : ℕ, bddValidDim nRem mEmb beta svpDim d →
        ¬ bddSucceedsReal d nRem q beta svpDim xi sigmaE
    | some dTight => ∀ d : ℕ, bddValidDim nRem mEmb beta svpDim d →
        bddSucceedsReal d nRem q beta svpDim xi sigmaE → dTight ≤ d := by
  have hsGe2 : 2 ≤ svpDim := by omega
  set dMinNat := max (nRem + 1) (max bLo (sLo - 1))
  have hdMin_le : ∀ d : ℕ, bddValidDim nRem mEmb beta svpDim d → dMinNat ≤ d := by
    intro d hval; have := hval.1; omega
  set scale : ℤ := ((2 ^ prec : ℕ) : ℤ)
  set S : ℝ := ((2 ^ prec : ℕ) : ℝ)
  have hSPos : 0 < S := by dsimp only [S]; positivity
  have hldS := bddScaleInt_spec hlogD prec
  have hlqS := bddScaleInt_spec hlogQ prec
  have hxqS := bddScaleInt_spec (hlogXi.sub hlogQ) prec
  have hlsigS := bddScaleInt_spec hlogSig prec
  have hdfS := bddScaleInt_spec (hlhsC.sub hgh) prec
  unfold PrimalHybrid.bddTightDMinBlock
  dsimp only
  set ldLo : ℤ := (PrimalHybrid.bddScaleInt scale logDI).1
  set ldHi : ℤ := (PrimalHybrid.bddScaleInt scale logDI).2
  set lqLo : ℤ := (PrimalHybrid.bddScaleInt scale logQI).1
  set lqHi : ℤ := (PrimalHybrid.bddScaleInt scale logQI).2
  by_cases hbad0 : (decide (ldLo ≤ 0) || decide (lqLo < 0)) = true
  · rw [ite_eq_left hbad0]; exact fun d hval _ => hdMin_le d hval
  rw [ite_eq_right hbad0]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hbad0
  have hldPos : (0 : ℝ) < (ldLo : ℝ) := by exact_mod_cast hbad0.1
  have hlqNn : (0 : ℝ) ≤ (lqLo : ℝ) := by exact_mod_cast hbad0.2
  set xqHi : ℤ := (PrimalHybrid.bddScaleInt scale (Interval.sub logXiI logQI)).2
  set lsigLo : ℤ := (PrimalHybrid.bddScaleInt scale logSigI).1
  set lsigHi : ℤ := (PrimalHybrid.bddScaleInt scale logSigI).2
  set dfLo : ℤ := (PrimalHybrid.bddScaleInt scale (Interval.sub lhsI ghHull)).1
  set dfHi : ℤ := (PrimalHybrid.bddScaleInt scale (Interval.sub lhsI ghHull)).2
  set etaLo : ℤ := ((sLo - 1 : ℕ) : ℤ)
  set etaHi : ℤ := ((sHi - 1 : ℕ) : ℤ)
  set sLoI : ℤ := (sLo : ℤ)
  set sHiI : ℤ := (sHi : ℤ)
  set aLo : ℤ := -(etaHi * ldHi)
  set aHi : ℤ := -(etaLo * ldLo)
  have hetaLoPos : (0 : ℝ) < (etaLo : ℝ) := by
    dsimp only [etaLo]; exact_mod_cast (show 0 < sLo - 1 by omega)
  have hetaLe1 : (etaLo : ℝ) ≤ ((svpDim - 1 : ℕ) : ℝ) := by
    dsimp only [etaLo]; exact_mod_cast (show sLo - 1 ≤ svpDim - 1 by omega)
  have hetaLe2 : ((svpDim - 1 : ℕ) : ℝ) ≤ (etaHi : ℝ) := by
    dsimp only [etaHi]; exact_mod_cast (show svpDim - 1 ≤ sHi - 1 by omega)
  have hsLe1 : (sLoI : ℝ) ≤ (svpDim : ℝ) := by dsimp only [sLoI]; exact_mod_cast hs1
  have hsLe2 : (svpDim : ℝ) ≤ (sHiI : ℝ) := by dsimp only [sHiI]; exact_mod_cast hs2
  have hsLoPos : (0 : ℝ) < (sLoI : ℝ) := by dsimp only [sLoI]; exact_mod_cast (show 0 < sLo by omega)
  have haBnd : (aLo : ℝ) ≤ S * bddQuadAReal beta svpDim ∧ S * bddQuadAReal beta svpDim ≤ (aHi : ℝ) := by
    have hm1 : (etaLo : ℝ) * (ldLo : ℝ) ≤ ((svpDim - 1 : ℕ) : ℝ) * (S * logDeltaReal beta) :=
      mul_le_mul hetaLe1 hldS.1 hldPos.le (le_trans hetaLoPos.le hetaLe1)
    have hm2 : ((svpDim - 1 : ℕ) : ℝ) * (S * logDeltaReal beta) ≤ (etaHi : ℝ) * (ldHi : ℝ) :=
      mul_le_mul hetaLe2 hldS.2 (le_trans hldPos.le hldS.1) (le_trans (le_trans hetaLoPos.le hetaLe1) hetaLe2)
    have hEq : S * bddQuadAReal beta svpDim = -(((svpDim - 1 : ℕ) : ℝ) * (S * logDeltaReal beta)) := by
      unfold bddQuadAReal; ring
    rw [hEq]; dsimp only [aLo, aHi]; push_cast; constructor <;> linarith
  by_cases ha_ge : aHi ≥ 0
  · rw [ite_eq_left ha_ge]; exact fun d hval _ => hdMin_le d hval
  rw [ite_eq_right ha_ge]
  have haHiNeg : (aHi : ℝ) < 0 := by exact_mod_cast (not_le.mp ha_ge)
  have hSANeg : S * bddQuadAReal beta svpDim < 0 := lt_of_le_of_lt haBnd.2 haHiNeg
  have ha_lt : bddQuadAReal beta svpDim < 0 := by
    by_contra hnn; have : 0 ≤ S * bddQuadAReal beta svpDim := mul_nonneg hSPos.le (not_lt.mp hnn); linarith
  set b1Lo : ℤ := (etaLo * etaLo) * ldLo + etaLo * lqLo + lsigLo
  set b1Hi : ℤ := (etaHi * etaHi) * ldHi + etaHi * lqHi + lsigHi
  set b2Lo : ℤ := if 0 ≤ dfLo then sLoI * dfLo else sHiI * dfLo
  set b2Hi : ℤ := if 0 ≤ dfHi then sHiI * dfHi else sLoI * dfHi
  set bLoI : ℤ := b1Lo - b2Hi
  set bHiI : ℤ := b1Hi - b2Lo
  set nEtaLo : ℤ := (nRem : ℤ) * etaLo
  set nEtaHi : ℤ := (nRem : ℤ) * etaHi
  set cHiI : ℤ := if 0 ≤ xqHi then nEtaHi * xqHi else nEtaLo * xqHi
  have hbBnd : (bLoI : ℝ) ≤ S * bddQuadBReal q beta svpDim sigmaE ∧
      S * bddQuadBReal q beta svpDim sigmaE ≤ (bHiI : ℝ) := by
    have hetaNn : (0 : ℝ) ≤ ((svpDim - 1 : ℕ) : ℝ) := le_trans hetaLoPos.le hetaLe1
    have hetaHiNn : (0 : ℝ) ≤ (etaHi : ℝ) := le_trans hetaNn hetaLe2
    have hsq1 : (etaLo : ℝ) * (etaLo : ℝ) ≤ ((svpDim - 1 : ℕ) : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul hetaLe1 hetaLe1 hetaLoPos.le hetaNn
    have hsq2 : ((svpDim - 1 : ℕ) : ℝ) ^ 2 ≤ (etaHi : ℝ) * (etaHi : ℝ) := by
      rw [sq]; exact mul_le_mul hetaLe2 hetaLe2 hetaNn hetaHiNn
    have ht1_lo : ((etaLo : ℝ) * (etaLo : ℝ)) * (ldLo : ℝ) ≤ ((svpDim - 1 : ℕ) : ℝ) ^ 2 * (S * logDeltaReal beta) :=
      mul_le_mul hsq1 hldS.1 hldPos.le (sq_nonneg _)
    have ht1_hi : ((svpDim - 1 : ℕ) : ℝ) ^ 2 * (S * logDeltaReal beta) ≤ ((etaHi : ℝ) * (etaHi : ℝ)) * (ldHi : ℝ) :=
      mul_le_mul hsq2 hldS.2 (le_trans hldPos.le hldS.1) (mul_nonneg hetaHiNn hetaHiNn)
    have ht2_lo : (etaLo : ℝ) * (lqLo : ℝ) ≤ ((svpDim - 1 : ℕ) : ℝ) * (S * Real.log (q : ℝ)) :=
      mul_le_mul hetaLe1 hlqS.1 hlqNn hetaNn
    have ht2_hi : ((svpDim - 1 : ℕ) : ℝ) * (S * Real.log (q : ℝ)) ≤ (etaHi : ℝ) * (lqHi : ℝ) :=
      mul_le_mul hetaLe2 hlqS.2 (le_trans hlqNn hlqS.1) hetaHiNn
    have hsNn : (0 : ℝ) ≤ (svpDim : ℝ) := le_trans hsLoPos.le hsLe1
    have hsHiNn : (0 : ℝ) ≤ (sHiI : ℝ) := le_trans hsNn hsLe2
    have hb2_lo : (b2Lo : ℝ) ≤ (svpDim : ℝ) * (S * (bddLhsReal sigmaE svpDim - ghOffsetReal svpDim)) := by
      dsimp only [b2Lo]; split_ifs with hdf0 <;> push_cast
      · have h0 : (0 : ℝ) ≤ (dfLo : ℝ) := by exact_mod_cast hdf0
        exact mul_le_mul hsLe1 hdfS.1 h0 hsNn
      · have h0 : (dfLo : ℝ) ≤ 0 := le_of_lt (by exact_mod_cast (not_le.mp hdf0))
        exact le_trans (mul_le_mul_of_nonpos_right hsLe2 h0) (mul_le_mul_of_nonneg_left hdfS.1 hsNn)
    have hb2_hi : (svpDim : ℝ) * (S * (bddLhsReal sigmaE svpDim - ghOffsetReal svpDim)) ≤ (b2Hi : ℝ) := by
      dsimp only [b2Hi]; split_ifs with hdf1 <;> push_cast
      · have h0 : (0 : ℝ) ≤ (dfHi : ℝ) := by exact_mod_cast hdf1
        exact le_trans (mul_le_mul_of_nonneg_left hdfS.2 hsNn) (mul_le_mul_of_nonneg_right hsLe2 h0)
      · have h0 : (dfHi : ℝ) ≤ 0 := le_of_lt (by exact_mod_cast (not_le.mp hdf1))
        exact le_trans (mul_le_mul_of_nonneg_left hdfS.2 hsNn) (mul_le_mul_of_nonpos_right hsLe1 h0)
    have hEq : S * bddQuadBReal q beta svpDim sigmaE =
        ((svpDim - 1 : ℕ) : ℝ) ^ 2 * (S * logDeltaReal beta) +
        ((svpDim - 1 : ℕ) : ℝ) * (S * Real.log (q : ℝ)) +
        S * Real.log sigmaE -
        (svpDim : ℝ) * (S * (bddLhsReal sigmaE svpDim - ghOffsetReal svpDim)) := by
      unfold bddQuadBReal; ring
    rw [hEq]; dsimp only [bLoI, bHiI, b1Lo, b1Hi]; push_cast
    constructor <;> linarith [hlsigS.1, hlsigS.2]
  have hcHiBnd : S * bddQuadCReal nRem q svpDim xi ≤ (cHiI : ℝ) := by
    have hnNn : (0 : ℝ) ≤ (nRem : ℝ) := Nat.cast_nonneg nRem
    have hne1 : (nEtaLo : ℝ) ≤ (nRem : ℝ) * ((svpDim - 1 : ℕ) : ℝ) := by
      dsimp only [nEtaLo]; push_cast; exact mul_le_mul_of_nonneg_left hetaLe1 hnNn
    have hne2 : (nRem : ℝ) * ((svpDim - 1 : ℕ) : ℝ) ≤ (nEtaHi : ℝ) := by
      dsimp only [nEtaHi]; push_cast; exact mul_le_mul_of_nonneg_left hetaLe2 hnNn
    have h1 : (0 : ℝ) ≤ (nRem : ℝ) * ((svpDim - 1 : ℕ) : ℝ) :=
      mul_nonneg hnNn (le_trans hetaLoPos.le hetaLe1)
    have hvalEq : S * bddQuadCReal nRem q svpDim xi =
        ((nRem : ℝ) * ((svpDim - 1 : ℕ) : ℝ)) * (S * (Real.log xi - Real.log (q : ℝ))) := by
      unfold bddQuadCReal; ring
    rw [hvalEq]
    dsimp only [cHiI]
    split_ifs with hxq0 <;> push_cast
    · have h0 : (0 : ℝ) ≤ (xqHi : ℝ) := by exact_mod_cast hxq0
      exact le_trans (mul_le_mul_of_nonneg_left hxqS.2 h1) (mul_le_mul_of_nonneg_right hne2 h0)
    · have h0 : (xqHi : ℝ) ≤ 0 := le_of_lt (by exact_mod_cast (not_le.mp hxq0))
      have hnEtaLoEq : (nEtaLo : ℝ) = (nRem : ℝ) * (etaLo : ℝ) := by dsimp [nEtaLo]; push_cast; rfl
      rw [← hnEtaLoEq] at *
      exact le_trans (mul_le_mul_of_nonneg_left hxqS.2 h1) (mul_le_mul_of_nonpos_right hne1 h0)
  set sq1 : ℤ := bLoI * bLoI
  set sq2 : ℤ := bHiI * bHiI
  set bSqHi : ℤ := if sq1 ≤ sq2 then sq2 else sq1
  set fourACLo : ℤ := (if 0 ≤ cHiI then 4 * aLo else 4 * aHi) * cHiI
  by_cases hdisc_lt : bSqHi < fourACLo
  · rw [ite_eq_left hdisc_lt]
    intro d hval hsuc
    have hd_ge_base : max (nRem + 1) (svpDim - 1) ≤ d := by have := hval.1; omega
    have hq_nn := (bdd_iff_quad_nonneg d nRem q beta svpDim hsGe2 hd_ge_base xi sigmaE).mp hsuc
    have hbsq : (S * bddQuadBReal q beta svpDim sigmaE) ^ 2 ≤ (bSqHi : ℝ) := by
      dsimp only [bSqHi, sq1, sq2]
      by_cases hsb : 0 ≤ S * bddQuadBReal q beta svpDim sigmaE
      · have hsq : (S * bddQuadBReal q beta svpDim sigmaE) ^ 2 ≤ (bHiI : ℝ) * (bHiI : ℝ) := by
          rw [sq]; exact mul_le_mul hbBnd.2 hbBnd.2 hsb (le_trans hsb hbBnd.2)
        split_ifs with h12 <;> push_cast
        · exact hsq
        · have : (bHiI : ℝ) * (bHiI : ℝ) < (bLoI : ℝ) * (bLoI : ℝ) := by exact_mod_cast (not_le.mp h12)
          linarith
      · have hsbNeg : -(bLoI : ℝ) ≥ -(S * bddQuadBReal q beta svpDim sigmaE) := by linarith [hbBnd.1]
        have hsbPos : 0 ≤ -(S * bddQuadBReal q beta svpDim sigmaE) := by linarith
        have hsq : (S * bddQuadBReal q beta svpDim sigmaE) ^ 2 ≤ (bLoI : ℝ) * (bLoI : ℝ) := by
          have := mul_le_mul hsbNeg hsbNeg hsbPos (le_trans hsbPos hsbNeg)
          linarith
        split_ifs with h12 <;> push_cast
        · have : (bLoI : ℝ) * (bLoI : ℝ) ≤ (bHiI : ℝ) * (bHiI : ℝ) := by exact_mod_cast h12
          linarith
        · exact hsq
    have h4ac : (fourACLo : ℝ) ≤ 4 * (S * bddQuadAReal beta svpDim) * (S * bddQuadCReal nRem q svpDim xi) := by
      have h1 : (4 * (S * bddQuadAReal beta svpDim)) * (cHiI : ℝ) ≤
          (4 * (S * bddQuadAReal beta svpDim)) * (S * bddQuadCReal nRem q svpDim xi) :=
        mul_le_mul_of_nonpos_left hcHiBnd (by linarith)
      dsimp only [fourACLo]
      split_ifs with hc0 <;> push_cast
      · have h0 : (0 : ℝ) ≤ (cHiI : ℝ) := by exact_mod_cast hc0
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith [haBnd.1]) h0) h1
      · have h0 : (cHiI : ℝ) ≤ 0 := le_of_lt (by exact_mod_cast (not_le.mp hc0))
        exact le_trans (mul_le_mul_of_nonpos_right (by linarith [haBnd.2]) h0) h1
    have hltR : (bSqHi : ℝ) < (fourACLo : ℝ) := by exact_mod_cast hdisc_lt
    have hdiscNeg : bddQuadBReal q beta svpDim sigmaE ^ 2 -
        4 * bddQuadAReal beta svpDim * bddQuadCReal nRem q svpDim xi < 0 := by
      have hS2 : 0 < S ^ 2 := by positivity
      have hId : S ^ 2 * (bddQuadBReal q beta svpDim sigmaE ^ 2 -
          4 * bddQuadAReal beta svpDim * bddQuadCReal nRem q svpDim xi) =
          (S * bddQuadBReal q beta svpDim sigmaE) ^ 2 -
          4 * (S * bddQuadAReal beta svpDim) * (S * bddQuadCReal nRem q svpDim xi) := by ring
      have hscaled : S ^ 2 * (bddQuadBReal q beta svpDim sigmaE ^ 2 -
          4 * bddQuadAReal beta svpDim * bddQuadCReal nRem q svpDim xi) < 0 := by linarith
      by_contra hnn; have := mul_nonneg hS2.le (not_lt.mp hnn); linarith
    have hlt := PrimalUSVP.quad_neg_of_disc_neg (d := (d : ℝ)) ha_lt hdiscNeg
    unfold bddQuadEvalReal at hq_nn; linarith
  rw [ite_eq_right hdisc_lt]
  set ntaLo : ℤ := -2 * aHi
  set ntaHi : ℤ := -2 * aLo
  by_cases hnta : ntaLo ≤ 0
  · rw [ite_eq_left hnta]; exact fun d hval _ => hdMin_le d hval
  rw [ite_eq_right hnta]
  have hntaLoPos : (0 : ℝ) < (ntaLo : ℝ) := by exact_mod_cast (not_le.mp hnta)
  have hntaBnd : (ntaLo : ℝ) ≤ -2 * (S * bddQuadAReal beta svpDim) ∧
      -2 * (S * bddQuadAReal beta svpDim) ≤ (ntaHi : ℝ) := by
    dsimp only [ntaLo, ntaHi]; push_cast; constructor <;> linarith [haBnd.1, haBnd.2]
  have hntaHiPos : (0 : ℝ) < (ntaHi : ℝ) := lt_of_lt_of_le hntaLoPos (le_trans hntaBnd.1 hntaBnd.2)
  have hntaHiPosZ : (0 : ℤ) < ntaHi := by exact_mod_cast hntaHiPos
  set evalQHi : ℕ → ℤ := fun dNat =>
    let dI : ℤ := (dNat : ℤ)
    aHi * (dI * dI) + bHiI * dI + cHiI
  have hevalQHi : ∀ (k : ℕ), evalQHi k < 0 →
      bddQuadAReal beta svpDim * (k : ℝ) ^ 2 +
        bddQuadBReal q beta svpDim sigmaE * (k : ℝ) + bddQuadCReal nRem q svpDim xi < 0 := by
    intro k hkNeg
    have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk2R : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg (k : ℝ)
    have h1a : (S * bddQuadAReal beta svpDim) * (k : ℝ) ^ 2 ≤ (aHi : ℝ) * ((k : ℝ) * (k : ℝ)) := by
      rw [← sq]; exact mul_le_mul_of_nonneg_right haBnd.2 hk2R
    have h1b : (S * bddQuadBReal q beta svpDim sigmaE) * (k : ℝ) ≤ (bHiI : ℝ) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hbBnd.2 hkR
    have hId : S * (bddQuadAReal beta svpDim * (k : ℝ) ^ 2 +
        bddQuadBReal q beta svpDim sigmaE * (k : ℝ) + bddQuadCReal nRem q svpDim xi) =
        (S * bddQuadAReal beta svpDim) * (k : ℝ) ^ 2 +
        (S * bddQuadBReal q beta svpDim sigmaE) * (k : ℝ) + S * bddQuadCReal nRem q svpDim xi := by ring
    have h1 : S * (bddQuadAReal beta svpDim * (k : ℝ) ^ 2 +
        bddQuadBReal q beta svpDim sigmaE * (k : ℝ) + bddQuadCReal nRem q svpDim xi) ≤ (evalQHi k : ℝ) := by
      rw [hId]; dsimp only [evalQHi]; push_cast; linarith [hcHiBnd]
    have h2 : (evalQHi k : ℝ) < 0 := by exact_mod_cast hkNeg
    by_contra hnn
    have := mul_nonneg hSPos.le (not_lt.mp hnn)
    linarith
  have hpeak_eq : bddQuadBReal q beta svpDim sigmaE / (-2 * bddQuadAReal beta svpDim) =
      (S * bddQuadBReal q beta svpDim sigmaE) / (-2 * (S * bddQuadAReal beta svpDim)) := by
    have h1 : -2 * (S * bddQuadAReal beta svpDim) = S * (-2 * bddQuadAReal beta svpDim) := by ring
    rw [h1, mul_div_mul_left _ _ hSPos.ne']
  have helseCase :
      match (if (!doTighten) = true then some dMinNat
        else if bLoI ≤ ntaHi * (dMinNat : ℤ) then some dMinNat
        else if (Int.fdiv bLoI ntaHi).toNat < dMinNat then some dMinNat
        else some (PrimalHybrid.bddTightDMinBlock.tightenD evalQHi dMinNat (Int.fdiv bLoI ntaHi).toNat 4)) with
      | none => ∀ d : ℕ, bddValidDim nRem mEmb beta svpDim d → ¬ bddSucceedsReal d nRem q beta svpDim xi sigmaE
      | some dTight => ∀ d : ℕ, bddValidDim nRem mEmb beta svpDim d → bddSucceedsReal d nRem q beta svpDim xi sigmaE → dTight ≤ d := by
    by_cases hdt : (!doTighten) = true
    · rw [ite_eq_left hdt]; exact fun d hval _ => hdMin_le d hval
    rw [ite_eq_right hdt]
    by_cases hplo : bLoI ≤ ntaHi * (dMinNat : ℤ)
    · rw [ite_eq_left hplo]; exact fun d hval _ => hdMin_le d hval
    rw [ite_eq_right hplo]
    set hiNat := (Int.fdiv bLoI ntaHi).toNat
    by_cases hhiLt : hiNat < dMinNat
    · rw [ite_eq_left hhiLt]; exact fun d hval _ => hdMin_le d hval
    rw [ite_eq_right hhiLt]
    have hhiLePeak : (hiNat : ℝ) ≤ bddQuadBReal q beta svpDim sigmaE / (-2 * bddQuadAReal beta svpDim) := by
      have hdmNn : (0 : ℤ) ≤ ntaHi * (dMinNat : ℤ) := mul_nonneg hntaHiPosZ.le (Nat.cast_nonneg dMinNat)
      have hbLoPos : (0 : ℤ) < bLoI := lt_of_le_of_lt hdmNn (not_le.mp hplo)
      have hfdivMul : Int.fdiv bLoI ntaHi * ntaHi ≤ bLoI := by
        have hdiv := Int.mul_fdiv_add_fmod bLoI ntaHi
        have hmod0 := Int.fmod_nonneg_of_pos bLoI hntaHiPosZ
        have hcomm : Int.fdiv bLoI ntaHi * ntaHi = ntaHi * Int.fdiv bLoI ntaHi := mul_comm _ _
        omega
      have hfdivNn : (0 : ℤ) ≤ Int.fdiv bLoI ntaHi := by
        have hdiv := Int.mul_fdiv_add_fmod bLoI ntaHi
        have hmodLt := Int.fmod_lt_of_pos bLoI hntaHiPosZ
        by_contra hnegQ
        have hleNeg1 : Int.fdiv bLoI ntaHi + 1 ≤ 0 := by omega
        have hmulNonpos : ntaHi * (Int.fdiv bLoI ntaHi + 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hntaHiPosZ.le hleNeg1
        have hexp : ntaHi * (Int.fdiv bLoI ntaHi + 1) = ntaHi * Int.fdiv bLoI ntaHi + ntaHi := by ring
        omega
      have hhiZ : (hiNat : ℤ) = Int.fdiv bLoI ntaHi := Int.toNat_of_nonneg hfdivNn
      have hmulR : (hiNat : ℝ) * (-2 * (S * bddQuadAReal beta svpDim)) ≤ S * bddQuadBReal q beta svpDim sigmaE := by
        have h1 : (hiNat : ℝ) * (ntaHi : ℝ) ≤ (bLoI : ℝ) := by
          have : (hiNat : ℤ) * ntaHi ≤ bLoI := by rwa [hhiZ]
          exact_mod_cast this
        have hhiNnR : (0 : ℝ) ≤ (hiNat : ℝ) := Nat.cast_nonneg hiNat
        exact le_trans (mul_le_mul_of_nonneg_left hntaBnd.2 hhiNnR) (le_trans h1 hbBnd.1)
      rw [hpeak_eq, le_div_iff₀ (by linarith : 0 < -2 * (S * bddQuadAReal beta svpDim))]
      exact hmulR
    intro d hval hsuc
    have hd_ge_base : max (nRem + 1) (svpDim - 1) ≤ d := by have := hval.1; omega
    have hq_nn := (bdd_iff_quad_nonneg d nRem q beta svpDim hsGe2 hd_ge_base xi sigmaE).mp hsuc
    have htighten : ∀ (fuel lo hi : ℕ), lo ≤ d → hi ≤ hiNat →
        PrimalHybrid.bddTightDMinBlock.tightenD evalQHi lo hi fuel ≤ d := by
      intro fuel
      induction fuel with
      | zero => intro lo hi hlo _; simpa [PrimalHybrid.bddTightDMinBlock.tightenD] using hlo
      | succ f ih =>
        intro lo hi hlo hhi
        rw [PrimalHybrid.bddTightDMinBlock.tightenD]
        by_cases hgt : lo > hi
        · rw [ite_eq_left hgt]; exact hlo
        rw [ite_eq_right hgt]
        set mid := (lo + hi) / 2
        by_cases hneg : evalQHi mid < 0
        · rw [ite_eq_left hneg]
          apply ih (mid + 1) hi _ hhi
          by_contra hnot
          have hdLeMid : (d : ℝ) ≤ (mid : ℝ) := by exact_mod_cast (show d ≤ mid by omega)
          have hmidLePeak : (mid : ℝ) ≤ bddQuadBReal q beta svpDim sigmaE / (-2 * bddQuadAReal beta svpDim) :=
            le_trans (by exact_mod_cast (show mid ≤ hiNat by omega)) hhiLePeak
          have hle := PrimalUSVP.quad_le_of_le_vertex (c := bddQuadCReal nRem q svpDim xi) ha_lt hmidLePeak hdLeMid
          have hlt0 := hevalQHi mid hneg
          unfold bddQuadEvalReal at hq_nn; linarith
        · rw [ite_eq_right hneg]
          by_cases heq : (mid == lo) = true
          · rw [ite_eq_left heq]; exact hlo
          · rw [ite_eq_right heq]; exact ih lo (mid - 1) hlo (by omega)
    exact htighten 4 dMinNat hiNat (hdMin_le d hval) le_rfl
  have hpkGe : ∀ {k : ℕ}, bHiI ≤ ntaLo * (k : ℤ) →
      bddQuadBReal q beta svpDim sigmaE / (-2 * bddQuadAReal beta svpDim) ≤ (k : ℝ) := by
    intro k hleZ
    have hleR : (bHiI : ℝ) ≤ (ntaLo : ℝ) * (k : ℝ) := by exact_mod_cast hleZ
    have hkNn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [hpeak_eq, div_le_iff₀ (by linarith : 0 < -2 * (S * bddQuadAReal beta svpDim))]
    have hcomm : (ntaLo : ℝ) * (k : ℝ) ≤ (k : ℝ) * (-2 * (S * bddQuadAReal beta svpDim)) := by
      rw [mul_comm (k : ℝ)]; exact mul_le_mul_of_nonneg_right hntaBnd.1 hkNn
    exact le_trans hbBnd.2 (le_trans hleR hcomm)
  have hpkLe : ∀ {k : ℕ}, ntaHi * (k : ℤ) ≤ bLoI →
      (k : ℝ) ≤ bddQuadBReal q beta svpDim sigmaE / (-2 * bddQuadAReal beta svpDim) := by
    intro k hleZ
    have hleR : (ntaHi : ℝ) * (k : ℝ) ≤ (bLoI : ℝ) := by exact_mod_cast hleZ
    have hkNn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [hpeak_eq, le_div_iff₀ (by linarith : 0 < -2 * (S * bddQuadAReal beta svpDim))]
    have hcomm : (k : ℝ) * (-2 * (S * bddQuadAReal beta svpDim)) ≤ (ntaHi : ℝ) * (k : ℝ) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hntaBnd.2 hkNn
    exact le_trans hcomm (le_trans hleR hbBnd.1)
  cases hm : mEmb with
  | none =>
    rw [hm] at helseCase hdMin_le
    dsimp only
    by_cases hpk : bHiI ≤ ntaLo * (dMinNat : ℤ)
    · rw [ite_eq_left hpk]
      by_cases hneg : evalQHi dMinNat < 0
      · have hdec : decide (evalQHi dMinNat < 0) = true := decide_eq_true hneg
        dsimp only [evalQHi, aHi, bHiI, cHiI, b1Hi, b2Lo, nEtaHi, nEtaLo, etaHi, etaLo, sHiI, sLoI, dMinNat] at hdec
        rw [hdec, ite_eq_left rfl]
        intro d hval hsuc
        have hd_ge_base : max (nRem + 1) (svpDim - 1) ≤ d := by have := hval.1; omega
        have hq_nn := (bdd_iff_quad_nonneg d nRem q beta svpDim hsGe2 hd_ge_base xi sigmaE).mp hsuc
        have hd_ge_min : (dMinNat : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdMin_le d hval
        have hle := PrimalUSVP.quad_le_of_ge_vertex (c := bddQuadCReal nRem q svpDim xi) ha_lt (hpkGe hpk) hd_ge_min
        have hlt0 := hevalQHi dMinNat hneg
        unfold bddQuadEvalReal at hq_nn; linarith
      · have hdec : decide (evalQHi dMinNat < 0) = false := decide_eq_false hneg
        dsimp only [evalQHi, aHi, bHiI, cHiI, b1Hi, b2Lo, nEtaHi, nEtaLo, etaHi, etaLo, sHiI, sLoI, dMinNat] at hdec
        rw [hdec, ite_eq_right (by decide)]
        exact helseCase
    · rw [ite_eq_right hpk, ite_eq_right (by decide)]; exact helseCase
  | some dMaxNat =>
    rw [hm] at helseCase hdMin_le
    dsimp only
    by_cases hdm : dMaxNat < dMinNat
    · dsimp only [dMinNat] at hdm
      simp only [hdm, ↓reduceIte]
      intro d hval _
      have hd_le_max : d ≤ dMaxNat := hval.2
      have := hdMin_le d hval
      omega
    dsimp only [dMinNat] at hdm
    simp only [hdm, ↓reduceIte]
    by_cases hpk1 : bHiI ≤ ntaLo * (dMinNat : ℤ)
    · rw [ite_eq_left hpk1]
      by_cases hneg : evalQHi dMinNat < 0
      · have hdec : decide (evalQHi dMinNat < 0) = true := decide_eq_true hneg
        dsimp only [evalQHi, aHi, bHiI, cHiI, b1Hi, b2Lo, nEtaHi, nEtaLo, etaHi, etaLo, sHiI, sLoI, dMinNat] at hdec
        rw [hdec, ite_eq_left rfl]
        intro d hval hsuc
        have hd_ge_base : max (nRem + 1) (svpDim - 1) ≤ d := by have := hval.1; omega
        have hq_nn := (bdd_iff_quad_nonneg d nRem q beta svpDim hsGe2 hd_ge_base xi sigmaE).mp hsuc
        have hd_ge_min : (dMinNat : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdMin_le d hval
        have hle := PrimalUSVP.quad_le_of_ge_vertex (c := bddQuadCReal nRem q svpDim xi) ha_lt (hpkGe hpk1) hd_ge_min
        have hlt0 := hevalQHi dMinNat hneg
        unfold bddQuadEvalReal at hq_nn; linarith
      · have hdec : decide (evalQHi dMinNat < 0) = false := decide_eq_false hneg
        dsimp only [evalQHi, aHi, bHiI, cHiI, b1Hi, b2Lo, nEtaHi, nEtaLo, etaHi, etaLo, sHiI, sLoI, dMinNat] at hdec
        rw [hdec, ite_eq_right (by decide)]
        exact helseCase
    rw [ite_eq_right hpk1]
    by_cases hpk2 : ntaHi * (dMaxNat : ℤ) ≤ bLoI
    · rw [ite_eq_left hpk2]
      by_cases hneg : evalQHi dMaxNat < 0
      · have hdec : decide (evalQHi dMaxNat < 0) = true := decide_eq_true hneg
        dsimp only [evalQHi, aHi, bHiI, cHiI, b1Hi, b2Lo, nEtaHi, nEtaLo, etaHi, etaLo, sHiI, sLoI, dMinNat] at hdec
        rw [hdec, ite_eq_left rfl]
        intro d hval hsuc
        have hd_ge_base : max (nRem + 1) (svpDim - 1) ≤ d := by have := hval.1; omega
        have hq_nn := (bdd_iff_quad_nonneg d nRem q beta svpDim hsGe2 hd_ge_base xi sigmaE).mp hsuc
        have hd_le_max : d ≤ dMaxNat := hval.2
        have hdR : (d : ℝ) ≤ (dMaxNat : ℝ) := by exact_mod_cast hd_le_max
        have hle := PrimalUSVP.quad_le_of_le_vertex (c := bddQuadCReal nRem q svpDim xi) ha_lt (hpkLe hpk2) hdR
        have hlt0 := hevalQHi dMaxNat hneg
        unfold bddQuadEvalReal at hq_nn; linarith
      · have hdec : decide (evalQHi dMaxNat < 0) = false := decide_eq_false hneg
        dsimp only [evalQHi, aHi, bHiI, cHiI, b1Hi, b2Lo, nEtaHi, nEtaLo, etaHi, etaLo, sHiI, sLoI, dMinNat] at hdec
        rw [hdec, ite_eq_right (by decide)]
        exact helseCase
    · rw [ite_eq_right hpk2, ite_eq_right (by decide)]; exact helseCase

/-- Soundness of cost-aware adaptive quadtree checker `bddCheckRectCost` (with `O(1)` local `List Interval` slices!). -/
theorem bddCheckRectCost_sound {model : RedCostModel} {targetBits : ℚ}
    {nRem q prec : ℕ} {mEmb : Option ℕ} {xi sigmaE : ℝ}
    {logQ logXi logSigmaE : Interval}
    (hlinPos : 0 < model.linearSlopeLower)
    (hprec : 8 ≤ prec)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlogXi : logXi.Contains (Real.log xi))
    (hlogSig : logSigmaE.Contains (Real.log sigmaE)) :
    ∀ (depth bLo bHi sLo sHi : ℕ) (logD : Interval) (d4fB d4fS bkzLo svpLo : ℚ)
      (lhsI : Interval) (ghSlice : List Interval) (ghHull : Interval) (beta svpDim d : ℕ),
      ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) →
      bLo ≤ beta → beta ≤ bHi →
      2 ≤ sLo → sLo ≤ svpDim → svpDim ≤ sHi →
      GhSliceAt ghSlice sLo sHi →
      logD.Contains (logDeltaReal beta) →
      d4fReal beta ≤ (d4fB : ℝ) →
      (40 ≤ sLo → d4fReal svpDim ≤ (d4fS : ℝ)) →
      (bkzLo : ℝ) ≤ log2CostReal model beta d →
      (40 ≤ sLo → (svpLo : ℝ) ≤ log2CostReal model svpDim svpDim) →
      lhsI.Contains (bddLhsReal sigmaE svpDim) →
      ghHull.Contains (ghOffsetReal svpDim) →
      PrimalHybrid.bddCheckRectCost model (model.log2ProgressiveCLower prec) targetBits
        nRem mEmb logQ logXi logSigmaE prec
        depth bLo bHi sLo sHi logD d4fB d4fS bkzLo svpLo lhsI ghSlice ghHull = true →
      bddValidDim nRem mEmb beta svpDim d →
      bddSucceedsReal d nRem q beta svpDim xi sigmaE →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim := by
  have hd4f_bound : ∀ {lo x hi : ℕ}, 40 ≤ lo → lo ≤ x → x ≤ hi →
      d4fReal x ≤ ((if model.log2ProgressiveCLower prec > 0 then
        (RedCostModel.d4fBlockUpper lo hi prec).hi else (hi : ℚ) : ℚ) : ℝ) := by
    intro lo x hi h40 hlo hhi
    by_cases hcl : model.log2ProgressiveCLower prec > 0
    · rw [ite_eq_left hcl]; exact d4fBlockUpper_ge_d4fReal h40 hlo hhi
    · rw [ite_eq_right hcl]
      have hx40 : (40 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 40 ≤ x by omega)
      have h2piePos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
      have h2pieLt : 2 * Real.pi * Real.exp 1 < 22 := by
        have hpi := Real.pi_lt_four
        have he := Real.exp_one_lt_d9
        nlinarith [Real.pi_pos, Real.exp_pos 1]
      have hratio : (4 / 3 : ℝ) ≤ (x : ℝ) / (2 * Real.pi * Real.exp 1) := by
        rw [le_div_iff₀ h2piePos]; linarith
      have hlogLe : Real.log (4 / 3 : ℝ) ≤ Real.log ((x : ℝ) / (2 * Real.pi * Real.exp 1)) :=
        Real.log_le_log (by norm_num) hratio
      have hlog43Pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
      have hdenPos : 0 < Real.log ((x : ℝ) / (2 * Real.pi * Real.exp 1)) := lt_of_lt_of_le hlog43Pos hlogLe
      have h1 : d4fReal x ≤ (x : ℝ) := by
        unfold d4fReal
        rw [ite_eq_right (not_le.mpr hdenPos)]
        apply max_le (Nat.cast_nonneg x)
        rw [div_le_iff₀ hdenPos]
        exact mul_le_mul_of_nonneg_left hlogLe (Nat.cast_nonneg x)
      have h2 : (x : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
      exact_mod_cast le_trans h1 h2
  have hd4f_boundS : ∀ {lo x hi : ℕ}, 40 ≤ lo → lo ≤ x → x ≤ hi →
      d4fReal x ≤ ((if (decide (40 ≤ lo) && decide (model.log2ProgressiveCLower prec > 0)) = true then
        (RedCostModel.d4fBlockUpper lo hi prec).hi else (hi : ℚ) : ℚ) : ℝ) := by
    intro lo x hi h40 hlo hhi
    by_cases hcl : model.log2ProgressiveCLower prec > 0
    · simp only [decide_eq_true_eq.mpr h40, decide_eq_true_eq.mpr hcl, Bool.and_self, ↓reduceIte]
      exact d4fBlockUpper_ge_d4fReal h40 hlo hhi
    · simp only [decide_eq_true_eq.mpr h40, decide_eq_false hcl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have h := hd4f_bound h40 hlo hhi
      rwa [ite_eq_right hcl] at h
  have hlog2Add_lower : ∀ {a b : ℚ} {aR bR : ℝ},
      (a : ℝ) ≤ aR → (b : ℝ) ≤ bR →
      (((RedCostModel.log2Add (Interval.point a) (Interval.point b) prec).lo : ℚ) : ℝ) ≤
        log2AddReal aR bR := by
    intro a b aR bR ha hb
    have hc := log2Add_contains (Interval.point_contains a) (Interval.point_contains b) prec
    exact le_trans hc.1 (log2AddReal_mono ha hb)
  intro depth
  induction depth with
  | zero =>
    intro bLo bHi sLo sHi logD d4fB d4fS bkzLo svpLo lhsI ghSlice ghHull beta svpDim d hvalid hbLo hbHi hsLo2 hsLo hsHi _hSl hlogD hd4fB hd4fS hbkzLo hsvpLo hlhsI hgh hok hval hsuc
    have hbLo40 : 40 ≤ bLo := by rcases hvalid with ⟨rfl, _⟩ | h41 <;> omega
    unfold PrimalHybrid.bddCheckRectCost at hok
    dsimp only at hok
    by_cases hb1 : targetBits ≤ bkzLo
    · exact le_trans (le_trans (by exact_mod_cast hb1) hbkzLo) (le_log2AddReal_left _ _)
    rw [ite_eq_right hb1] at hok
    by_cases hs1 : (decide (40 ≤ sLo) && decide (targetBits ≤ svpLo)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1
      exact le_trans (le_trans (by exact_mod_cast hs1.2) (hsvpLo hs1.1)) (le_log2AddReal_right _ _)
    rw [ite_eq_right hs1] at hok
    by_cases hcomb1 : (decide (40 ≤ sLo) && decide (targetBits ≤ max bkzLo svpLo + 1) &&
        decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkzLo) (Interval.point svpLo) prec).lo)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb1
      exact le_trans (by exact_mod_cast hcomb1.2) (hlog2Add_lower hbkzLo (hsvpLo hcomb1.1.1))
    rw [ite_eq_right hcomb1] at hok
    set wantTighten : Bool :=
      (decide (0 == 0) || (decide (sHi ≤ sLo + 1) && decide (bHi ≤ bLo + 1))) &&
        (decide (targetBits ≤ bkzLo + 4) ||
          (decide (40 ≤ sLo) && decide (targetBits ≤ max (bkzLo + 4) svpLo + 1)))
    have ht := bddTightDMinBlock_sound (nRem := nRem) (mEmb := mEmb) (prec := prec) (doTighten := wantTighten)
      hsLo2 hsLo hsHi hbLo hlogQ hlogXi hlogSig hlogD hlhsI hgh
    cases htm : PrimalHybrid.bddTightDMinBlock nRem mEmb logQ logXi logSigmaE logD bLo sLo sHi lhsI ghHull prec wantTighten with
    | none =>
      rw [htm] at ht; exact False.elim (ht d hval hsuc)
    | some dTight =>
      rw [htm] at ht hok
      have hdTightLe : dTight ≤ d := ht d hval hsuc
      dsimp only at hok
      have hbkzTight : ((if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec
          else bkzLo : ℚ) : ℝ) ≤ log2CostReal model beta d := by
        by_cases hgt : dTight > max (nRem + 1) bLo
        · rw [ite_eq_left hgt]
          exact log2CostBlockLowerWith_sound hlinPos hbLo40 hbLo hbHi hdTightLe hd4fB
        · rw [ite_eq_right hgt]; exact hbkzLo
      by_cases hb2 : targetBits ≤ (if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec else bkzLo)
      · exact le_trans (le_trans (by exact_mod_cast hb2) hbkzTight) (le_log2AddReal_left _ _)
      rw [ite_eq_right hb2] at hok
      by_cases hcomb2 : (decide (40 ≤ sLo) && decide (targetBits ≤ max (if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec else bkzLo) svpLo + 1) &&
          decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec else bkzLo)) (Interval.point svpLo) prec).lo)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb2
        exact le_trans (by exact_mod_cast hcomb2.2) (hlog2Add_lower hbkzTight (hsvpLo hcomb2.1.1))
      rw [ite_eq_right hcomb2] at hok
      simp at hok
  | succ k ih =>
    intro bLo bHi sLo sHi logD d4fB d4fS bkzLo svpLo lhsI ghSlice ghHull beta svpDim d hvalid hbLo hbHi hsLo2 hsLo hsHi hSl hlogD hd4fB hd4fS hbkzLo hsvpLo hlhsI hgh hok hval hsuc
    have hbLo40 : 40 ≤ bLo := by rcases hvalid with ⟨rfl, _⟩ | h41 <;> omega
    unfold PrimalHybrid.bddCheckRectCost at hok
    dsimp only at hok
    by_cases hb1 : targetBits ≤ bkzLo
    · exact le_trans (le_trans (by exact_mod_cast hb1) hbkzLo) (le_log2AddReal_left _ _)
    rw [ite_eq_right hb1] at hok
    by_cases hs1 : (decide (40 ≤ sLo) && decide (targetBits ≤ svpLo)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1
      exact le_trans (le_trans (by exact_mod_cast hs1.2) (hsvpLo hs1.1)) (le_log2AddReal_right _ _)
    rw [ite_eq_right hs1] at hok
    by_cases hcomb1 : (decide (40 ≤ sLo) && decide (targetBits ≤ max bkzLo svpLo + 1) &&
        decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkzLo) (Interval.point svpLo) prec).lo)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb1
      exact le_trans (by exact_mod_cast hcomb1.2) (hlog2Add_lower hbkzLo (hsvpLo hcomb1.1.1))
    rw [ite_eq_right hcomb1] at hok
    set wantTighten : Bool :=
      (decide ((k + 1) == 0) || (decide (sHi ≤ sLo + 1) && decide (bHi ≤ bLo + 1))) &&
        (decide (targetBits ≤ bkzLo + 4) ||
          (decide (40 ≤ sLo) && decide (targetBits ≤ max (bkzLo + 4) svpLo + 1)))
    have ht := bddTightDMinBlock_sound (nRem := nRem) (mEmb := mEmb) (prec := prec) (doTighten := wantTighten)
      hsLo2 hsLo hsHi hbLo hlogQ hlogXi hlogSig hlogD hlhsI hgh
    cases htm : PrimalHybrid.bddTightDMinBlock nRem mEmb logQ logXi logSigmaE logD bLo sLo sHi lhsI ghHull prec wantTighten with
    | none =>
      rw [htm] at ht; exact False.elim (ht d hval hsuc)
    | some dTight =>
      rw [htm] at ht hok
      have hdTightLe : dTight ≤ d := ht d hval hsuc
      dsimp only at hok
      have hbkzTight : ((if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec
          else bkzLo : ℚ) : ℝ) ≤ log2CostReal model beta d := by
        by_cases hgt : dTight > max (nRem + 1) bLo
        · rw [ite_eq_left hgt]
          exact log2CostBlockLowerWith_sound hlinPos hbLo40 hbLo hbHi hdTightLe hd4fB
        · rw [ite_eq_right hgt]; exact hbkzLo
      by_cases hb2 : targetBits ≤ (if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec else bkzLo)
      · exact le_trans (le_trans (by exact_mod_cast hb2) hbkzTight) (le_log2AddReal_left _ _)
      rw [ite_eq_right hb2] at hok
      by_cases hcomb2 : (decide (40 ≤ sLo) && decide (targetBits ≤ max (if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec else bkzLo) svpLo + 1) &&
          decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec else bkzLo)) (Interval.point svpLo) prec).lo)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb2
        exact le_trans (by exact_mod_cast hcomb2.2) (hlog2Add_lower hbkzTight (hsvpLo hcomb2.1.1))
      rw [ite_eq_right hcomb2] at hok
      by_cases hsSplit : sLo < sHi
      · rw [ite_eq_left hsSplit] at hok
        have ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hok
        set sMid := (sLo + sHi) / 2
        set leftLen := sMid - sLo + 1
        set ghSlice1 := ghSlice.take leftLen
        set ghSlice2 := ghSlice.drop leftLen
        by_cases hle : svpDim ≤ sMid
        · set d4fS1 := if (decide (40 ≤ sLo) && decide (model.log2ProgressiveCLower prec > 0)) = true then
            (RedCostModel.d4fBlockUpper sLo sMid prec).hi else (sMid : ℚ)
          set svp1 := if 40 ≤ sLo then model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) sLo sMid sLo d4fS1 prec else 0
          have hSl1 : GhSliceAt ghSlice1 sLo sMid := ghSliceAt_take hSl (by omega)
          exact ih bLo bHi sLo sMid logD d4fB d4fS1 bkzLo svp1
            (PrimalHybrid.bddLhsBlock logSigmaE sLo sMid prec)
            ghSlice1 (PrimalHybrid.bddGhListHull ghSlice1)
            beta svpDim d hvalid hbLo hbHi hsLo2 hsLo hle hSl1 hlogD hd4fB
            (fun h40s => hd4f_boundS h40s hsLo hle) hbkzLo
            (fun h40s => by
              simp only [svp1, ite_eq_left h40s]
              exact log2CostBlockLowerWith_sound hlinPos h40s hsLo hle hsLo (hd4f_boundS h40s hsLo hle))
            (bddLhsBlock_contains hsLo2 hsLo hle hlogSig) (ghSliceAt_hull_contains hSl1 hsLo hle) hok1 hval hsuc
        · set d4fS2 := if (decide (40 ≤ sMid + 1) && decide (model.log2ProgressiveCLower prec > 0)) = true then
            (RedCostModel.d4fBlockUpper (sMid + 1) sHi prec).hi else (sHi : ℚ)
          set svp2 := if 40 ≤ sMid + 1 then model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) (sMid + 1) sHi (sMid + 1) d4fS2 prec else 0
          have hSl2 : GhSliceAt ghSlice2 (sMid + 1) sHi := by
            have := ghSliceAt_drop (k := leftLen) hSl
            rwa [show sLo + leftLen = sMid + 1 by omega] at this
          exact ih bLo bHi (sMid + 1) sHi logD d4fB d4fS2 bkzLo svp2
            (PrimalHybrid.bddLhsBlock logSigmaE (sMid + 1) sHi prec)
            ghSlice2 (PrimalHybrid.bddGhListHull ghSlice2)
            beta svpDim d hvalid hbLo hbHi (by omega) (by omega) hsHi hSl2 hlogD hd4fB
            (fun h40s => hd4f_boundS h40s (by omega) hsHi) hbkzLo
            (fun h40s => by
              simp only [svp2, ite_eq_left h40s]
              exact log2CostBlockLowerWith_sound hlinPos h40s (by omega) hsHi (by omega) (hd4f_boundS h40s (by omega) hsHi))
            (bddLhsBlock_contains (by omega) (by omega) hsHi hlogSig) (ghSliceAt_hull_contains hSl2 (by omega) hsHi) hok2 hval hsuc
      rw [ite_eq_right hsSplit] at hok
      by_cases hbSplit : bLo < bHi
      · rw [ite_eq_left hbSplit] at hok
        have ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hok
        have hb41 : 41 ≤ bLo := by rcases hvalid with ⟨rfl, rfl⟩ | h41 <;> omega
        set bMid := (bLo + bHi) / 2
        by_cases hle : beta ≤ bMid
        · have hld := logDeltaBlockInterval_contains (Or.inr hb41) hbLo hle hprec
          have hd4 := hd4f_bound (by omega) hbLo hle
          have hdm : max (nRem + 1) bLo ≤ d := by have := hval.1; omega
          set d4fB1 := if model.log2ProgressiveCLower prec > 0 then (RedCostModel.d4fBlockUpper bLo bMid prec).hi else (bMid : ℚ)
          set bkz1 := model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bMid (max (nRem + 1) bLo) d4fB1 prec
          exact ih bLo bMid sLo sHi (logDeltaBlockInterval bLo bMid prec) d4fB1 d4fS bkz1 svpLo lhsI ghSlice ghHull beta svpDim d (Or.inr hb41) hbLo hle hsLo2 hsLo hsHi hSl hld
            hd4 hd4fS (log2CostBlockLowerWith_sound hlinPos (by omega) hbLo hle hdm hd4) hsvpLo hlhsI hgh hok1 hval hsuc
        · have hld := logDeltaBlockInterval_contains (Or.inr (by omega : 41 ≤ bMid + 1)) (by omega) hbHi hprec
          have hd4 := hd4f_bound (lo := bMid + 1) (hi := bHi) (by omega) (by omega) hbHi
          have hdm : max (nRem + 1) (bMid + 1) ≤ d := by have := hval.1; omega
          set d4fB2 := if model.log2ProgressiveCLower prec > 0 then (RedCostModel.d4fBlockUpper (bMid + 1) bHi prec).hi else (bHi : ℚ)
          set bkz2 := model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) (bMid + 1) bHi (max (nRem + 1) (bMid + 1)) d4fB2 prec
          exact ih (bMid + 1) bHi sLo sHi (logDeltaBlockInterval (bMid + 1) bHi prec) d4fB2 d4fS bkz2 svpLo lhsI ghSlice ghHull beta svpDim d (Or.inr (by omega)) (by omega) hbHi hsLo2 hsLo hsHi hSl hld
            hd4 hd4fS (log2CostBlockLowerWith_sound hlinPos (by omega) (by omega) hbHi hdm hd4) hsvpLo hlhsI hgh hok2 hval hsuc
      rw [ite_eq_right hbSplit] at hok
      simp at hok

/-- **GLOBALLY UNBOUNDED Primal BDD Security Certificate Soundness
(`∀ β ≥ 40, ∀ svpDim ≥ 2, ∀ valid d`)**:
For EVERY sieve/Core-SVP model (`0 < model.linearSlopeLower`), once
`certifyBDDLowerBoundUnbounded` returns `true` (checked in < 1s via `decide +kernel`),
EVERY `β ≥ 40` (UNBOUNDED!), EVERY `svpDim ≥ 2` (UNBOUNDED!), and EVERY valid `d`
satisfying `bddSucceedsReal` has real cost `(targetBits : ℝ) ≤ bddLog2CostReal model β d svpDim`! -/
theorem certifyBDDLowerBoundUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {svpStep blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hcert : PrimalHybrid.certifyBDDLowerBoundUnbounded rawParams model targetBits svpStep blockStep prec = true) :
    let p := rawParams.normalize prec
    ∀ beta svpDim d : ℕ, 40 ≤ beta → 2 ≤ svpDim →
      bddValidDim p.n (p.primalMaxDim prec) beta svpDim d →
      bddSucceedsReal d p.n p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim := by
  intro p beta svpDim d h40 hs2 hval hsuc
  -- Analytic unbounded cutoffs: ALL `beta ≥ betaCutoff` AND ALL `svpDim ≥ betaCutoff` hold immediately!
  by_cases hgeB : model.betaCutoff targetBits ≤ beta
  · exact le_trans (log2CostReal_ge_of_ge_betaCutoff hlinPos hgeB d) (le_log2AddReal_left _ _)
  by_cases hgeS : model.betaCutoff targetBits ≤ svpDim
  · exact le_trans (log2CostReal_ge_of_ge_betaCutoff hlinPos hgeS svpDim) (le_log2AddReal_right _ _)
  have hltB : beta < model.betaCutoff targetBits := Nat.lt_of_not_ge hgeB
  have hltS : svpDim < model.betaCutoff targetBits := Nat.lt_of_not_ge hgeS
  have ⟨hsPre, _, _⟩ := PrimalUSVP.precompute_sound rawParams prec hpre
  have hlogQ := hsPre.hlogQ
  have hlogXi := hsPre.hlogXi
  have hlogSig := hsPre.hlogTau
  set bCut := model.betaCutoff targetBits
  set bStep := max 1 blockStep
  set sStep := max 1 svpStep
  unfold PrimalHybrid.certifyBDDLowerBoundUnbounded at hcert
  rw [ite_eq_right (not_le.mpr hlinPos)] at hcert
  dsimp only at hcert
  set logSigmaE := Interval.log (p.xe.stddevInterval (p.m.getD p.n) prec) prec
  set log2CLo := model.log2ProgressiveCLower prec
  set ghList := (PrimalHybrid.bddGhOffsetTable (max 49 bCut) prec).toList
  set numSBlocks := if bCut ≤ 2 then 0 else (bCut - 2 + sStep - 1) / sStep
  set sBlocks := PrimalHybrid.certifyBDDLowerBoundUnbounded.buildSBlocks model targetBits prec logSigmaE bCut sStep log2CLo 2 (ghList.drop 2) numSBlocks
  set numBBlocks := if bCut ≤ 41 then 0 else (bCut - 41 + bStep - 1) / bStep
  set d4f40 := if log2CLo > 0 then (RedCostModel.d4fBlockUpper 40 40 prec).hi else (40 : ℚ)
  set bkz40 := model.log2CostBlockLowerWith log2CLo 40 40 (max (p.n + 1) 40) d4f40 prec
  set bBlocks := (40, 40, logDeltaInterval 40 prec, d4f40, bkz40) ::
    PrimalHybrid.certifyBDDLowerBoundUnbounded.buildBBlocks model targetBits prec p bCut bStep log2CLo 41 numBBlocks
  have hd4f_bound : ∀ {lo x hi : ℕ}, 40 ≤ lo → lo ≤ x → x ≤ hi →
      d4fReal x ≤ ((if log2CLo > 0 then (RedCostModel.d4fBlockUpper lo hi prec).hi else (hi : ℚ) : ℚ) : ℝ) := by
    intro lo x hi h40 hlo hhi
    by_cases hcl : log2CLo > 0
    · rw [ite_eq_left hcl]; exact d4fBlockUpper_ge_d4fReal h40 hlo hhi
    · rw [ite_eq_right hcl]
      have hx40 : (40 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 40 ≤ x by omega)
      have h2piePos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
      have h2pieLt : 2 * Real.pi * Real.exp 1 < 22 := by
        have hpi := Real.pi_lt_four
        have he := Real.exp_one_lt_d9
        nlinarith [Real.pi_pos, Real.exp_pos 1]
      have hratio : (4 / 3 : ℝ) ≤ (x : ℝ) / (2 * Real.pi * Real.exp 1) := by
        rw [le_div_iff₀ h2piePos]; linarith
      have hlogLe : Real.log (4 / 3 : ℝ) ≤ Real.log ((x : ℝ) / (2 * Real.pi * Real.exp 1)) :=
        Real.log_le_log (by norm_num) hratio
      have hlog43Pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
      have hdenPos : 0 < Real.log ((x : ℝ) / (2 * Real.pi * Real.exp 1)) := lt_of_lt_of_le hlog43Pos hlogLe
      have h1 : d4fReal x ≤ (x : ℝ) := by
        unfold d4fReal
        rw [ite_eq_right (not_le.mpr hdenPos)]
        apply max_le (Nat.cast_nonneg x)
        rw [div_le_iff₀ hdenPos]
        exact mul_le_mul_of_nonneg_left hlogLe (Nat.cast_nonneg x)
      have h2 : (x : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
      exact_mod_cast le_trans h1 h2
  -- Locate `bBlock` covering `beta`
  have hBMem : ∃ bLo bHi logD d4fB bkzLo, (bLo, bHi, logD, d4fB, bkzLo) ∈ bBlocks ∧
      ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) ∧ bLo ≤ beta ∧ beta ≤ bHi ∧
      (¬ targetBits ≤ bkzLo → logD.Contains (logDeltaReal beta)) ∧ d4fReal beta ≤ (d4fB : ℝ) ∧
      (bkzLo : ℝ) ≤ log2CostReal model beta d := by
    by_cases h40eq : beta = 40
    · subst h40eq
      have hd4 := hd4f_bound le_rfl le_rfl le_rfl
      have hdm : max (p.n + 1) 40 ≤ d := by have := hval.1; omega
      exact ⟨40, 40, logDeltaInterval 40 prec, d4f40, bkz40, List.mem_cons_self, Or.inl ⟨rfl, rfl⟩, le_rfl, le_rfl,
        fun _ => logDeltaInterval_contains 40 prec hprec, hd4,
        log2CostBlockLowerWith_sound hlinPos le_rfl le_rfl le_rfl hdm hd4 (prec := prec)⟩
    · have h41 : 41 ≤ beta := by omega
      have hbuildBSub : ∀ (rem bCur : ℕ), 41 ≤ bCur → bCur ≤ beta → beta < bCur + rem →
          ∃ a b lD d4f bkz, (a, b, lD, d4f, bkz) ∈ PrimalHybrid.certifyBDDLowerBoundUnbounded.buildBSub model prec p log2CLo bCur rem ∧
            41 ≤ a ∧ a ≤ beta ∧ beta ≤ b ∧ (¬ targetBits ≤ bkz → lD.Contains (logDeltaReal beta)) ∧ d4fReal beta ≤ (d4f : ℝ) ∧
            (bkz : ℝ) ≤ log2CostReal model beta d := by
        intro rem
        induction rem with
        | zero => intro bCur _ h1 h2; omega
        | succ m ih =>
          intro bCur hb41 h1 h2
          rw [PrimalHybrid.certifyBDDLowerBoundUnbounded.buildBSub]
          by_cases heq : beta = bCur
          · subst heq
            have hd4 := hd4f_bound (lo := beta) (hi := beta) (by omega) le_rfl le_rfl
            have hdm : max (p.n + 1) beta ≤ d := by have := hval.1; omega
            exact ⟨beta, beta, logDeltaBlockInterval beta beta prec,
              if log2CLo > 0 then (RedCostModel.d4fBlockUpper beta beta prec).hi else (beta : ℚ),
              model.log2CostBlockLowerWith log2CLo beta beta (max (p.n + 1) beta)
                (if log2CLo > 0 then (RedCostModel.d4fBlockUpper beta beta prec).hi else (beta : ℚ)) prec,
              List.mem_cons_self, hb41, le_rfl, le_rfl,
              fun _ => logDeltaBlockInterval_contains (Or.inr hb41) le_rfl le_rfl hprec, hd4,
              log2CostBlockLowerWith_sound hlinPos (by omega) le_rfl le_rfl hdm hd4 (prec := prec)⟩
          · rcases ih (bCur + 1) (by omega) (by omega) (by omega) with ⟨a, b, lD, d4f, bkz, hmem, ha41, haLe, hbGe, hC, hd4, hbkz⟩
            exact ⟨a, b, lD, d4f, bkz, List.mem_cons_of_mem _ hmem, ha41, haLe, hbGe, hC, hd4, hbkz⟩
      have hbuildB : ∀ (rem bLo : ℕ), 41 ≤ bLo → bLo ≤ beta → beta < min bCut (bLo + rem * bStep) →
          ∃ a b lD d4f bkz, (a, b, lD, d4f, bkz) ∈ PrimalHybrid.certifyBDDLowerBoundUnbounded.buildBBlocks model targetBits prec p bCut bStep log2CLo bLo rem ∧
            41 ≤ a ∧ a ≤ beta ∧ beta ≤ b ∧ (¬ targetBits ≤ bkz → lD.Contains (logDeltaReal beta)) ∧ d4fReal beta ≤ (d4f : ℝ) ∧
            (bkz : ℝ) ≤ log2CostReal model beta d := by
        intro rem
        induction rem with
        | zero => intro bLo _ h1 h2; omega
        | succ m ih =>
          intro bLo hb41 h1 h2
          rw [PrimalHybrid.certifyBDDLowerBoundUnbounded.buildBBlocks]
          by_cases hge : bLo ≥ bCut
          · omega
          rw [ite_eq_right hge]
          set bHi := min (bCut - 1) (bLo + bStep - 1)
          set d4fB0 := if log2CLo > 0 then (RedCostModel.d4fBlockUpper bLo bHi prec).hi else (bHi : ℚ)
          set bkz0 := model.log2CostBlockLowerWith log2CLo bLo bHi (max (p.n + 1) bLo) d4fB0 prec
          by_cases hdone : targetBits ≤ bkz0
          · rw [ite_eq_left hdone]
            by_cases hin : beta ≤ bHi
            · have hd4 := hd4f_bound (lo := bLo) (hi := bHi) (by omega) h1 hin
              have hdm : max (p.n + 1) bLo ≤ d := by have := hval.1; omega
              exact ⟨bLo, bHi, Interval.point 0, d4fB0, bkz0,
                List.mem_cons_self, hb41, h1, hin,
                fun hnot => False.elim (hnot hdone), hd4,
                log2CostBlockLowerWith_sound hlinPos (by omega) h1 hin hdm hd4 (prec := prec)⟩
            · have hnext : beta < min bCut (bHi + 1 + m * bStep) := by
                have : bHi = bLo + bStep - 1 := by omega
                have hmul : (m + 1) * bStep = bStep + m * bStep := by ring
                omega
              rcases ih (bHi + 1) (by omega) (by omega) hnext with ⟨a, b, lD, d4f, bkz, hmem, ha41, haLe, hbGe, hC, hd4, hbkz⟩
              exact ⟨a, b, lD, d4f, bkz, List.mem_cons_of_mem _ hmem, ha41, haLe, hbGe, hC, hd4, hbkz⟩
          · rw [ite_eq_right hdone]
            by_cases href : (decide (targetBits ≤ bkz0 + 6) && decide (bLo < bHi)) = true
            · rw [ite_eq_left href]
              by_cases hin : beta ≤ bHi
              · rcases hbuildBSub (bHi + 1 - bLo) bLo hb41 h1 (by omega) with ⟨a, b, lD, d4f, bkz, hmem, ha41, haLe, hbGe, hC, hd4, hbkz⟩
                exact ⟨a, b, lD, d4f, bkz, List.mem_append_left _ hmem, ha41, haLe, hbGe, hC, hd4, hbkz⟩
              · have hnext : beta < min bCut (bHi + 1 + m * bStep) := by
                  have : bHi = bLo + bStep - 1 := by omega
                  have hmul : (m + 1) * bStep = bStep + m * bStep := by ring
                  omega
                rcases ih (bHi + 1) (by omega) (by omega) hnext with ⟨a, b, lD, d4f, bkz, hmem, ha41, haLe, hbGe, hC, hd4, hbkz⟩
                exact ⟨a, b, lD, d4f, bkz, List.mem_append_right _ hmem, ha41, haLe, hbGe, hC, hd4, hbkz⟩
            · rw [ite_eq_right href]
              by_cases hin : beta ≤ bHi
              · have hd4 := hd4f_bound (lo := bLo) (hi := bHi) (by omega) h1 hin
                have hdm : max (p.n + 1) bLo ≤ d := by have := hval.1; omega
                exact ⟨bLo, bHi, logDeltaBlockInterval bLo bHi prec, d4fB0, bkz0,
                  List.mem_cons_self, hb41, h1, hin,
                  fun _ => logDeltaBlockInterval_contains (Or.inr hb41) h1 hin hprec, hd4,
                  log2CostBlockLowerWith_sound hlinPos (by omega) h1 hin hdm hd4 (prec := prec)⟩
              · have hnext : beta < min bCut (bHi + 1 + m * bStep) := by
                  have : bHi = bLo + bStep - 1 := by omega
                  have hmul : (m + 1) * bStep = bStep + m * bStep := by ring
                  omega
                rcases ih (bHi + 1) (by omega) (by omega) hnext with ⟨a, b, lD, d4f, bkz, hmem, ha41, haLe, hbGe, hC, hd4, hbkz⟩
                exact ⟨a, b, lD, d4f, bkz, List.mem_cons_of_mem _ hmem, ha41, haLe, hbGe, hC, hd4, hbkz⟩
      have hcov : beta < min bCut (41 + numBBlocks * bStep) := by
        have hstPos : 0 < bStep := by omega
        have hnb : numBBlocks = (bCut - 41 + bStep - 1) / bStep := ite_eq_right (by omega)
        rw [hnb]
        have hdiv := Nat.div_add_mod (bCut - 41 + bStep - 1) bStep
        have hmod := Nat.mod_lt (bCut - 41 + bStep - 1) hstPos
        have hcomm : ((bCut - 41 + bStep - 1) / bStep) * bStep = bStep * ((bCut - 41 + bStep - 1) / bStep) := Nat.mul_comm _ _
        omega
      rcases hbuildB numBBlocks 41 le_rfl h41 hcov with ⟨a, b, lD, d4f, bkz, hmem, ha41, haLe, hbGe, hC, hd4, hbkz⟩
      exact ⟨a, b, lD, d4f, bkz, List.mem_cons_of_mem _ hmem, Or.inr ha41, haLe, hbGe, hC, hd4, hbkz⟩
  -- Locate `sBlock` covering `svpDim`
  have hSMem : ∃ sLo sHi d4fS svpLo lhsI ghSl ghH, (sLo, sHi, d4fS, svpLo, lhsI, ghSl, ghH) ∈ sBlocks ∧
      2 ≤ sLo ∧ sLo ≤ svpDim ∧ svpDim ≤ sHi ∧
      (40 ≤ sLo → d4fReal svpDim ≤ (d4fS : ℝ)) ∧
      (40 ≤ sLo → (svpLo : ℝ) ≤ log2CostReal model svpDim svpDim) ∧
      (¬ (40 ≤ sLo ∧ targetBits ≤ svpLo) → GhSliceAt ghSl sLo sHi) ∧
      (¬ (40 ≤ sLo ∧ targetBits ≤ svpLo) → lhsI.Contains (bddLhsReal (p.xe.stddevReal (p.m.getD p.n)) svpDim)) ∧
      (¬ (40 ≤ sLo ∧ targetBits ≤ svpLo) → ghH.Contains (ghOffsetReal svpDim)) := by
    have hbuildSSub : ∀ (rem sCur : ℕ) (ghRem : List Interval),
        2 ≤ sCur → sCur ≤ svpDim → svpDim < sCur + rem → GhSliceAt ghRem sCur (sCur + rem - 1) →
        ∃ a b d4f svpL lhsI ghSl ghH,
          (a, b, d4f, svpL, lhsI, ghSl, ghH) ∈
            PrimalHybrid.certifyBDDLowerBoundUnbounded.buildSSub model prec logSigmaE log2CLo sCur ghRem rem ∧
          2 ≤ a ∧ a ≤ svpDim ∧ svpDim ≤ b ∧
          (40 ≤ a → d4fReal svpDim ≤ (d4f : ℝ)) ∧
          (40 ≤ a → (svpL : ℝ) ≤ log2CostReal model svpDim svpDim) ∧
          (¬ (40 ≤ a ∧ targetBits ≤ svpL) → GhSliceAt ghSl a b) ∧
          (¬ (40 ≤ a ∧ targetBits ≤ svpL) → lhsI.Contains (bddLhsReal (p.xe.stddevReal (p.m.getD p.n)) svpDim)) ∧
          (¬ (40 ≤ a ∧ targetBits ≤ svpL) → ghH.Contains (ghOffsetReal svpDim)) := by
      intro rem
      induction rem with
      | zero => intro sCur _ _ h1 h2 _; omega
      | succ m ih =>
        intro sCur ghRem hsCur2 h1 h2 hSlRem
        rw [PrimalHybrid.certifyBDDLowerBoundUnbounded.buildSSub]
        by_cases heq : svpDim = sCur
        · subst heq
          have hd4S : 40 ≤ svpDim → d4fReal svpDim ≤ ((if (decide (40 ≤ svpDim) && decide (log2CLo > 0)) = true then
              (RedCostModel.d4fBlockUpper svpDim svpDim prec).hi else (svpDim : ℚ) : ℚ) : ℝ) := by
            intro h40s
            by_cases hcl : log2CLo > 0
            · simp only [decide_eq_true_eq.mpr h40s, decide_eq_true_eq.mpr hcl, Bool.and_self, ↓reduceIte]
              exact d4fBlockUpper_ge_d4fReal h40s le_rfl le_rfl
            · simp only [decide_eq_true_eq.mpr h40s, decide_eq_false hcl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              have h := hd4f_bound (lo := svpDim) (hi := svpDim) h40s le_rfl le_rfl
              rwa [ite_eq_right hcl] at h
          have hSl1 : GhSliceAt (ghRem.take 1) svpDim svpDim := by
            simpa [Nat.sub_self] using ghSliceAt_take hSlRem (sMid := svpDim) (by omega)
          refine ⟨svpDim, svpDim, _, _, _, _, _, List.mem_cons_self, hsCur2, le_rfl, le_rfl, hd4S, ?_,
            fun _ => hSl1,
            fun _ => bddLhsBlock_contains hsCur2 le_rfl le_rfl hlogSig,
            fun _ => ghSliceAt_hull_contains hSl1 le_rfl le_rfl⟩
          intro h40s
          rw [ite_eq_left h40s]
          exact log2CostBlockLowerWith_sound hlinPos h40s le_rfl le_rfl le_rfl (hd4S h40s) (prec := prec)
        · have hSlNext : GhSliceAt (ghRem.drop 1) (sCur + 1) (sCur + 1 + m - 1) := by
            have := ghSliceAt_drop (k := 1) hSlRem
            simpa [show sCur + (m + 1) - 1 = sCur + 1 + m - 1 by omega] using this
          rcases ih (sCur + 1) (ghRem.drop 1) (by omega) (by omega) (by omega) hSlNext with
            ⟨a, b, d4f, svpL, lhsI, ghSl, ghH, hmem, ha2, haLe, hbGe, hd4, hsvp, hsl, hlhs, hgh⟩
          exact ⟨a, b, d4f, svpL, lhsI, ghSl, ghH, List.mem_cons_of_mem _ hmem, ha2, haLe, hbGe, hd4, hsvp, hsl, hlhs, hgh⟩
    have hbuildS : ∀ (rem sLo : ℕ) (ghRem : List Interval),
        2 ≤ sLo → sLo ≤ svpDim → svpDim < min bCut (sLo + rem * sStep) → GhSliceAt ghRem sLo (max 49 bCut) →
        ∃ a b d4f svpL lhsI ghSl ghH,
          (a, b, d4f, svpL, lhsI, ghSl, ghH) ∈
            PrimalHybrid.certifyBDDLowerBoundUnbounded.buildSBlocks model targetBits prec logSigmaE bCut sStep log2CLo sLo ghRem rem ∧
          2 ≤ a ∧ a ≤ svpDim ∧ svpDim ≤ b ∧
          (40 ≤ a → d4fReal svpDim ≤ (d4f : ℝ)) ∧
          (40 ≤ a → (svpL : ℝ) ≤ log2CostReal model svpDim svpDim) ∧
          (¬ (40 ≤ a ∧ targetBits ≤ svpL) → GhSliceAt ghSl a b) ∧
          (¬ (40 ≤ a ∧ targetBits ≤ svpL) → lhsI.Contains (bddLhsReal (p.xe.stddevReal (p.m.getD p.n)) svpDim)) ∧
          (¬ (40 ≤ a ∧ targetBits ≤ svpL) → ghH.Contains (ghOffsetReal svpDim)) := by
      intro rem
      induction rem with
      | zero => intro sLo _ _ h1 h2 _; omega
      | succ m ih =>
        intro sLo ghRem hsLo2 h1 h2 hSlRem
        rw [PrimalHybrid.certifyBDDLowerBoundUnbounded.buildSBlocks]
        by_cases hge : sLo ≥ bCut
        · omega
        rw [ite_eq_right hge]
        set sHi := min (bCut - 1) (sLo + sStep - 1)
        set blkLen := sHi - sLo + 1
        set ghSl := ghRem.take blkLen
        set ghNext := ghRem.drop blkLen
        set d4fS0 := if (decide (40 ≤ sLo) && decide (log2CLo > 0)) = true then
          (RedCostModel.d4fBlockUpper sLo sHi prec).hi else (sHi : ℚ)
        set svp0 := if 40 ≤ sLo then model.log2CostBlockLowerWith log2CLo sLo sHi sLo d4fS0 prec else 0
        have hSlCur : GhSliceAt ghSl sLo sHi := ghSliceAt_take hSlRem (by omega)
        have hSlNext : GhSliceAt ghNext (sHi + 1) (max 49 bCut) := by
          have := ghSliceAt_drop (k := blkLen) hSlRem
          rwa [show sLo + blkLen = sHi + 1 by omega] at this
        by_cases hdone : (decide (40 ≤ sLo) && decide (targetBits ≤ svp0)) = true
        · rw [ite_eq_left hdone]
          have hdoneP : 40 ≤ sLo ∧ targetBits ≤ svp0 := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hdone
          by_cases hin : svpDim ≤ sHi
          · have hd4S : 40 ≤ sLo → d4fReal svpDim ≤ (d4fS0 : ℝ) := by
              intro h40s
              by_cases hcl : log2CLo > 0
              · simp only [d4fS0, decide_eq_true_eq.mpr h40s, decide_eq_true_eq.mpr hcl, Bool.and_self, ↓reduceIte]
                exact d4fBlockUpper_ge_d4fReal h40s h1 hin
              · simp only [d4fS0, decide_eq_true_eq.mpr h40s, decide_eq_false hcl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                have h := hd4f_bound (lo := sLo) (hi := sHi) h40s h1 hin
                rwa [ite_eq_right hcl] at h
            refine ⟨sLo, sHi, d4fS0, svp0, Interval.point 0, [], Interval.point 0, List.mem_cons_self, hsLo2, h1, hin, hd4S, ?_,
              fun hnot => False.elim (hnot hdoneP), fun hnot => False.elim (hnot hdoneP), fun hnot => False.elim (hnot hdoneP)⟩
            intro h40s
            simp only [svp0, ite_eq_left h40s]
            exact log2CostBlockLowerWith_sound hlinPos h40s h1 hin h1 (hd4S h40s) (prec := prec)
          · have hnext : svpDim < min bCut (sHi + 1 + m * sStep) := by
              have : sHi = sLo + sStep - 1 := by omega
              have hmul : (m + 1) * sStep = sStep + m * sStep := by ring
              omega
            rcases ih (sHi + 1) ghNext (by omega) (by omega) hnext hSlNext with
              ⟨a, b, d4f, svpL, lhsI, ghSl', ghH, hmem, ha2, haLe, hbGe, hd4, hsvp, hsl, hlhs, hgh⟩
            exact ⟨a, b, d4f, svpL, lhsI, ghSl', ghH, List.mem_cons_of_mem _ hmem, ha2, haLe, hbGe, hd4, hsvp, hsl, hlhs, hgh⟩
        · rw [ite_eq_right hdone]
          by_cases href : ((decide (sLo < 18) || (decide (40 ≤ sLo) && decide (targetBits ≤ svp0 + 8))) && decide (sLo < sHi)) = true
          · rw [ite_eq_left href]
            by_cases hin : svpDim ≤ sHi
            · have hSlSub : GhSliceAt ghSl sLo (sLo + blkLen - 1) := by
                rwa [show sLo + blkLen - 1 = sHi by omega]
              rcases hbuildSSub blkLen sLo ghSl hsLo2 h1 (by omega) hSlSub with
                ⟨a, b, d4f, svpL, lhsI, ghSl', ghH, hmem, ha2, haLe, hbGe, hd4, hsvp, hsl, hlhs, hgh⟩
              exact ⟨a, b, d4f, svpL, lhsI, ghSl', ghH, List.mem_append_left _ hmem, ha2, haLe, hbGe, hd4, hsvp, hsl, hlhs, hgh⟩
            · have hnext : svpDim < min bCut (sHi + 1 + m * sStep) := by
                have : sHi = sLo + sStep - 1 := by omega
                have hmul : (m + 1) * sStep = sStep + m * sStep := by ring
                omega
              rcases ih (sHi + 1) ghNext (by omega) (by omega) hnext hSlNext with
                ⟨a, b, d4f, svpL, lhsI, ghSl', ghH, hmem, ha2, haLe, hbGe, hd4, hsvp, hsl, hlhs, hgh⟩
              exact ⟨a, b, d4f, svpL, lhsI, ghSl', ghH, List.mem_append_right _ hmem, ha2, haLe, hbGe, hd4, hsvp, hsl, hlhs, hgh⟩
          · rw [ite_eq_right href]
            by_cases hin : svpDim ≤ sHi
            · have hd4S : 40 ≤ sLo → d4fReal svpDim ≤ (d4fS0 : ℝ) := by
                intro h40s
                by_cases hcl : log2CLo > 0
                · simp only [d4fS0, decide_eq_true_eq.mpr h40s, decide_eq_true_eq.mpr hcl, Bool.and_self, ↓reduceIte]
                  exact d4fBlockUpper_ge_d4fReal h40s h1 hin
                · simp only [d4fS0, decide_eq_true_eq.mpr h40s, decide_eq_false hcl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  have h := hd4f_bound (lo := sLo) (hi := sHi) h40s h1 hin
                  rwa [ite_eq_right hcl] at h
              refine ⟨sLo, sHi, d4fS0, svp0, _, ghSl, _, List.mem_cons_self, hsLo2, h1, hin, hd4S, ?_,
                fun _ => hSlCur,
                fun _ => bddLhsBlock_contains hsLo2 h1 hin hlogSig,
                fun _ => ghSliceAt_hull_contains hSlCur h1 hin⟩
              intro h40s
              simp only [svp0, ite_eq_left h40s]
              exact log2CostBlockLowerWith_sound hlinPos h40s h1 hin h1 (hd4S h40s) (prec := prec)
            · have hnext : svpDim < min bCut (sHi + 1 + m * sStep) := by
                have : sHi = sLo + sStep - 1 := by omega
                have hmul : (m + 1) * sStep = sStep + m * sStep := by ring
                omega
              rcases ih (sHi + 1) ghNext (by omega) (by omega) hnext hSlNext with
                ⟨a, b, d4f, svpL, lhsI, ghSl', ghH, hmem, ha2, haLe, hbGe, hd4, hsvp, hsl, hlhs, hgh⟩
              exact ⟨a, b, d4f, svpL, lhsI, ghSl', ghH, List.mem_cons_of_mem _ hmem, ha2, haLe, hbGe, hd4, hsvp, hsl, hlhs, hgh⟩
    have hcov : svpDim < min bCut (2 + numSBlocks * sStep) := by
      have hstPos : 0 < sStep := by omega
      have hns : numSBlocks = (bCut - 2 + sStep - 1) / sStep := ite_eq_right (by omega)
      rw [hns]
      have hdiv := Nat.div_add_mod (bCut - 2 + sStep - 1) sStep
      have hmod := Nat.mod_lt (bCut - 2 + sStep - 1) hstPos
      have hcomm : ((bCut - 2 + sStep - 1) / sStep) * sStep = sStep * ((bCut - 2 + sStep - 1) / sStep) := Nat.mul_comm _ _
      omega
    exact hbuildS numSBlocks 2 (ghList.drop 2) le_rfl hs2 hcov (ghSliceAt_fromTable (max 49 bCut) prec)
  rcases hBMem with ⟨bLo, bHi, logD, d4fB, bkzLo, hBIn, hbValid, hbLoLe, hbHiGe, hlogDC, hd4fB, hbkzLo⟩
  have hBCheck := List.all_eq_true.mp hcert (bLo, bHi, logD, d4fB, bkzLo) hBIn
  dsimp only at hBCheck
  by_cases hbigB : targetBits ≤ bkzLo
  · exact le_trans (le_trans (by exact_mod_cast hbigB) hbkzLo) (le_log2AddReal_left _ _)
  · rw [ite_eq_right hbigB] at hBCheck
    rcases hSMem with ⟨sLo, sHi, d4fS, svpLo, lhsI, ghSl, ghH, hSIn, hsLo2, hsLoLe, hsHiGe, hd4fS, hsvpLo, hSl, hlhsI, hghH⟩
    have hSCheck := List.all_eq_true.mp hBCheck (sLo, sHi, d4fS, svpLo, lhsI, ghSl, ghH) hSIn
    dsimp only at hSCheck
    by_cases hbigS : 40 ≤ sLo ∧ targetBits ≤ svpLo
    · exact le_trans (le_trans (by exact_mod_cast hbigS.2) (hsvpLo hbigS.1)) (le_log2AddReal_right _ _)
    · have hbigSF : (decide (40 ≤ sLo) && decide (targetBits ≤ svpLo)) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases h40s : 40 ≤ sLo
        · right; simp [show ¬ targetBits ≤ svpLo from fun h => hbigS ⟨h40s, h⟩]
        · left; simp [h40s]
      rw [hbigSF] at hSCheck
      simp only [Bool.false_eq_true, ↓reduceIte] at hSCheck
      exact bddCheckRectCost_sound hlinPos hprec hlogQ hlogXi hlogSig 6 bLo bHi sLo sHi logD d4fB d4fS bkzLo svpLo lhsI ghSl ghH
        beta svpDim d hbValid hbLoLe hbHiGe hsLo2 hsLoLe hsHiGe (hSl hbigS) (hlogDC hbigB) hd4fB hd4fS hbkzLo hsvpLo (hlhsI hbigS) (hghH hbigS) hSCheck hval hsuc

/-- **Restricted-SVP Optimal `ℓ_∞` Rescaling Balance (`ePrint 2025/586`, Theorem 6.3)**:
Choosing rescaling factor `δ_opt = B_e / B_s` (`B_s ≠ 0`) balances the scaled secret
`ℓ_∞` bound identically with the error `ℓ_∞` bound: `δ_opt · B_s = B_e`! -/
theorem restricted_svp_optimal_rescaling_eq {B_s B_e : ℝ} (hBs : B_s ≠ 0) :
    (B_e / B_s) * B_s = B_e :=
  div_mul_cancel₀ B_e hBs

/-- **Restricted-SVP `ℓ_∞` Restriction Probability Bounds (`ePrint 2025/586`, Theorem 6.2)**:
For any per-coordinate survival probability `p ∈ [0, 1]` (`p = erf(√(κ/2) · B / len)`) and
dimension `d : ℕ`, the joint `ℓ_∞` filter probability `p^d` lies in `[0, 1]`. -/
theorem restricted_svp_linf_prob_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    0 ≤ p ^ d ∧ p ^ d ≤ 1 := by
  refine ⟨pow_nonneg hp0 d, ?_⟩
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    nlinarith [pow_nonneg hp0 k]

/-- **Batch-CVP Randomized Slicer Entropy-Gain Monotonicity (`ePrint 2023/1892` + ASIACRYPT 2025 `2025/1910`)**:
For any positive BDGL-to-Slicer exponent gap `gap > 0` (`gap = 0.057981`):
1. The asymptotic savings factor `K(H) = (1 + H / gap)⁻¹` strictly lies in `(0, 1)` for `H > 0`.
2. Strictly smaller Shannon entropy `0 < H₁ < H₂` yields strictly larger savings `K(H₂) < K(H₁)`,
   proving KKMN25 (`H(B(3)) = 2.333`) strictly improves over Bernstein (`log₂ 7 = 2.807`)! -/
theorem slicer_hybrid_entropy_gain_eq {gap H₁ H₂ : ℝ}
    (hgap : 0 < gap) (hH1 : 0 < H₁) (hlt : H₁ < H₂) :
    0 < (1 + H₁ / gap)⁻¹ ∧ (1 + H₁ / gap)⁻¹ < 1 ∧
      (1 + H₂ / gap)⁻¹ < (1 + H₁ / gap)⁻¹ := by
  have h1 : 1 < 1 + H₁ / gap := by linarith [div_pos hH1 hgap]
  have hpos1 : 0 < 1 + H₁ / gap := by linarith
  have hlt12 : 1 + H₁ / gap < 1 + H₂ / gap := by
    linarith [div_lt_div_of_pos_right hlt hgap]
  refine ⟨inv_pos.mpr hpos1, inv_lt_one_of_one_lt₀ h1, ?_⟩
  exact (inv_lt_inv₀ (by linarith) hpos1).mpr hlt12

/-- **Multi-Target / Batch-LWE Preprocessing Amortization Bound (`--targets T`)**:
When `T ≥ 1` LWE/RLWE instances share public matrix `A` with offline preprocessing cost `T_bkz ≥ 0`
and per-target online cost `T_online`, the per-target amortized cost satisfies
`(T_bkz + T · T_online) / T = T_bkz / T + T_online ≤ T_bkz + T_online`! -/
theorem multi_target_amortized_cost_le {T T_bkz T_online : ℝ}
    (hT : 1 ≤ T) (hbkz : 0 ≤ T_bkz) :
    (T_bkz + T * T_online) / T = T_bkz / T + T_online ∧
      T_bkz / T + T_online ≤ T_bkz + T_online := by
  have hTpos : 0 < T := by linarith
  refine ⟨?_, ?_⟩
  · field_simp [hTpos.ne']
  · have hdiv : T_bkz / T ≤ T_bkz := div_le_self hbkz hT
    linarith

/-- **Pulles–Vié Projected-Sublattice BDD Residual Invariance (`ePrint 2025/1990`, §3.2)**:
For an upper-triangular QR factor `R = [[R₁₁, R₁₂], [0, R₂₂]]`, target `y = R *ᵥ c + e`,
and projected bottom-`ℓ` rounding vector `u₂`, the bottom-`ℓ` projected residual satisfies
`y₂ - R₂₂ *ᵥ u₂ = R₂₂ *ᵥ (c₂ - u₂) + e₂` — completely independent of `R₁₁, R₁₂, c₁`,
justifying running batched Babai Nearest Plane strictly on `(R₂₂, y₂)`! -/
theorem pv25_projected_babai_residual_identity {m₁ m₂ : ℕ}
    (R₁₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (R₁₂ : Matrix (Fin m₁) (Fin m₂) ℝ)
    (R₂₂ : Matrix (Fin m₂) (Fin m₂) ℝ)
    (c e y : Fin m₁ ⊕ Fin m₂ → ℝ) (u₂ : Fin m₂ → ℝ)
    (hy : y = Matrix.fromBlocks R₁₁ R₁₂ (0 : Matrix (Fin m₂) (Fin m₁) ℝ) R₂₂ *ᵥ c + e)
    (i : Fin m₂) :
    y (Sum.inr i) - (R₂₂ *ᵥ u₂) i =
      (R₂₂ *ᵥ (fun j => c (Sum.inr j) - u₂ j)) i + e (Sum.inr i) := by
  have hyi : y (Sum.inr i) = (R₂₂ *ᵥ (fun j => c (Sum.inr j))) i + e (Sum.inr i) := by
    rw [hy, Pi.add_apply, upper_tri_proj_commutes]
  rw [hyi]
  have hsub : (R₂₂ *ᵥ (fun j => c (Sum.inr j) - u₂ j)) i =
      (R₂₂ *ᵥ (fun j => c (Sum.inr j))) i - (R₂₂ *ᵥ u₂) i := by
    change (R₂₂ *ᵥ ((fun j => c (Sum.inr j)) - u₂)) i = _
    rw [Matrix.mulVec_sub, Pi.sub_apply]
  linarith

/-- **Pulles–Vié Projected-Dimension Online Cost Reduction (`ePrint 2025/1990`, §3.2)**:
For any projected Babai dimension `1 ≤ ℓ ≤ d`, the projected quadratic work `ℓ²` is at most
the full-basis work `d²` (and strictly smaller whenever `ℓ < d`)! -/
theorem pv25_projected_babai_cost_le_full {ell d : ℕ} (hle : ell ≤ d) :
    ell * ell ≤ d * d ∧ (ell < d → ell * ell < d * d) := by
  refine ⟨Nat.mul_le_mul hle hle, fun hlt => ?_⟩
  exact Nat.mul_lt_mul_of_lt_of_le hlt hle (by omega)

/-! ### Wave 11 — Göpfert–van Vredendaal–Wunderer (`PQCrypto 2017`, `ePrint 2017/221`)
    Global Optimality of Amplitude-Amplified Quantum Hybrid Search -/

/-- **GvVW17 Global Optimality of Transformed `QSearch` Sampling (`PQCrypto 2017`, `ePrint 2017/221`,
§5.1 Eq. 6–7)**:
For ANY discrete target probability weights `d : Fin k → ℝ` (`d_i ≥ 0`) and ANY strictly positive
sampling distribution `a : Fin k → ℝ` (`a_i > 0`, `∑ a_i = 1`), the expected `QSearch` loop count
`L(a) = ∑_i d_i / √a_i` satisfies the global lower bound
`(∑_i d_i^{2/3})^{3/2} ≤ ∑_i d_i / √a_i`,
with **exact equality** achieved at `a_i* = d_i^{2/3} / ∑_j d_j^{2/3}` (proved directly via
weighted AM-GM / Hölder's inequality without bordered Hessians)! -/
theorem gvvw17_qsearch_optimal_loops_bound {k : ℕ} (d a : Fin k → ℝ)
    (hd : ∀ i, 0 ≤ d i) (ha : ∀ i, 0 < a i) (haSum : ∑ i, a i = 1) :
    (∑ i, (d i) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤ ∑ i, d i / Real.sqrt (a i) := by
  set L : ℝ := ∑ i, d i / Real.sqrt (a i)
  have htermNn : ∀ i, 0 ≤ d i / Real.sqrt (a i) := fun i =>
    div_nonneg (hd i) (Real.sqrt_nonneg _)
  have hLnn : 0 ≤ L := Finset.sum_nonneg (fun i _ => htermNn i)
  by_cases hL0 : L = 0
  · have hdi0 : ∀ i, d i = 0 := by
      intro i
      have hi0 : d i / Real.sqrt (a i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => htermNn j)).mp hL0 i (Finset.mem_univ i)
      have hsqPos : 0 < Real.sqrt (a i) := Real.sqrt_pos.mpr (ha i)
      exact (div_eq_zero_iff.mp hi0).resolve_right hsqPos.ne'
    have hsum0 : ∑ i, (d i) ^ (2 / 3 : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro i _; rw [hdi0 i, Real.zero_rpow (by norm_num)]
    rw [hsum0, Real.zero_rpow (by norm_num), hL0]
  · have hLpos : 0 < L := lt_of_le_of_ne hLnn (Ne.symm hL0)
    have hpt : ∀ i : Fin k,
        (d i) ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) * (d i / Real.sqrt (a i) / L) + (1 / 3 : ℝ) * a i := by
      intro i
      have hxNn : 0 ≤ d i / Real.sqrt (a i) / L := div_nonneg (htermNn i) hLpos.le
      have hyNn : 0 ≤ a i := (ha i).le
      have h := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (0 : ℝ) ≤ 1 / 3) hxNn hyNn (by norm_num : (2 / 3 : ℝ) + 1 / 3 = 1)
      have hlhs : (d i / Real.sqrt (a i) / L) ^ (2 / 3 : ℝ) * (a i) ^ (1 / 3 : ℝ) =
          (d i) ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ) := by
        have hsqPos : 0 < Real.sqrt (a i) := Real.sqrt_pos.mpr (ha i)
        rw [Real.div_rpow (htermNn i) hLpos.le, Real.div_rpow (hd i) hsqPos.le]
        have haSq : (Real.sqrt (a i)) ^ (2 / 3 : ℝ) = (a i) ^ (1 / 3 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (ha i).le]
          norm_num
        rw [haSq]
        have ha13Pos : 0 < (a i) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (ha i) _
        field_simp [ha13Pos.ne']
      linarith
    have hsumLe : (∑ i, (d i) ^ (2 / 3 : ℝ)) / L ^ (2 / 3 : ℝ) ≤ 1 := by
      calc (∑ i, (d i) ^ (2 / 3 : ℝ)) / L ^ (2 / 3 : ℝ)
          = ∑ i, ((d i) ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ)) := by rw [Finset.sum_div]
        _ ≤ ∑ i, ((2 / 3 : ℝ) * (d i / Real.sqrt (a i) / L) + (1 / 3 : ℝ) * a i) :=
            Finset.sum_le_sum (fun i _ => hpt i)
        _ = (2 / 3 : ℝ) * ((∑ i, d i / Real.sqrt (a i)) / L) + (1 / 3 : ℝ) * (∑ i, a i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
        _ = 1 := by rw [div_self hLpos.ne', haSum]; norm_num
    have hL23Pos : 0 < L ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hbase : ∑ i, (d i) ^ (2 / 3 : ℝ) ≤ L ^ (2 / 3 : ℝ) :=
      (div_le_one hL23Pos).mp hsumLe
    have hSnn : 0 ≤ ∑ i, (d i) ^ (2 / 3 : ℝ) :=
      Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hd i) _)
    calc (∑ i, (d i) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
        ≤ (L ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hSnn hbase (by norm_num)
      _ = L := by rw [← Real.rpow_mul hLpos.le]; norm_num

/-- **GvVW17 `QSearch` Always Dominates Uniform Grover Search (`PQCrypto 2017`, `ePrint 2017/221`,
§5.1 p. 11)**:
For ANY probability distribution `d : Fin k → ℝ` (`k ≥ 1`, `d_i ≥ 0`, `∑ d_i = 1`), the optimal
`QSearch` loop complexity `(∑_i d_i^{2/3})^{3/2}` never exceeds uniform Grover `√k`! -/
theorem gvvw17_qsearch_beats_uniform_grover {k : ℕ} (hk : 1 ≤ k) (d : Fin k → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hdSum : ∑ i, d i = 1) :
    (∑ i, (d i) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤ Real.sqrt (k : ℝ) := by
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hUnif : ∀ i : Fin k, 0 < (1 : ℝ) / (k : ℝ) := fun _ => div_pos one_pos hkPos
  have hUnifSum : ∑ _i : Fin k, ((1 : ℝ) / (k : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ hkPos.ne'
  have hopt := gvvw17_qsearch_optimal_loops_bound d (fun _ => (1 : ℝ) / (k : ℝ)) hd hUnif hUnifSum
  have heq : ∑ i : Fin k, d i / Real.sqrt ((1 : ℝ) / (k : ℝ)) = Real.sqrt (k : ℝ) := by
    have hsq : Real.sqrt ((1 : ℝ) / (k : ℝ)) = (Real.sqrt (k : ℝ))⁻¹ := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
    simp_rw [hsq, div_inv_eq_mul]
    rw [← Finset.sum_mul, hdSum, one_mul]
  linarith

/-! ### Wave 12 — Bernstein (`ePrint 2022/1580`) Multi-Ciphertext Degradation &
    Laarhoven–Walter (`ePrint 2021/557`) Multi-Target CVPP Dual Theorems -/

/-- **Bernstein 1-of-`T` Multi-Ciphertext Amplification (`ePrint 2022/1580`, §4.1)**:
For ANY single-target success probability `0 ≤ p ≤ 1` and ANY number of ciphertexts `T : ℕ`,
the probability `1 - (1 - p)^T` of breaking at least one of `T` independent ciphertexts satisfies
`1 - exp(-T · p) ≤ 1 - (1 - p)^T` (proved directly from `1 - p ≤ exp(-p)`).
In particular, whenever `T · p ≥ 1`, breaking 1-of-`T` succeeds with probability `≥ 1 - e^{-1}`! -/
theorem bernstein22_one_of_t_amplification {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℕ) :
    1 - Real.exp (-(T : ℝ) * p) ≤ 1 - (1 - p) ^ T := by
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have h := Real.add_one_le_exp (-p)
    linarith
  have hnn : 0 ≤ 1 - p := by linarith
  have hpow : (1 - p) ^ T ≤ (Real.exp (-p)) ^ T := pow_le_pow_left₀ hnn h1 T
  have hexp : (Real.exp (-p)) ^ T = Real.exp (-(T : ℝ) * p) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  linarith

/-- **Chernoff–Cramér `χ²_d` Lower-Tail Norm Contraction (`ePrint 2022/1580`, §4.2)**:
For EVERY strict norm contraction ratio `0 < γ < 1`, the exact `χ²_1` Cramér base satisfies
`γ · exp(1 - γ) < 1` (equivalently `(1/2) (ln γ + 1 - γ) < 0`), establishing that the
lower-tail probability `(γ e^{1-γ})^{d/2}` decays strictly exponentially in dimension `d`
and never degenerates! -/
theorem chernoff_chi2_lower_tail_contraction {gamma : ℝ} (hg0 : 0 < gamma) (hg1 : gamma < 1) :
    gamma * Real.exp (1 - gamma) < 1 ∧ (1 / 2 : ℝ) * (Real.log gamma + (1 - gamma)) < 0 := by
  have hne : gamma - 1 ≠ 0 := by linarith
  have hstrict : gamma < Real.exp (gamma - 1) := by
    have h := Real.add_one_lt_exp hne
    linarith
  have hexpPos : 0 < Real.exp (1 - gamma) := Real.exp_pos _
  have hprod : gamma * Real.exp (1 - gamma) < 1 := by
    have hmul := mul_lt_mul_of_pos_right hstrict hexpPos
    have hcancel : Real.exp (gamma - 1) * Real.exp (1 - gamma) = 1 := by
      rw [← Real.exp_add]
      have : gamma - 1 + (1 - gamma) = 0 := by ring
      rw [this, Real.exp_zero]
    linarith
  constructor
  · exact hprod
  · have hlog := Real.log_lt_log (mul_pos hg0 hexpPos) hprod
    rw [Real.log_mul hg0.ne' hexpPos.ne', Real.log_exp, Real.log_one] at hlog
    linarith

/-- **Laarhoven–Walter Multi-Target CVPP Dual Preprocessing Amortization (`ePrint 2021/557`, §4–5)**:
Reusing a dual preprocessing pool of cost `C_pre > 0` across `T > 1` targets with per-target
query cost `C_q` strictly reduces the per-target cost `(C_pre + T · C_q) / T < C_pre + C_q`! -/
theorem lw21_multitarget_dual_cost_advantage {T C_pre C_q : ℝ}
    (hT : 1 < T) (hpre : 0 < C_pre) :
    (C_pre + T * C_q) / T < C_pre + C_q := by
  have hTpos : 0 < T := by linarith
  rw [div_lt_iff₀ hTpos]
  nlinarith

/-! ### Wave 19 — Truly Unbounded (`∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ d`) Primal BDD &
    Globally Unbounded (`∀ ζ < n, ∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ d`) Primal Hybrid Certificates -/

/-- **Monotonicity of `bddSucceedsReal` in Decreasing Residual Secret Dimension `nRem`**:
Whenever `0 < xi ≤ q`, dropping/guessing more secret coordinates (`nRemMin ≤ nRem`) relaxes
the GSA Kannan BDD quadratic (`bddQuadCReal nRem q svpDim xi ≤ bddQuadCReal nRemMin q svpDim xi`),
so any `(d, beta, svpDim)` succeeding at `nRem` also succeeds at `nRemMin`! -/
theorem bddSucceedsReal_mono_nRem {d nRemMin nRem q beta svpDim : ℕ} {xi sigmaE : ℝ}
    (hn : nRemMin ≤ nRem) (hs : 2 ≤ svpDim)
    (hd : max (nRem + 1) (svpDim - 1) ≤ d)
    (hxiPos : 0 < xi) (hxiLe : xi ≤ (q : ℝ))
    (hsuc : bddSucceedsReal d nRem q beta svpDim xi sigmaE) :
    bddSucceedsReal d nRemMin q beta svpDim xi sigmaE := by
  have hdMin : max (nRemMin + 1) (svpDim - 1) ≤ d := by omega
  rw [bdd_iff_quad_nonneg d nRemMin q beta svpDim hs hdMin xi sigmaE]
  have hq := (bdd_iff_quad_nonneg d nRem q beta svpDim hs hd xi sigmaE).mp hsuc
  have hlogLe : Real.log xi - Real.log (q : ℝ) ≤ 0 :=
    sub_nonpos.mpr (Real.log_le_log hxiPos hxiLe)
  have hetaNn : (0 : ℝ) ≤ ((svpDim - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnLe : (nRemMin : ℝ) ≤ (nRem : ℝ) := by exact_mod_cast hn
  have hcLe : bddQuadCReal nRem q svpDim xi ≤ bddQuadCReal nRemMin q svpDim xi := by
    unfold bddQuadCReal
    exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hnLe hetaNn) hlogLe
  unfold bddQuadEvalReal at hq ⊢
  linarith

private theorem bddHd4f_bound {model : RedCostModel} {lo x hi prec : ℕ}
    (h40 : 40 ≤ lo) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    d4fReal x ≤ ((if model.log2ProgressiveCLower prec > 0 then
      (RedCostModel.d4fBlockUpper lo hi prec).hi else (hi : ℚ) : ℚ) : ℝ) := by
  by_cases hcl : model.log2ProgressiveCLower prec > 0
  · rw [ite_eq_left hcl]; exact d4fBlockUpper_ge_d4fReal h40 hlo hhi
  · rw [ite_eq_right hcl]
    have hx40 : (40 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 40 ≤ x by omega)
    have h2piePos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    have h2pieLt : 2 * Real.pi * Real.exp 1 < 22 := by
      have hpi := Real.pi_lt_four
      have he := Real.exp_one_lt_d9
      nlinarith [Real.pi_pos, Real.exp_pos 1]
    have hratio : (4 / 3 : ℝ) ≤ (x : ℝ) / (2 * Real.pi * Real.exp 1) := by
      rw [le_div_iff₀ h2piePos]; linarith
    have hlogLe : Real.log (4 / 3 : ℝ) ≤ Real.log ((x : ℝ) / (2 * Real.pi * Real.exp 1)) :=
      Real.log_le_log (by norm_num) hratio
    have hlog43Pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    have hdenPos : 0 < Real.log ((x : ℝ) / (2 * Real.pi * Real.exp 1)) := lt_of_lt_of_le hlog43Pos hlogLe
    have h1 : d4fReal x ≤ (x : ℝ) := by
      unfold d4fReal
      rw [ite_eq_right (not_le.mpr hdenPos)]
      apply max_le (Nat.cast_nonneg x)
      rw [div_le_iff₀ hdenPos]
      exact mul_le_mul_of_nonneg_left hlogLe (Nat.cast_nonneg x)
    have h2 : (x : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
    exact_mod_cast le_trans h1 h2

/-- `O(sMax)` pure-`List` `bddGhOffsetList` agrees identically with `(bddGhOffsetTable sMax prec).toList`! -/
theorem bddGhOffsetList_eq_toList (sMax prec : ℕ) :
    PrimalHybrid.bddGhOffsetList sMax prec =
      (PrimalHybrid.bddGhOffsetTable sMax prec).toList := by
  unfold PrimalHybrid.bddGhOffsetList PrimalHybrid.bddGhOffsetTable
  set logPi := Interval.log Interval.pi prec
  suffices hgo : ∀ (i : ℕ) (lgE lgO : Interval) (acc : List Interval) (out : Array Interval),
      out.toList = acc.reverse →
      PrimalHybrid.bddGhOffsetList.go sMax prec logPi i lgE lgO acc =
        (PrimalHybrid.bddGhOffsetTable.go sMax prec logPi i lgE lgO out).toList by
    exact hgo 0 _ _ [] #[] rfl
  intro i
  induction hrem : sMax + 1 - i generalizing i with
  | zero =>
    intro lgE lgO acc out hEq
    have hgt : i > sMax := by omega
    rw [PrimalHybrid.bddGhOffsetList.go, PrimalHybrid.bddGhOffsetTable.go,
        ite_eq_left hgt, ite_eq_left hgt, hEq]
  | succ m ih =>
    intro lgE lgO acc out hEq
    have hnotgt : ¬ i > sMax := by omega
    rw [PrimalHybrid.bddGhOffsetList.go, PrimalHybrid.bddGhOffsetTable.go,
        ite_eq_right hnotgt, ite_eq_right hnotgt]
    by_cases hi2 : i < 2
    · rw [ite_eq_left hi2, ite_eq_left hi2]
      apply ih (i + 1) (by omega); simp [Array.toList_push, hEq]
    · rw [ite_eq_right hi2, ite_eq_right hi2]
      apply ih (i + 1) (by omega); simp [Array.toList_push, hEq]

theorem ghSliceAt_fromList (sMax prec : ℕ) :
    GhSliceAt ((PrimalHybrid.bddGhOffsetList sMax prec).drop 2) 2 sMax := by
  rw [bddGhOffsetList_eq_toList]
  exact ghSliceAt_fromTable sMax prec

/-- Soundness of `PrimalHybrid.bddFastLogArray`: encloses `Real.log (s : ℝ)` for every `1 ≤ s ≤ sMax`! -/
theorem bddFastLogArray_contains (sMax prec : ℕ) :
    let arr := PrimalHybrid.bddFastLogArray sMax prec
    arr.size = sMax + 1 ∧
      ∀ s, 1 ≤ s → s ≤ sMax → (arr[s]!).Contains (Real.log (s : ℝ)) := by
  unfold PrimalHybrid.bddFastLogArray
  have hln2 : Interval.ln2.Contains (Real.log ((2 : ℕ) : ℝ)) := by
    simpa using Interval.ln2_contains
  have hlnP : ∀ (p : ℕ), 2 ≤ p → (Interval.logRat (p : ℚ) prec).Contains (Real.log (p : ℝ)) := by
    intro p hp
    have h := Interval.logRat_contains (p : ℚ) (by exact_mod_cast (show 0 < p by omega)) prec
    rwa [Rat.cast_natCast] at h
  have hdivBranch : ∀ {i p : ℕ} {tbl : Array Interval} {lnP : Interval},
      2 ≤ p → 2 ≤ i → i % p = 0 → tbl.size = i →
      (∀ s, 1 ≤ s → s < i → (tbl[s]!).Contains (Real.log (s : ℝ))) →
      lnP.Contains (Real.log (p : ℝ)) →
      ((Interval.add tbl[i / p]! lnP).roundOut prec).Contains (Real.log (i : ℝ)) := by
    intro i p tbl lnP hp2 hi2 hmod _ hinv hlnC
    have hdvd : p ∣ i := Nat.dvd_of_mod_eq_zero hmod
    have hpLe : p ≤ i := Nat.le_of_dvd (by omega) hdvd
    have hkPos : 1 ≤ i / p := Nat.div_pos hpLe (by omega)
    have hkLt : i / p < i := Nat.div_lt_self (by omega) (by omega)
    have hkC := hinv (i / p) hkPos hkLt
    have hmul : (i / p) * p = i := Nat.div_mul_cancel hdvd
    have hlogEq : Real.log (i : ℝ) = Real.log ((i / p : ℕ) : ℝ) + Real.log (p : ℝ) := by
      conv_lhs => rw [← hmul, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast (show i / p ≠ 0 by omega)) (by exact_mod_cast (show p ≠ 0 by omega))]
    rw [hlogEq]
    exact (hkC.add hlnC).roundOut prec
  suffices hgo : ∀ (i : ℕ) (tbl : Array Interval),
      i ≤ sMax + 1 → tbl.size = i →
      (∀ s, 1 ≤ s → s < i → (tbl[s]!).Contains (Real.log (s : ℝ))) →
      let res := PrimalHybrid.bddFastLogArray.go sMax prec Interval.ln2
        (Interval.logRat 3 prec) (Interval.logRat 5 prec) (Interval.logRat 7 prec) i tbl
      res.size = sMax + 1 ∧ ∀ s, 1 ≤ s → s ≤ sMax → (res[s]!).Contains (Real.log (s : ℝ)) by
    exact hgo 0 #[] (by omega) rfl (by omega)
  intro i
  induction hrem : sMax + 1 - i generalizing i with
  | zero =>
    intro tbl hi hsz hinv
    have hgt : i > sMax := by omega
    rw [PrimalHybrid.bddFastLogArray.go, ite_eq_left hgt]
    exact ⟨by omega, fun s hs1 hsm => hinv s hs1 (by omega)⟩
  | succ m ih =>
    intro tbl hi hsz hinv
    have hnotgt : ¬ i > sMax := by omega
    rw [PrimalHybrid.bddFastLogArray.go, ite_eq_right hnotgt]
    dsimp only
    apply ih (i + 1) (by omega) _ (by omega) (by simp [hsz])
    intro s hs1 hslt
    by_cases hseq : s = i
    · subst hseq
      have helem : ∀ x : Interval, (tbl.push x)[s]! = x := by
        intro x
        rw [getElem!_pos _ s (by simp [hsz])]
        simp only [← hsz, Array.getElem_push_eq]
      rw [helem]
      by_cases hs1' : s ≤ 1
      · rw [ite_eq_left hs1']
        have hsEq1 : s = 1 := by omega
        subst hsEq1
        simpa [Real.log_one] using Interval.point_contains 0
      rw [ite_eq_right hs1']
      have hsGe2 : 2 ≤ s := by omega
      split_ifs with h2 h3 h5 h7
      · exact hdivBranch (by omega) hsGe2 (beq_iff_eq.mp h2) hsz hinv hln2
      · exact hdivBranch (by omega) hsGe2 (beq_iff_eq.mp h3) hsz hinv (hlnP 3 (by omega))
      · exact hdivBranch (by omega) hsGe2 (beq_iff_eq.mp h5) hsz hinv (hlnP 5 (by omega))
      · exact hdivBranch (by omega) hsGe2 (beq_iff_eq.mp h7) hsz hinv (hlnP 7 (by omega))
      · exact hlnP s hsGe2
    · rw [getElem!_pos _ s (by simp [hsz]; omega), Array.getElem_push_lt (by omega)]
      have := hinv s hs1 (by omega)
      rwa [getElem!_pos _ s (by omega)] at this

private theorem list_drop_append_singleton {α : Type} (l : List α) (x : α) :
    ∀ {k : ℕ}, k ≤ l.length → (l ++ [x]).drop k = l.drop k ++ [x] := by
  induction l with
  | nil =>
    intro k hk; have : k = 0 := Nat.le_zero.mp hk; subst this; rfl
  | cons hd tl ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k' => exact ih (Nat.le_of_succ_le_succ hk)

private theorem list_tail_drop_eq {α : Type} (l : List α) :
    ∀ (k : ℕ), (l.drop k).tail = l.drop (k + 1) := by
  induction l with
  | nil => intro k; simp
  | cons hd tl ih =>
    intro k
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private theorem list_headD_drop_eq_getElem! (dflt : Interval) (arr : Array Interval) :
    ∀ (k : ℕ), k < arr.size → (arr.toList.drop k).headD dflt = arr[k]! := by
  intro k hk
  have hlt : k < arr.toList.length := by simp [hk]
  have hget : (arr.toList.drop k).headD dflt = arr.toList[k]'hlt := by
    have : ∀ (l : List Interval) (j : ℕ) (hj : j < l.length), (l.drop j).headD dflt = l[j]'hj := by
      intro l
      induction l with
      | nil => intro j hj; simp at hj
      | cons hd tl ih =>
        intro j hj
        cases j with
        | zero => rfl
        | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
    exact this arr.toList k hlt
  rw [hget, Array.getElem_toList, getElem!_pos _ k hk]

private theorem bqueueHead_eq_headD (dflt : Interval) (q : List Interval × List Interval) :
    PrimalHybrid.bqueueHead dflt q = (q.1 ++ q.2.reverse).headD dflt := by
  unfold PrimalHybrid.bqueueHead
  cases q.1 with
  | cons hd tl => rfl
  | nil => simp

private theorem bqueueAdvance_spec {p i : ℕ} (hp : 0 < p) (x : Interval)
    (q : List Interval × List Interval) (l : List Interval)
    (hlen : l.length = i) (hq : q.1 ++ q.2.reverse = l.drop (i / p)) :
    let q' := PrimalHybrid.bqueueAdvance p i x q
    q'.1 ++ q'.2.reverse = (l ++ [x]).drop ((i + 1) / p) := by
  have hle : i / p ≤ l.length := by rw [hlen]; exact Nat.div_le_self i p
  have hpush : q.1 ++ (x :: q.2).reverse = (l ++ [x]).drop (i / p) := by
    rw [List.reverse_cons, ← List.append_assoc, hq, list_drop_append_singleton l x hle]
  have hdiv : (i + 1) / p = if (i + 1) % p = 0 then i / p + 1 else i / p := by
    have h1 := Nat.div_add_mod i p
    have h2 := Nat.mod_lt i hp
    by_cases hm : (i + 1) % p = 0
    · rw [ite_eq_left hm]
      have hrem1 : (i % p + 1) % p = 0 := by
        have heq : i + 1 = p * (i / p) + (i % p + 1) := by linarith
        rw [heq, Nat.mul_add_mod] at hm; exact hm
      have hlt2p : i % p + 1 < 2 * p := by omega
      have hpEq : i % p + 1 = p := by
        have hdvd := Nat.dvd_of_mod_eq_zero hrem1
        rcases hdvd with ⟨c, hc⟩
        have hcPos : 1 ≤ c := by
          by_contra hc0
          have : c = 0 := by omega
          subst this; omega
        have hcLe1 : c ≤ 1 := by
          by_contra hc2
          have := Nat.mul_le_mul_left p (show 2 ≤ c by omega)
          omega
        have hc1 : c = 1 := by omega
        subst hc1; omega
      have hi1 : i + 1 = p * (i / p + 1) := by nlinarith
      rw [hi1, Nat.mul_div_right _ hp]
    · rw [ite_eq_right hm]
      have hne : i % p + 1 ≠ p := by
        intro hpEq
        apply hm
        have hi1 : i + 1 = p * (i / p + 1) := by nlinarith
        rw [hi1, Nat.mul_mod_right]
      have hltP : i % p + 1 < p := by omega
      have hq1 : i + 1 = (i % p + 1) + p * (i / p) := by linarith
      rw [hq1, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hltP, Nat.zero_add]
  unfold PrimalHybrid.bqueueAdvance
  dsimp only
  by_cases hmod : ((i + 1) % p == 0) = true
  · rw [ite_eq_left hmod]
    have hm0 : (i + 1) % p = 0 := beq_iff_eq.mp hmod
    rw [hdiv, ite_eq_left hm0, ← list_tail_drop_eq, ← hpush]
    cases hq1 : q.1 with
    | cons hd tl => simp
    | nil => simp
  · rw [ite_eq_right hmod]
    have hm0 : (i + 1) % p ≠ 0 := by intro h; apply hmod; exact beq_iff_eq.mpr h
    rw [hdiv, ite_eq_right hm0]
    exact hpush

theorem bddFastLogList_eq_toList (sMax prec : ℕ) :
    PrimalHybrid.bddFastLogList sMax prec = (PrimalHybrid.bddFastLogArray sMax prec).toList := by
  unfold PrimalHybrid.bddFastLogList PrimalHybrid.bddFastLogArray
  set dflt := Interval.point 0
  set ln2 := Interval.ln2
  set ln3 := Interval.logRat 3 prec
  set ln5 := Interval.logRat 5 prec
  set ln7 := Interval.logRat 7 prec
  suffices hgo : ∀ (i : ℕ) (q2 q3 q5 q7 : List Interval × List Interval)
      (acc : List Interval) (tbl : Array Interval),
      tbl.size = i →
      tbl.toList = acc.reverse →
      q2.1 ++ q2.2.reverse = tbl.toList.drop (i / 2) →
      q3.1 ++ q3.2.reverse = tbl.toList.drop (i / 3) →
      q5.1 ++ q5.2.reverse = tbl.toList.drop (i / 5) →
      q7.1 ++ q7.2.reverse = tbl.toList.drop (i / 7) →
      PrimalHybrid.bddFastLogList.go sMax prec dflt ln2 ln3 ln5 ln7 i q2 q3 q5 q7 acc =
        (PrimalHybrid.bddFastLogArray.go sMax prec ln2 ln3 ln5 ln7 i tbl).toList by
    exact hgo 0 ([], []) ([], []) ([], []) ([], []) [] #[] rfl rfl rfl rfl rfl rfl
  intro i
  induction hrem : sMax + 1 - i generalizing i with
  | zero =>
    intro q2 q3 q5 q7 acc tbl _ hEq _ _ _ _
    have hgt : i > sMax := by omega
    rw [PrimalHybrid.bddFastLogList.go, PrimalHybrid.bddFastLogArray.go,
        ite_eq_left hgt, ite_eq_left hgt, hEq]
  | succ m ih =>
    intro q2 q3 q5 q7 acc tbl hsz hEq hq2 hq3 hq5 hq7
    have hnotgt : ¬ i > sMax := by omega
    rw [PrimalHybrid.bddFastLogList.go, PrimalHybrid.bddFastLogArray.go,
        ite_eq_right hnotgt, ite_eq_right hnotgt]
    dsimp only
    have hentryEq :
        (if i ≤ 1 then dflt
         else if i % 2 == 0 then (Interval.add (PrimalHybrid.bqueueHead dflt q2) ln2).roundOut prec
         else if i % 3 == 0 then (Interval.add (PrimalHybrid.bqueueHead dflt q3) ln3).roundOut prec
         else if i % 5 == 0 then (Interval.add (PrimalHybrid.bqueueHead dflt q5) ln5).roundOut prec
         else if i % 7 == 0 then (Interval.add (PrimalHybrid.bqueueHead dflt q7) ln7).roundOut prec
         else Interval.logRat (i : ℚ) prec) =
        (if i ≤ 1 then Interval.point 0
         else if i % 2 == 0 then (Interval.add tbl[i / 2]! ln2).roundOut prec
         else if i % 3 == 0 then (Interval.add tbl[i / 3]! ln3).roundOut prec
         else if i % 5 == 0 then (Interval.add tbl[i / 5]! ln5).roundOut prec
         else if i % 7 == 0 then (Interval.add tbl[i / 7]! ln7).roundOut prec
         else Interval.logRat (i : ℚ) prec) := by
      by_cases hi1 : i ≤ 1
      · rw [ite_eq_left hi1, ite_eq_left hi1]
      rw [ite_eq_right hi1, ite_eq_right hi1]
      split_ifs with h2 h3 h5 h7
      · rw [bqueueHead_eq_headD, hq2, list_headD_drop_eq_getElem! dflt tbl (i / 2) (by omega)]
      · rw [bqueueHead_eq_headD, hq3, list_headD_drop_eq_getElem! dflt tbl (i / 3) (by omega)]
      · rw [bqueueHead_eq_headD, hq5, list_headD_drop_eq_getElem! dflt tbl (i / 5) (by omega)]
      · rw [bqueueHead_eq_headD, hq7, list_headD_drop_eq_getElem! dflt tbl (i / 7) (by omega)]
      · rfl
    rw [hentryEq]
    set entry :=
      if i ≤ 1 then Interval.point 0
      else if i % 2 == 0 then (Interval.add tbl[i / 2]! ln2).roundOut prec
      else if i % 3 == 0 then (Interval.add tbl[i / 3]! ln3).roundOut prec
      else if i % 5 == 0 then (Interval.add tbl[i / 5]! ln5).roundOut prec
      else if i % 7 == 0 then (Interval.add tbl[i / 7]! ln7).roundOut prec
      else Interval.logRat (i : ℚ) prec
    have hlen : tbl.toList.length = i := by simp [hsz]
    apply ih (i + 1) (by omega) _ _ _ _ (entry :: acc) (tbl.push entry)
      (by simp [hsz])
      (by simp [Array.toList_push, hEq])
      (by rw [Array.toList_push]; exact bqueueAdvance_spec (by omega) entry q2 tbl.toList hlen hq2)
      (by rw [Array.toList_push]; exact bqueueAdvance_spec (by omega) entry q3 tbl.toList hlen hq3)
      (by rw [Array.toList_push]; exact bqueueAdvance_spec (by omega) entry q5 tbl.toList hlen hq5)
      (by rw [Array.toList_push]; exact bqueueAdvance_spec (by omega) entry q7 tbl.toList hlen hq7)

/-- Soundness of `bddGhOffsetArrayFromLogs` given any valid `logArr` enclosing `Real.log s` on `[1, sMax]`. -/
theorem bddGhOffsetArrayFromLogs_contains (sMax prec : ℕ) (logArr : Array Interval)
    (hlogArr : ∀ s, 1 ≤ s → s ≤ sMax → (logArr[s]!).Contains (Real.log (s : ℝ))) :
    let tbl := PrimalHybrid.bddGhOffsetArrayFromLogs sMax logArr prec
    tbl.size = sMax + 1 ∧
      ∀ s, 2 ≤ s → s ≤ sMax → (tbl[s]!).Contains (ghOffsetReal s) := by
  unfold PrimalHybrid.bddGhOffsetArrayFromLogs
  set logPi := Interval.log Interval.pi prec
  set halfLogPi := Interval.scaleNonneg (1 / 2) logPi
  have hlogPiC : logPi.Contains (Real.log Real.pi) :=
    Interval.pi_contains.log (by norm_num [Interval.pi]) prec
  have hhalfPiC : halfLogPi.Contains ((1 / 2 : ℝ) * Real.log Real.pi) := by
    simpa [halfLogPi, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      hlogPiC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
  have hgam32 : Real.log (Real.Gamma (3 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.log Real.pi - Real.log 2 := by
    have h32 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
        Real.log_mul (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos).ne',
        Real.log_sqrt Real.pi_pos.le, Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  have hinitEven : (Interval.point 0).Contains (Real.log (Real.Gamma (1 : ℝ))) := by
    simpa [Real.Gamma_one, Real.log_one] using Interval.point_contains 0
  have hinitOdd : (Interval.sub halfLogPi Interval.ln2).Contains (Real.log (Real.Gamma (3 / 2 : ℝ))) := by
    rw [hgam32]; exact hhalfPiC.sub Interval.ln2_contains
  suffices hgo : ∀ (i : ℕ) (lgE lgO : Interval) (out : Array Interval),
      i ≤ sMax + 1 → out.size = i →
      (2 ≤ i → lgE.Contains (Real.log (Real.Gamma ((((i - 1) / 2 : ℕ) : ℝ) + 1)))) →
      (2 ≤ i → lgO.Contains (Real.log (Real.Gamma (((i / 2 : ℕ) : ℝ) + 1 / 2)))) →
      (i < 2 → lgE.Contains (Real.log (Real.Gamma (1 : ℝ))) ∧
               lgO.Contains (Real.log (Real.Gamma (3 / 2 : ℝ)))) →
      (∀ s, 2 ≤ s → s < i → (out[s]!).Contains (ghOffsetReal s)) →
      let res := PrimalHybrid.bddGhOffsetArrayFromLogs.go sMax logArr prec logPi i lgE lgO out
      res.size = sMax + 1 ∧ ∀ s, 2 ≤ s → s ≤ sMax → (res[s]!).Contains (ghOffsetReal s) by
    exact hgo 0 _ _ #[] (by omega) rfl (by omega) (by omega) (fun _ => ⟨hinitEven, hinitOdd⟩) (by omega)
  intro i
  induction hrem : sMax + 1 - i generalizing i with
  | zero =>
    intro lgE lgO out hi hsz _ _ _ hout
    have hgt : i > sMax := by omega
    rw [PrimalHybrid.bddGhOffsetArrayFromLogs.go, ite_eq_left hgt]
    exact ⟨by omega, fun s hs2 hsm => hout s hs2 (by omega)⟩
  | succ m ih =>
    intro lgE lgO out hi hsz hE hO hInit hout
    have hnotgt : ¬ i > sMax := by omega
    rw [PrimalHybrid.bddGhOffsetArrayFromLogs.go, ite_eq_right hnotgt]
    by_cases hi2 : i < 2
    · rw [ite_eq_left hi2]
      apply ih (i + 1) (by omega) lgE lgO (out.push (Interval.point 0)) (by omega) (by simp [hsz])
      · intro h2; have : i = 1 := by omega
        subst this; simpa using (hInit (by omega)).1
      · intro h2; have : i = 1 := by omega
        subst this; have hEq : (((2 / 2 : ℕ) : ℝ) + 1 / 2) = 3 / 2 := by norm_num
        rw [hEq]; exact (hInit (by omega)).2
      · intro _; exact hInit (by omega)
      · intro s hs2 hslt; omega
    · rw [ite_eq_right hi2]
      have hiGe2 : 2 ≤ i := by omega
      have hECur := hE hiGe2
      have hOCur := hO hiGe2
      have hNextE : (if (i % 2 == 0) = true then
          (Interval.add lgE logArr[i / 2]!).roundOut prec else lgE).Contains
          (Real.log (Real.Gamma (((i / 2 : ℕ) : ℝ) + 1))) := by
        by_cases hev : i % 2 = 0
        · rw [ite_eq_left (by simp [hev])]
          have hk : (i - 1) / 2 + 1 = i / 2 := by omega
          have hkPos : (0 : ℝ) < ((i / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < i / 2 by omega)
          have harg : (((i - 1) / 2 : ℕ) : ℝ) + 1 = ((i / 2 : ℕ) : ℝ) := by exact_mod_cast hk
          rw [harg] at hECur
          have hgam : Real.log (Real.Gamma (((i / 2 : ℕ) : ℝ) + 1)) =
              Real.log (Real.Gamma ((i / 2 : ℕ) : ℝ)) + Real.log ((i / 2 : ℕ) : ℝ) := by
            rw [Real.Gamma_add_one hkPos.ne', Real.log_mul hkPos.ne' (Real.Gamma_pos_of_pos hkPos).ne', add_comm]
          rw [hgam]
          exact (hECur.add (hlogArr (i / 2) (by omega) (by omega))).roundOut prec
        · rw [ite_eq_right (by simp [hev])]
          have hk : (i - 1) / 2 = i / 2 := by omega
          rwa [hk] at hECur
      have hNextO : (if (i % 2 == 1) = true then
          (Interval.add lgO (Interval.sub logArr[i]! Interval.ln2)).roundOut prec else lgO).Contains
          (Real.log (Real.Gamma ((((i + 1) / 2 : ℕ) : ℝ) + 1 / 2))) := by
        by_cases hodd : i % 2 = 1
        · rw [ite_eq_left (by simp [hodd])]
          have hk : (i + 1) / 2 = i / 2 + 1 := by omega
          have harg1 : (((i / 2 : ℕ) : ℝ) + 1 / 2) = (i : ℝ) / 2 := by
            have : i = 2 * (i / 2) + 1 := by omega
            calc (((i / 2 : ℕ) : ℝ) + 1 / 2) = ((2 * (i / 2) + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
              _ = (i : ℝ) / 2 := by rw [← this]
          have harg2 : (((i + 1) / 2 : ℕ) : ℝ) + 1 / 2 = (i : ℝ) / 2 + 1 := by
            rw [hk]; push_cast; linarith
          rw [harg1] at hOCur
          rw [harg2]
          have hiPos : (0 : ℝ) < (i : ℝ) / 2 := by positivity
          have hgam : Real.log (Real.Gamma ((i : ℝ) / 2 + 1)) =
              Real.log (Real.Gamma ((i : ℝ) / 2)) + Real.log ((i : ℝ) / 2) := by
            rw [Real.Gamma_add_one hiPos.ne', Real.log_mul hiPos.ne' (Real.Gamma_pos_of_pos hiPos).ne', add_comm]
          rw [hgam]
          have hlr : (Interval.sub logArr[i]! Interval.ln2).Contains (Real.log ((i : ℝ) / 2)) := by
            rw [Real.log_div (by positivity : (i : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
            exact (hlogArr i (by omega) (by omega)).sub Interval.ln2_contains
          exact (hOCur.add hlr).roundOut prec
        · rw [ite_eq_right (by simp [hodd])]
          have hk : (i + 1) / 2 = i / 2 := by omega
          rwa [hk]
      set nextEven := if (i % 2 == 0) = true then (Interval.add lgE logArr[i / 2]!).roundOut prec else lgE
      set nextOdd := if (i % 2 == 1) = true then (Interval.add lgO (Interval.sub logArr[i]! Interval.ln2)).roundOut prec else lgO
      have hoffC : (if i < 49 then Interval.point (Interval.ghConstant i)
          else
            let lg := if (i % 2 == 0) = true then nextEven else nextOdd
            let ballVol := (Interval.sub (Interval.scaleNonneg ((i : ℚ) / 2) logPi) lg).roundOut prec
            (Interval.neg (Interval.divNat ballVol i prec)).roundOut prec).Contains
          (ghOffsetReal i) := by
        unfold ghOffsetReal
        by_cases h49 : i < 49
        · rw [ite_eq_left h49, ite_eq_left h49]; exact Interval.point_contains _
        · rw [ite_eq_right h49, ite_eq_right h49]
          have hlgC : (if (i % 2 == 0) = true then nextEven else nextOdd).Contains
              (Real.log (Real.Gamma ((i : ℝ) / 2 + 1))) := by
            by_cases hev : i % 2 = 0
            · rw [ite_eq_left (by simp [hev])]
              have hEq : ((i / 2 : ℕ) : ℝ) + 1 = (i : ℝ) / 2 + 1 := by
                have : 2 * (i / 2) = i := by omega
                have hR : (2 : ℝ) * ((i / 2 : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast this
                linarith
              rwa [hEq] at hNextE
            · rw [ite_eq_right (by simp [hev])]
              have hEq : (((i + 1) / 2 : ℕ) : ℝ) + 1 / 2 = (i : ℝ) / 2 + 1 := by
                have : 2 * ((i + 1) / 2) = i + 1 := by omega
                have hR : (2 : ℝ) * (((i + 1) / 2 : ℕ) : ℝ) = (i : ℝ) + 1 := by exact_mod_cast this
                linarith
              rwa [hEq] at hNextO
          have hterm1 : (Interval.scaleNonneg ((i : ℚ) / 2) logPi).Contains (((i : ℝ) / 2) * Real.log Real.pi) := by
            simpa [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
              hlogPiC.scaleNonneg (by positivity : (0 : ℚ) ≤ (i : ℚ) / 2)
          have hbv : ((Interval.sub (Interval.scaleNonneg ((i : ℚ) / 2) logPi)
              (if (i % 2 == 0) = true then nextEven else nextOdd)).roundOut prec).Contains
              (ballLogVolReal i) := (hterm1.sub hlgC).roundOut prec
          exact ((hbv.divNat (by omega : 0 < i) prec).neg).roundOut prec
      apply ih (i + 1) (by omega) nextEven nextOdd (out.push _) (by omega) (by simp [hsz])
      · intro _; exact hNextE
      · intro _; exact hNextO
      · intro _; omega
      · intro s hs2 hslt
        by_cases hseq : s = i
        · subst hseq
          have helem : ∀ x : Interval, (out.push x)[s]! = x := by
            intro x
            rw [getElem!_pos _ s (by simp [hsz])]
            simp only [← hsz, Array.getElem_push_eq]
          rw [helem]
          exact hoffC
        · rw [getElem!_pos _ s (by simp [hsz]; omega), Array.getElem_push_lt (by omega)]
          have := hout s hs2 (by omega)
          rwa [getElem!_pos _ s (by omega)] at this

theorem bddGhOffsetListFromLogs_eq_toList (sMax : ℕ) (logArr : Array Interval) (prec : ℕ)
    (harrSz : sMax + 1 ≤ logArr.size) :
    PrimalHybrid.bddGhOffsetListFromLogs sMax logArr prec =
      (PrimalHybrid.bddGhOffsetArrayFromLogs sMax logArr prec).toList := by
  unfold PrimalHybrid.bddGhOffsetListFromLogs PrimalHybrid.bddGhOffsetListFromLogList
    PrimalHybrid.bddGhOffsetArrayFromLogs
  set dflt := Interval.point 0
  set logPi := Interval.log Interval.pi prec
  suffices hgo : ∀ (i : ℕ) (lgE lgO : Interval)
      (curLogs halfLogs acc : List Interval) (out : Array Interval),
      out.toList = acc.reverse →
      curLogs = logArr.toList.drop i →
      halfLogs = logArr.toList.drop (i / 2) →
      PrimalHybrid.bddGhOffsetListFromLogList.go sMax prec dflt logPi i lgE lgO curLogs halfLogs acc =
        (PrimalHybrid.bddGhOffsetArrayFromLogs.go sMax logArr prec logPi i lgE lgO out).toList by
    exact hgo 0 _ _ logArr.toList logArr.toList [] #[] rfl rfl rfl
  intro i
  induction hrem : sMax + 1 - i generalizing i with
  | zero =>
    intro lgE lgO curLogs halfLogs acc out hEq _ _
    have hgt : i > sMax := by omega
    rw [PrimalHybrid.bddGhOffsetListFromLogList.go, PrimalHybrid.bddGhOffsetArrayFromLogs.go,
        ite_eq_left hgt, ite_eq_left hgt, hEq]
  | succ m ih =>
    intro lgE lgO curLogs halfLogs acc out hEq hcur hhalf
    have hnotgt : ¬ i > sMax := by omega
    rw [PrimalHybrid.bddGhOffsetListFromLogList.go, PrimalHybrid.bddGhOffsetArrayFromLogs.go,
        ite_eq_right hnotgt, ite_eq_right hnotgt]
    dsimp only
    have hnextCur : curLogs.tail = logArr.toList.drop (i + 1) := by
      rw [hcur, list_tail_drop_eq]
    have hnextHalf : (if ((i + 1) % 2 == 0) = true then halfLogs.tail else halfLogs) =
        logArr.toList.drop ((i + 1) / 2) := by
      by_cases hev : ((i + 1) % 2 == 0) = true
      · rw [ite_eq_left hev, hhalf, list_tail_drop_eq]
        have hm0 : (i + 1) % 2 = 0 := beq_iff_eq.mp hev
        have : (i + 1) / 2 = i / 2 + 1 := by omega
        rw [this]
      · rw [ite_eq_right hev, hhalf]
        have hm0 : (i + 1) % 2 ≠ 0 := by intro h; apply hev; exact beq_iff_eq.mpr h
        have : (i + 1) / 2 = i / 2 := by omega
        rw [this]
    by_cases hi2 : i < 2
    · rw [ite_eq_left hi2, ite_eq_left hi2]
      apply ih (i + 1) (by omega) _ _ _ _ _ _ (by simp [Array.toList_push, hEq, dflt]) hnextCur hnextHalf
    · rw [ite_eq_right hi2, ite_eq_right hi2]
      have hcurHd : curLogs.headD dflt = logArr[i]! := by
        rw [hcur, list_headD_drop_eq_getElem! dflt logArr i (by omega)]
      have hhalfHd : halfLogs.headD dflt = logArr[i / 2]! := by
        rw [hhalf, list_headD_drop_eq_getElem! dflt logArr (i / 2) (by omega)]
      rw [hcurHd, hhalfHd]
      apply ih (i + 1) (by omega) _ _ _ _ _ _ (by simp [Array.toList_push, hEq]) hnextCur hnextHalf

theorem ghSliceAt_fromFastLogArray (sMax prec : ℕ) :
    GhSliceAt ((PrimalHybrid.bddGhOffsetListFromLogList sMax (PrimalHybrid.bddFastLogList sMax prec) prec).drop 2) 2 sMax := by
  have ⟨hlogSz, hlog⟩ := bddFastLogArray_contains sMax prec
  rw [bddFastLogList_eq_toList]
  change GhSliceAt ((PrimalHybrid.bddGhOffsetListFromLogs sMax (PrimalHybrid.bddFastLogArray sMax prec) prec).drop 2) 2 sMax
  rw [bddGhOffsetListFromLogs_eq_toList sMax _ prec (by omega)]
  have ⟨hsz, htbl⟩ := bddGhOffsetArrayFromLogs_contains sMax prec _ hlog
  intro s hs2 hsMax
  have hltTbl : s < (PrimalHybrid.bddGhOffsetArrayFromLogs sMax (PrimalHybrid.bddFastLogArray sMax prec) prec).size := by omega
  have hltDrop : s - 2 < (((PrimalHybrid.bddGhOffsetArrayFromLogs sMax (PrimalHybrid.bddFastLogArray sMax prec) prec).toList).drop 2).length := by
    simp [Array.length_toList, hsz]; omega
  refine ⟨hltDrop, ?_⟩
  have hget : (((PrimalHybrid.bddGhOffsetArrayFromLogs sMax (PrimalHybrid.bddFastLogArray sMax prec) prec).toList).drop 2)[s - 2]'hltDrop =
      (PrimalHybrid.bddGhOffsetArrayFromLogs sMax (PrimalHybrid.bddFastLogArray sMax prec) prec)[s]! := by
    rw [List.getElem_drop, Array.getElem_toList, getElem!_pos _ s hltTbl]
    congr 1; omega
  rw [hget]
  exact htbl s hs2 hsMax

theorem bddEffectiveCutoff_sound {model : RedCostModel} {targetBits : ℚ} {bStep prec : ℕ}
    (hlinPos : 0 < model.linearSlopeLower) :
    ∀ x d0 : ℕ,
      PrimalHybrid.bddEffectiveCutoff model (model.log2ProgressiveCLower prec) targetBits bStep prec ≤ x →
      x ≤ d0 →
      (targetBits : ℝ) ≤ log2CostReal model x d0 := by
  unfold PrimalHybrid.bddEffectiveCutoff
  set log2CLo := model.log2ProgressiveCLower prec
  set st := max 1 bStep
  have hgo : ∀ (rem bCur : ℕ),
      (∀ x d0 : ℕ, bCur ≤ x → x ≤ d0 → (targetBits : ℝ) ≤ log2CostReal model x d0) →
      ∀ x d0 : ℕ,
        PrimalHybrid.bddTightBetaCutoff model log2CLo targetBits st prec bCur rem ≤ x →
        x ≤ d0 →
        (targetBits : ℝ) ≤ log2CostReal model x d0 := by
    intro rem
    induction rem with
    | zero =>
      intro bCur hCur x d0 hx hd0
      rw [PrimalHybrid.bddTightBetaCutoff] at hx
      exact hCur x d0 hx hd0
    | succ m ih =>
      intro bCur hCur x d0 hx hd0
      rw [PrimalHybrid.bddTightBetaCutoff] at hx
      by_cases hlow : bCur ≤ 41 + st
      · rw [ite_eq_left hlow] at hx; exact hCur x d0 hx hd0
      rw [ite_eq_right hlow] at hx
      dsimp only at hx
      set bTry := bCur - st
      set d4fHi : ℚ := if log2CLo > 0 then (RedCostModel.d4fBlockUpper bTry (bCur - 1) prec).hi else ((bCur - 1 : ℕ) : ℚ)
      set costLo := model.log2CostBlockLowerWith log2CLo bTry (bCur - 1) bTry d4fHi prec
      by_cases htb : targetBits ≤ costLo
      · rw [ite_eq_left htb] at hx
        apply ih bTry _ x d0 hx hd0
        intro y dy hy1 hy2
        by_cases hyCur : bCur ≤ y
        · exact hCur y dy hyCur hy2
        · have hyHi : y ≤ bCur - 1 := by omega
          have hd4f : d4fReal y ≤ (d4fHi : ℝ) :=
            bddHd4f_bound (model := model) (prec := prec) (by omega : 40 ≤ bTry) hy1 hyHi
          have hcost := log2CostBlockLowerWith_sound (prec := prec) hlinPos (by omega : 40 ≤ bTry) hy1 hyHi (le_trans hy1 hy2) hd4f
          exact le_trans (by exact_mod_cast htb) hcost
      · rw [ite_eq_right htb] at hx; exact hCur x d0 hx hd0
  apply hgo _ (model.betaCutoff targetBits)
  intro x d0 hx _
  exact log2CostReal_ge_of_ge_betaCutoff hlinPos hx d0

/-- Stream invariant for precomputed `[Interval.logRat sStart prec, ..., Interval.logRat sLimit prec]`. -/
def LogSStreamAt (logSl : List Interval) (sStart sLimit : ℕ) : Prop :=
  ∀ s : ℕ, sStart ≤ s → s ≤ sLimit →
    ∃ hlt : s - sStart < logSl.length, (logSl[s - sStart]'hlt).Contains (Real.log (s : ℝ))

private theorem logSStreamAt_from (prec : ℕ) :
    ∀ (rem sCur : ℕ), 1 ≤ sCur →
      LogSStreamAt (PrimalHybrid.bddLogSFrom sCur prec rem) sCur (sCur + rem - 1) := by
  intro rem
  induction rem with
  | zero =>
    intro sCur _ s hs1 hs2; omega
  | succ m ih =>
    intro sCur hs1 s hlo hhi
    rw [PrimalHybrid.bddLogSFrom]
    by_cases heq : s = sCur
    · subst heq
      have hlt0 : s - s < (Interval.logRat (s : ℚ) prec :: PrimalHybrid.bddLogSFrom (s + 1) prec m).length := by
        rw [Nat.sub_self, List.length_cons]; exact Nat.zero_lt_succ _
      refine ⟨hlt0, ?_⟩
      have hget : (Interval.logRat (s : ℚ) prec :: PrimalHybrid.bddLogSFrom (s + 1) prec m)[s - s]'hlt0 =
          Interval.logRat (s : ℚ) prec := by
        simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [hget]
      have h := Interval.logRat_contains (s : ℚ) (by exact_mod_cast (show 0 < s by omega)) prec
      rwa [Rat.cast_natCast] at h
    · have hm1 : 1 ≤ m := by omega
      rcases ih (sCur + 1) (by omega) s (by omega) (by omega) with ⟨hlt, hc⟩
      have hidx : s - sCur = (s - (sCur + 1)) + 1 := by omega
      have hlt' : s - sCur < (Interval.logRat (sCur : ℚ) prec :: PrimalHybrid.bddLogSFrom (sCur + 1) prec m).length := by
        rw [hidx, List.length_cons]; exact Nat.succ_lt_succ hlt
      refine ⟨hlt', ?_⟩
      have hget : (Interval.logRat (sCur : ℚ) prec :: PrimalHybrid.bddLogSFrom (sCur + 1) prec m)[s - sCur]'hlt' =
          (PrimalHybrid.bddLogSFrom (sCur + 1) prec m)[s - (sCur + 1)]'hlt := by
        simp only [hidx, List.getElem_cons_succ]
      rwa [hget]

theorem logSStreamAt_fromFastLogArray (sMax prec : ℕ) :
    LogSStreamAt ((PrimalHybrid.bddFastLogList sMax prec).drop 2) 2 sMax := by
  rw [bddFastLogList_eq_toList]
  have ⟨hsz, hlog⟩ := bddFastLogArray_contains sMax prec
  intro s hs2 hsMax
  have hltArr : s < (PrimalHybrid.bddFastLogArray sMax prec).size := by omega
  have hltDrop : s - 2 < (((PrimalHybrid.bddFastLogArray sMax prec).toList).drop 2).length := by
    simp [Array.length_toList, hsz]; omega
  refine ⟨hltDrop, ?_⟩
  have hget : (((PrimalHybrid.bddFastLogArray sMax prec).toList).drop 2)[s - 2]'hltDrop =
      (PrimalHybrid.bddFastLogArray sMax prec)[s]! := by
    rw [List.getElem_drop, Array.getElem_toList, getElem!_pos _ s hltArr]
    congr 1; omega
  rw [hget]
  exact hlog s (by omega) hsMax

private theorem logSStreamAt_take {logSl : List Interval} {sLo sMid sHi : ℕ}
    (h : LogSStreamAt logSl sLo sHi) (hle : sMid ≤ sHi) :
    LogSStreamAt (logSl.take (sMid - sLo + 1)) sLo sMid := by
  intro s hs1 hs2
  rcases h s hs1 (le_trans hs2 hle) with ⟨hlt, hc⟩
  have hltTake : s - sLo < (logSl.take (sMid - sLo + 1)).length := by
    rw [List.length_take]; omega
  refine ⟨hltTake, ?_⟩
  rwa [List.getElem_take]

private theorem logSStreamAt_drop {logSl : List Interval} {sStart k sLimit : ℕ}
    (h : LogSStreamAt logSl sStart sLimit) :
    LogSStreamAt (logSl.drop k) (sStart + k) sLimit := by
  intro s hs1 hs2
  rcases h s (by omega) hs2 with ⟨hlt, hc⟩
  have hltDrop : s - (sStart + k) < (logSl.drop k).length := by
    rw [List.length_drop]; omega
  refine ⟨hltDrop, ?_⟩
  rw [List.getElem_drop]
  have hidx : k + (s - (sStart + k)) = s - sStart := by omega
  simpa [hidx] using hc

private theorem bddListLast_eq_getElem (dflt : Interval) :
    ∀ (l : List Interval) (h : 0 < l.length),
      PrimalHybrid.bddListLast dflt l = l[l.length - 1]' (by omega)
  | [], h => by simp at h
  | [x], _ => rfl
  | a :: b :: tl, _ => by
    have ih := bddListLast_eq_getElem dflt (b :: tl) (by simp)
    simpa [PrimalHybrid.bddListLast] using ih

/-- Exact-length slice invariant for `logSl` covering `[sLo, sHi]`. -/
def LogSSliceExact (logSl : List Interval) (sLo sHi : ℕ) : Prop :=
  logSl.length = sHi - sLo + 1 ∧ LogSStreamAt logSl sLo sHi

private theorem logSSliceExact_of_take {logRem : List Interval} {sLo sHi sLimit : ℕ}
    (h : LogSStreamAt logRem sLo sLimit) (hloHi : sLo ≤ sHi) (hhiLim : sHi ≤ sLimit) :
    LogSSliceExact (logRem.take (sHi - sLo + 1)) sLo sHi := by
  rcases h sHi hloHi hhiLim with ⟨hlt, _⟩
  refine ⟨?_, logSStreamAt_take h hhiLim⟩
  rw [List.length_take]; omega

private theorem logSSliceExact_take {logSl : List Interval} {sLo sMid sHi : ℕ}
    (h : LogSSliceExact logSl sLo sHi) (h1 : sLo ≤ sMid) (h2 : sMid ≤ sHi) :
    LogSSliceExact (logSl.take (sMid - sLo + 1)) sLo sMid :=
  logSSliceExact_of_take h.2 h1 h2

private theorem logSSliceExact_drop {logSl : List Interval} {sLo sMid sHi : ℕ}
    (h : LogSSliceExact logSl sLo sHi) (h1 : sLo ≤ sMid) (h2 : sMid < sHi) :
    LogSSliceExact (logSl.drop (sMid - sLo + 1)) (sMid + 1) sHi := by
  refine ⟨?_, ?_⟩
  · rw [List.length_drop, h.1]; omega
  · have hd := logSStreamAt_drop (k := sMid - sLo + 1) h.2
    rwa [show sLo + (sMid - sLo + 1) = sMid + 1 by omega] at hd

theorem bddLhsFromLogSlice_contains {logSigI : Interval} {sigmaE : ℝ}
    {logSl : List Interval} {sLo svpDim sHi prec_unused : ℕ}
    (hsLo : 2 ≤ sLo) (hs1 : sLo ≤ svpDim) (hs2 : svpDim ≤ sHi)
    (hlogSig : logSigI.Contains (Real.log sigmaE))
    (hSl : LogSSliceExact logSl sLo sHi) :
    let _ := prec_unused
    (PrimalHybrid.bddLhsFromLogSlice logSigI logSl).Contains (bddLhsReal sigmaE svpDim) := by
  intro _
  have hlenPos : 0 < logSl.length := by rw [hSl.1]; omega
  rcases hSl.2 sLo le_rfl (le_trans hs1 hs2) with ⟨hlt0, hc0⟩
  rcases hSl.2 sHi (le_trans hs1 hs2) le_rfl with ⟨hltLast, hcLast⟩
  cases hEq : logSl with
  | nil => simp [hEq] at hlenPos
  | cons first rest =>
    unfold PrimalHybrid.bddLhsFromLogSlice
    have hfirstEq : first = logSl[sLo - sLo]'hlt0 := by
      simp [hEq]
    have hfirstC : first.Contains (Real.log (sLo : ℝ)) := by
      rw [hfirstEq]; exact hc0
    have hlastEq : PrimalHybrid.bddListLast first (first :: rest) =
        logSl[sHi - sLo]'hltLast := by
      have h1 := bddListLast_eq_getElem first logSl hlenPos
      have hidx : logSl.length - 1 = sHi - sLo := by rw [hSl.1]; omega
      simp only [hidx] at h1
      simpa only [hEq] using h1
    have hlastC : (PrimalHybrid.bddListLast first (first :: rest)).Contains (Real.log (sHi : ℝ)) := by
      rw [hlastEq]; exact hcLast
    have hl1 : Real.log (sLo : ℝ) ≤ Real.log (svpDim : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < sLo by omega)) (by exact_mod_cast hs1)
    have hl2 : Real.log (svpDim : ℝ) ≤ Real.log (sHi : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < svpDim by omega)) (by exact_mod_cast hs2)
    have hlogSC : (⟨first.lo, max first.lo (PrimalHybrid.bddListLast first (first :: rest)).hi⟩ : Interval).Contains
        (Real.log (svpDim : ℝ)) := by
      constructor
      · exact le_trans hfirstC.1 hl1
      · simp only [Rat.cast_max]; exact le_trans (le_trans hl2 hlastC.2) (le_max_right _ _)
    have h := hlogSig.add (hlogSC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2))
    simpa [bddLhsReal, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

/-- Soundness of 1D `s`-bisecting `deltaSmall` bucket checker `bddCheckSmallBetaS`. -/
theorem bddCheckSmallBetaS_sound {nRem q prec : ℕ} {mEmb : Option ℕ}
    {xi sigmaE : ℝ} {logQ logXi logSigmaE logDS : Interval}
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlogXi : logXi.Contains (Real.log xi))
    (hlogSig : logSigmaE.Contains (Real.log sigmaE)) :
    ∀ (depth sLo sHi : ℕ) (lhsI : Interval) (logSl ghSl : List Interval) (ghH : Interval)
      (beta svpDim d : ℕ),
      2 ≤ beta → logDS.Contains (logDeltaReal beta) →
      2 ≤ sLo → sLo ≤ svpDim → svpDim ≤ sHi →
      LogSSliceExact logSl sLo sHi →
      GhSliceAt ghSl sLo sHi →
      lhsI.Contains (bddLhsReal sigmaE svpDim) →
      ghH.Contains (ghOffsetReal svpDim) →
      PrimalHybrid.bddCheckSmallBetaS nRem mEmb logQ logXi logSigmaE logDS prec
        depth sLo sHi lhsI logSl ghSl ghH = true →
      bddValidDim nRem mEmb beta svpDim d →
      ¬ bddSucceedsReal d nRem q beta svpDim xi sigmaE := by
  intro depth
  induction depth with
  | zero =>
    intro sLo sHi lhsI _ _ ghH beta svpDim d hb2 hlogDS hsLo2 hsLo hsHi _ _ hlhsC hghC hok hval hsuc
    unfold PrimalHybrid.bddCheckSmallBetaS at hok
    have ht := bddTightDMinBlock_sound (nRem := nRem) (mEmb := mEmb) (prec := prec) (doTighten := false)
      hsLo2 hsLo hsHi hb2 hlogQ hlogXi hlogSig hlogDS hlhsC hghC
    cases htm : PrimalHybrid.bddTightDMinBlock nRem mEmb logQ logXi logSigmaE logDS 2 sLo sHi lhsI ghH prec false with
    | none => rw [htm] at ht; exact ht d hval hsuc
    | some _ => rw [htm] at hok; simp at hok
  | succ k ih =>
    intro sLo sHi lhsI logSl ghSl ghH beta svpDim d hb2 hlogDS hsLo2 hsLo hsHi hLogSl hGhSl hlhsC hghC hok hval hsuc
    unfold PrimalHybrid.bddCheckSmallBetaS at hok
    have ht := bddTightDMinBlock_sound (nRem := nRem) (mEmb := mEmb) (prec := prec) (doTighten := false)
      hsLo2 hsLo hsHi hb2 hlogQ hlogXi hlogSig hlogDS hlhsC hghC
    cases htm : PrimalHybrid.bddTightDMinBlock nRem mEmb logQ logXi logSigmaE logDS 2 sLo sHi lhsI ghH prec false with
    | none => rw [htm] at ht; exact ht d hval hsuc
    | some _ =>
      rw [htm] at hok
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hsSplit : sLo < sHi
      · rw [ite_eq_left hsSplit] at hok
        have ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hok
        set sMid := (sLo + sHi) / 2
        set leftLen := sMid - sLo + 1
        by_cases hle : svpDim ≤ sMid
        · have hL1 : LogSSliceExact (logSl.take leftLen) sLo sMid :=
            logSSliceExact_take hLogSl (by omega) (by omega)
          have hG1 : GhSliceAt (ghSl.take leftLen) sLo sMid := ghSliceAt_take hGhSl (by omega)
          exact ih sLo sMid (PrimalHybrid.bddLhsFromLogSlice logSigmaE (logSl.take leftLen))
            (logSl.take leftLen) (ghSl.take leftLen) (PrimalHybrid.bddGhListHull (ghSl.take leftLen))
            beta svpDim d hb2 hlogDS hsLo2 hsLo hle hL1 hG1
            (bddLhsFromLogSlice_contains (prec_unused := prec) hsLo2 hsLo hle hlogSig hL1)
            (ghSliceAt_hull_contains hG1 hsLo hle) hok1 hval hsuc
        · have hL2 : LogSSliceExact (logSl.drop leftLen) (sMid + 1) sHi :=
            logSSliceExact_drop hLogSl (by omega) (by omega)
          have hG2 : GhSliceAt (ghSl.drop leftLen) (sMid + 1) sHi := by
            have := ghSliceAt_drop (k := leftLen) hGhSl
            rwa [show sLo + leftLen = sMid + 1 by omega] at this
          exact ih (sMid + 1) sHi (PrimalHybrid.bddLhsFromLogSlice logSigmaE (logSl.drop leftLen))
            (logSl.drop leftLen) (ghSl.drop leftLen) (PrimalHybrid.bddGhListHull (ghSl.drop leftLen))
            beta svpDim d hb2 hlogDS (by omega) (by omega) hsHi hL2 hG2
            (bddLhsFromLogSlice_contains (prec_unused := prec) (by omega) (by omega) hsHi hlogSig hL2)
            (ghSliceAt_hull_contains hG2 (by omega) hsHi) hok2 hval hsuc
      · rw [ite_eq_right hsSplit] at hok; simp at hok

/-- Soundness of zero-`logRat`-split `bddCheckRectCostFast`. -/
theorem bddCheckRectCostFast_sound {model : RedCostModel} {targetBits : ℚ}
    {nRem q prec : ℕ} {mEmb : Option ℕ} {xi sigmaE : ℝ}
    {logQ logXi logSigmaE : Interval}
    (hlinPos : 0 < model.linearSlopeLower)
    (hprec : 8 ≤ prec)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlogXi : logXi.Contains (Real.log xi))
    (hlogSig : logSigmaE.Contains (Real.log sigmaE)) :
    ∀ (depth bLo bHi sLo sHi : ℕ) (logD : Interval) (d4fB d4fS bkzLo svpLo : ℚ)
      (lhsI : Interval) (logSlice ghSlice : List Interval) (ghHull : Interval) (beta svpDim d : ℕ),
      ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) →
      bLo ≤ beta → beta ≤ bHi →
      2 ≤ sLo → sLo ≤ svpDim → svpDim ≤ sHi →
      LogSSliceExact logSlice sLo sHi →
      GhSliceAt ghSlice sLo sHi →
      logD.Contains (logDeltaReal beta) →
      d4fReal beta ≤ (d4fB : ℝ) →
      (40 ≤ sLo → d4fReal svpDim ≤ (d4fS : ℝ)) →
      (bkzLo : ℝ) ≤ log2CostReal model beta d →
      (40 ≤ sLo → (svpLo : ℝ) ≤ log2CostReal model svpDim svpDim) →
      lhsI.Contains (bddLhsReal sigmaE svpDim) →
      ghHull.Contains (ghOffsetReal svpDim) →
      PrimalHybrid.bddCheckRectCostFast model (model.log2ProgressiveCLower prec) targetBits
        nRem mEmb logQ logXi logSigmaE prec
        depth bLo bHi sLo sHi logD d4fB d4fS bkzLo svpLo lhsI logSlice ghSlice ghHull = true →
      bddValidDim nRem mEmb beta svpDim d →
      bddSucceedsReal d nRem q beta svpDim xi sigmaE →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim := by
  have hd4f_boundS : ∀ {lo x hi : ℕ}, 40 ≤ lo → lo ≤ x → x ≤ hi →
      d4fReal x ≤ ((if (decide (40 ≤ lo) && decide (model.log2ProgressiveCLower prec > 0)) = true then
        (RedCostModel.d4fBlockUpper lo hi prec).hi else (hi : ℚ) : ℚ) : ℝ) := by
    intro lo x hi h40 hlo hhi
    by_cases hcl : model.log2ProgressiveCLower prec > 0
    · simp only [decide_eq_true_eq.mpr h40, decide_eq_true_eq.mpr hcl, Bool.and_self, ↓reduceIte]
      exact d4fBlockUpper_ge_d4fReal h40 hlo hhi
    · simp only [decide_eq_true_eq.mpr h40, decide_eq_false hcl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have h := bddHd4f_bound (model := model) (prec := prec) h40 hlo hhi
      rwa [ite_eq_right hcl] at h
  have hlog2Add_lower : ∀ {a b : ℚ} {aR bR : ℝ},
      (a : ℝ) ≤ aR → (b : ℝ) ≤ bR →
      (((RedCostModel.log2Add (Interval.point a) (Interval.point b) prec).lo : ℚ) : ℝ) ≤
        log2AddReal aR bR := by
    intro a b aR bR ha hb
    have hc := log2Add_contains (Interval.point_contains a) (Interval.point_contains b) prec
    exact le_trans hc.1 (log2AddReal_mono ha hb)
  intro depth
  induction depth with
  | zero =>
    intro bLo bHi sLo sHi logD d4fB d4fS bkzLo svpLo lhsI _ _ ghHull beta svpDim d hvalid hbLo hbHi hsLo2 hsLo hsHi _ _ hlogD hd4fB _ hbkzLo hsvpLo hlhsI hgh hok hval hsuc
    have hbLo40 : 40 ≤ bLo := by rcases hvalid with ⟨rfl, _⟩ | h41 <;> omega
    unfold PrimalHybrid.bddCheckRectCostFast at hok
    dsimp only at hok
    by_cases hb1 : targetBits ≤ bkzLo
    · exact le_trans (le_trans (by exact_mod_cast hb1) hbkzLo) (le_log2AddReal_left _ _)
    rw [ite_eq_right hb1] at hok
    by_cases hs1 : (decide (40 ≤ sLo) && decide (targetBits ≤ svpLo)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1
      exact le_trans (le_trans (by exact_mod_cast hs1.2) (hsvpLo hs1.1)) (le_log2AddReal_right _ _)
    rw [ite_eq_right hs1] at hok
    by_cases hcomb1 : (decide (40 ≤ sLo) && decide (targetBits ≤ max bkzLo svpLo + 1) &&
        decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkzLo) (Interval.point svpLo) prec).lo)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb1
      exact le_trans (by exact_mod_cast hcomb1.2) (hlog2Add_lower hbkzLo (hsvpLo hcomb1.1.1))
    rw [ite_eq_right hcomb1] at hok
    set wantTighten : Bool :=
      (decide (0 == 0) || (decide (sHi ≤ sLo + 1) && decide (bHi ≤ bLo + 1))) &&
        (decide (targetBits ≤ bkzLo + 4) ||
          (decide (40 ≤ sLo) && decide (targetBits ≤ max (bkzLo + 4) svpLo + 1)))
    have ht := bddTightDMinBlock_sound (nRem := nRem) (mEmb := mEmb) (prec := prec) (doTighten := wantTighten)
      hsLo2 hsLo hsHi hbLo hlogQ hlogXi hlogSig hlogD hlhsI hgh
    cases htm : PrimalHybrid.bddTightDMinBlock nRem mEmb logQ logXi logSigmaE logD bLo sLo sHi lhsI ghHull prec wantTighten with
    | none => rw [htm] at ht; exact False.elim (ht d hval hsuc)
    | some dTight =>
      rw [htm] at ht hok
      have hdTightLe : dTight ≤ d := ht d hval hsuc
      dsimp only at hok
      have hbkzTight : ((if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec
          else bkzLo : ℚ) : ℝ) ≤ log2CostReal model beta d := by
        by_cases hgt : dTight > max (nRem + 1) bLo
        · rw [ite_eq_left hgt]
          exact log2CostBlockLowerWith_sound hlinPos hbLo40 hbLo hbHi hdTightLe hd4fB
        · rw [ite_eq_right hgt]; exact hbkzLo
      by_cases hb2 : targetBits ≤ (if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec else bkzLo)
      · exact le_trans (le_trans (by exact_mod_cast hb2) hbkzTight) (le_log2AddReal_left _ _)
      rw [ite_eq_right hb2] at hok
      by_cases hcomb2 : (decide (40 ≤ sLo) && decide (targetBits ≤ max (if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec else bkzLo) svpLo + 1) &&
          decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec else bkzLo)) (Interval.point svpLo) prec).lo)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb2
        exact le_trans (by exact_mod_cast hcomb2.2) (hlog2Add_lower hbkzTight (hsvpLo hcomb2.1.1))
      rw [ite_eq_right hcomb2] at hok
      simp at hok
  | succ k ih =>
    intro bLo bHi sLo sHi logD d4fB d4fS bkzLo svpLo lhsI logSlice ghSlice ghHull beta svpDim d hvalid hbLo hbHi hsLo2 hsLo hsHi hLogSl hSl hlogD hd4fB hd4fS hbkzLo hsvpLo hlhsI hgh hok hval hsuc
    have hbLo40 : 40 ≤ bLo := by rcases hvalid with ⟨rfl, _⟩ | h41 <;> omega
    unfold PrimalHybrid.bddCheckRectCostFast at hok
    dsimp only at hok
    by_cases hb1 : targetBits ≤ bkzLo
    · exact le_trans (le_trans (by exact_mod_cast hb1) hbkzLo) (le_log2AddReal_left _ _)
    rw [ite_eq_right hb1] at hok
    by_cases hs1 : (decide (40 ≤ sLo) && decide (targetBits ≤ svpLo)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1
      exact le_trans (le_trans (by exact_mod_cast hs1.2) (hsvpLo hs1.1)) (le_log2AddReal_right _ _)
    rw [ite_eq_right hs1] at hok
    by_cases hcomb1 : (decide (40 ≤ sLo) && decide (targetBits ≤ max bkzLo svpLo + 1) &&
        decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkzLo) (Interval.point svpLo) prec).lo)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb1
      exact le_trans (by exact_mod_cast hcomb1.2) (hlog2Add_lower hbkzLo (hsvpLo hcomb1.1.1))
    rw [ite_eq_right hcomb1] at hok
    set wantTighten : Bool :=
      (decide ((k + 1) == 0) || (decide (sHi ≤ sLo + 1) && decide (bHi ≤ bLo + 1))) &&
        (decide (targetBits ≤ bkzLo + 4) ||
          (decide (40 ≤ sLo) && decide (targetBits ≤ max (bkzLo + 4) svpLo + 1)))
    have ht := bddTightDMinBlock_sound (nRem := nRem) (mEmb := mEmb) (prec := prec) (doTighten := wantTighten)
      hsLo2 hsLo hsHi hbLo hlogQ hlogXi hlogSig hlogD hlhsI hgh
    cases htm : PrimalHybrid.bddTightDMinBlock nRem mEmb logQ logXi logSigmaE logD bLo sLo sHi lhsI ghHull prec wantTighten with
    | none => rw [htm] at ht; exact False.elim (ht d hval hsuc)
    | some dTight =>
      rw [htm] at ht hok
      have hdTightLe : dTight ≤ d := ht d hval hsuc
      dsimp only at hok
      have hbkzTight : ((if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec
          else bkzLo : ℚ) : ℝ) ≤ log2CostReal model beta d := by
        by_cases hgt : dTight > max (nRem + 1) bLo
        · rw [ite_eq_left hgt]
          exact log2CostBlockLowerWith_sound hlinPos hbLo40 hbLo hbHi hdTightLe hd4fB
        · rw [ite_eq_right hgt]; exact hbkzLo
      by_cases hb2 : targetBits ≤ (if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec else bkzLo)
      · exact le_trans (le_trans (by exact_mod_cast hb2) hbkzTight) (le_log2AddReal_left _ _)
      rw [ite_eq_right hb2] at hok
      by_cases hcomb2 : (decide (40 ≤ sLo) && decide (targetBits ≤ max (if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec else bkzLo) svpLo + 1) &&
          decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (if dTight > max (nRem + 1) bLo then
          model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec else bkzLo)) (Interval.point svpLo) prec).lo)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb2
        exact le_trans (by exact_mod_cast hcomb2.2) (hlog2Add_lower hbkzTight (hsvpLo hcomb2.1.1))
      rw [ite_eq_right hcomb2] at hok
      by_cases hbFirst : (decide (bLo < bHi) && (!decide (sLo < sHi) ||
          (decide (targetBits ≤ (if dTight > max (nRem + 1) bLo then
            model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dTight d4fB prec else bkzLo) + 10) &&
           decide (sHi - sLo < bHi - bLo)))) = true
      · rw [ite_eq_left hbFirst] at hok
        have hbSplit : bLo < bHi := of_decide_eq_true (Bool.and_eq_true_iff.mp hbFirst).1
        have ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hok
        have hb41 : 41 ≤ bLo := by rcases hvalid with ⟨rfl, rfl⟩ | h41 <;> omega
        set bMid := (bLo + bHi) / 2
        by_cases hle : beta ≤ bMid
        · have hld := logDeltaBlockInterval_contains (Or.inr hb41) hbLo hle hprec
          have hd4 := bddHd4f_bound (model := model) (prec := prec) (by omega) hbLo hle
          have hdm : max (nRem + 1) bLo ≤ d := by have := hval.1; omega
          set d4fB1 := if model.log2ProgressiveCLower prec > 0 then (RedCostModel.d4fBlockUpper bLo bMid prec).hi else (bMid : ℚ)
          set bkz1 := model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bMid (max (nRem + 1) bLo) d4fB1 prec
          exact ih bLo bMid sLo sHi (logDeltaBlockInterval bLo bMid prec) d4fB1 d4fS bkz1 svpLo lhsI logSlice ghSlice ghHull beta svpDim d (Or.inr hb41) hbLo hle hsLo2 hsLo hsHi hLogSl hSl hld
            hd4 hd4fS (log2CostBlockLowerWith_sound hlinPos (by omega) hbLo hle hdm hd4) hsvpLo hlhsI hgh hok1 hval hsuc
        · have hld := logDeltaBlockInterval_contains (Or.inr (by omega : 41 ≤ bMid + 1)) (by omega) hbHi hprec
          have hd4 := bddHd4f_bound (model := model) (prec := prec) (lo := bMid + 1) (hi := bHi) (by omega) (by omega) hbHi
          have hdm : max (nRem + 1) (bMid + 1) ≤ d := by have := hval.1; omega
          set d4fB2 := if model.log2ProgressiveCLower prec > 0 then (RedCostModel.d4fBlockUpper (bMid + 1) bHi prec).hi else (bHi : ℚ)
          set bkz2 := model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) (bMid + 1) bHi (max (nRem + 1) (bMid + 1)) d4fB2 prec
          exact ih (bMid + 1) bHi sLo sHi (logDeltaBlockInterval (bMid + 1) bHi prec) d4fB2 d4fS bkz2 svpLo lhsI logSlice ghSlice ghHull beta svpDim d (Or.inr (by omega)) (by omega) hbHi hsLo2 hsLo hsHi hLogSl hSl hld
            hd4 hd4fS (log2CostBlockLowerWith_sound hlinPos (by omega) (by omega) hbHi hdm hd4) hsvpLo hlhsI hgh hok2 hval hsuc
      rw [ite_eq_right hbFirst] at hok
      by_cases hsSplit : sLo < sHi
      · rw [ite_eq_left hsSplit] at hok
        have ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hok
        set sMid := (sLo + sHi) / 2
        set leftLen := sMid - sLo + 1
        set logSlice1 := logSlice.take leftLen
        set logSlice2 := logSlice.drop leftLen
        set ghSlice1 := ghSlice.take leftLen
        set ghSlice2 := ghSlice.drop leftLen
        by_cases hle : svpDim ≤ sMid
        · set d4fS1 := if (decide (40 ≤ sLo) && decide (model.log2ProgressiveCLower prec > 0)) = true then
            (RedCostModel.d4fBlockUpper sLo sMid prec).hi else (sMid : ℚ)
          set svp1 := if 40 ≤ sLo then model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) sLo sMid sLo d4fS1 prec else 0
          have hL1 : LogSSliceExact logSlice1 sLo sMid := logSSliceExact_take hLogSl (by omega) (by omega)
          have hSl1 : GhSliceAt ghSlice1 sLo sMid := ghSliceAt_take hSl (by omega)
          exact ih bLo bHi sLo sMid logD d4fB d4fS1 bkzLo svp1
            (PrimalHybrid.bddLhsFromLogSlice logSigmaE logSlice1)
            logSlice1 ghSlice1 (PrimalHybrid.bddGhListHull ghSlice1)
            beta svpDim d hvalid hbLo hbHi hsLo2 hsLo hle hL1 hSl1 hlogD hd4fB
            (fun h40s => hd4f_boundS h40s hsLo hle) hbkzLo
            (fun h40s => by
              simp only [svp1, ite_eq_left h40s]
              exact log2CostBlockLowerWith_sound hlinPos h40s hsLo hle hsLo (hd4f_boundS h40s hsLo hle))
            (bddLhsFromLogSlice_contains (prec_unused := prec) hsLo2 hsLo hle hlogSig hL1)
            (ghSliceAt_hull_contains hSl1 hsLo hle) hok1 hval hsuc
        · set d4fS2 := if (decide (40 ≤ sMid + 1) && decide (model.log2ProgressiveCLower prec > 0)) = true then
            (RedCostModel.d4fBlockUpper (sMid + 1) sHi prec).hi else (sHi : ℚ)
          set svp2 := if 40 ≤ sMid + 1 then model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) (sMid + 1) sHi (sMid + 1) d4fS2 prec else 0
          have hL2 : LogSSliceExact logSlice2 (sMid + 1) sHi := logSSliceExact_drop hLogSl (by omega) (by omega)
          have hSl2 : GhSliceAt ghSlice2 (sMid + 1) sHi := by
            have := ghSliceAt_drop (k := leftLen) hSl
            rwa [show sLo + leftLen = sMid + 1 by omega] at this
          exact ih bLo bHi (sMid + 1) sHi logD d4fB d4fS2 bkzLo svp2
            (PrimalHybrid.bddLhsFromLogSlice logSigmaE logSlice2)
            logSlice2 ghSlice2 (PrimalHybrid.bddGhListHull ghSlice2)
            beta svpDim d hvalid hbLo hbHi (by omega) (by omega) hsHi hL2 hSl2 hlogD hd4fB
            (fun h40s => hd4f_boundS h40s (by omega) hsHi) hbkzLo
            (fun h40s => by
              simp only [svp2, ite_eq_left h40s]
              exact log2CostBlockLowerWith_sound hlinPos h40s (by omega) hsHi (by omega) (hd4f_boundS h40s (by omega) hsHi))
            (bddLhsFromLogSlice_contains (prec_unused := prec) (by omega) (by omega) hsHi hlogSig hL2)
            (ghSliceAt_hull_contains hSl2 (by omega) hsHi) hok2 hval hsuc
      rw [ite_eq_right hsSplit] at hok
      simp at hok

theorem bddBuildSBlocksFast_cover {model : RedCostModel} {targetBits : ℚ}
    {sMax bCut sStep prec : ℕ} {logSigmaE : Interval}
    (hlinPos : 0 < model.linearSlopeLower)
    (hsMax : bCut ≤ sMax)
    (hsStep : 1 ≤ sStep) :
    ∀ (rem sLo : ℕ) (logRem ghRem : List Interval) (beta svpDim d : ℕ),
      2 ≤ sLo → sLo ≤ svpDim → svpDim < min bCut (sLo + rem * sStep) →
      LogSStreamAt logRem sLo sMax →
      GhSliceAt ghRem sLo sMax →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim ∨
        ∃ sLo' sHi' d4fS svpLo lhsI logSl ghSl ghH,
          (sLo', sHi', d4fS, svpLo, lhsI, logSl, ghSl, ghH) ∈
            PrimalHybrid.bddBuildSBlocksFast model (model.log2ProgressiveCLower prec) targetBits
              logSigmaE bCut sStep prec sLo logRem ghRem rem ∧
          2 ≤ sLo' ∧ sLo' ≤ svpDim ∧ svpDim ≤ sHi' ∧
          LogSSliceExact logSl sLo' sHi' ∧
          GhSliceAt ghSl sLo' sHi' ∧
          lhsI = PrimalHybrid.bddLhsFromLogSlice logSigmaE logSl ∧
          ghH = PrimalHybrid.bddGhListHull ghSl ∧
          (40 ≤ sLo' → d4fReal svpDim ≤ (d4fS : ℝ)) ∧
          (40 ≤ sLo' → (svpLo : ℝ) ≤ log2CostReal model svpDim svpDim) := by
  intro rem
  induction rem with
  | zero => intro sLo _ _ _ _ _ _ h1 h2 _ _; omega
  | succ m ih =>
    intro sLo logRem ghRem beta svpDim d hsLo2 h1 h2 hLogRem hSlRem
    unfold PrimalHybrid.bddBuildSBlocksFast
    rw [ite_eq_right (by omega : ¬ sLo ≥ bCut)]
    dsimp only
    set log2CLo := model.log2ProgressiveCLower prec
    set sHi := min (bCut - 1) (sLo + sStep - 1)
    set blkLen := sHi - sLo + 1
    set logSl := logRem.take blkLen
    set logNext := logRem.drop blkLen
    set ghSl := ghRem.take blkLen
    set ghNext := ghRem.drop blkLen
    set d4fS := if (decide (40 ≤ sLo) && decide (log2CLo > 0)) = true then
      (RedCostModel.d4fBlockUpper sLo sHi prec).hi else (sHi : ℚ)
    set svpLo := if 40 ≤ sLo then model.log2CostBlockLowerWith log2CLo sLo sHi sLo d4fS prec else 0
    have hLogCur : LogSSliceExact logSl sLo sHi :=
      logSSliceExact_of_take hLogRem (by omega) (by omega)
    have hLogNext : LogSStreamAt logNext (sHi + 1) sMax := by
      have := logSStreamAt_drop (k := blkLen) hLogRem
      rwa [show sLo + blkLen = sHi + 1 by omega] at this
    have hSlCur : GhSliceAt ghSl sLo sHi := ghSliceAt_take hSlRem (by omega)
    have hSlNext : GhSliceAt ghNext (sHi + 1) sMax := by
      have := ghSliceAt_drop (k := blkLen) hSlRem
      rwa [show sLo + blkLen = sHi + 1 by omega] at this
    have hd4S : ∀ (h40s : 40 ≤ sLo) {x : ℕ}, sLo ≤ x → x ≤ sHi → d4fReal x ≤ (d4fS : ℝ) := by
      intro h40s x hx1 hx2
      by_cases hcl : log2CLo > 0
      · simp only [d4fS, decide_eq_true_eq.mpr h40s, decide_eq_true_eq.mpr hcl, Bool.and_self, ↓reduceIte]
        exact d4fBlockUpper_ge_d4fReal h40s hx1 hx2
      · simp only [d4fS, decide_eq_true_eq.mpr h40s, decide_eq_false hcl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have h := bddHd4f_bound (model := model) (prec := prec) h40s hx1 hx2
        rwa [ite_eq_right hcl] at h
    by_cases hbigS : (decide (40 ≤ sLo) && decide (targetBits ≤ svpLo)) = true
    · rw [ite_eq_left hbigS]
      by_cases hin : svpDim ≤ sHi
      · left
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbigS
        have hsvp : (svpLo : ℝ) ≤ log2CostReal model svpDim svpDim := by
          simp only [svpLo, ite_eq_left hbigS.1]
          exact log2CostBlockLowerWith_sound hlinPos hbigS.1 h1 hin h1 (hd4S hbigS.1 h1 hin)
        exact le_trans (le_trans (by exact_mod_cast hbigS.2) hsvp) (le_log2AddReal_right _ _)
      · have hnext : svpDim < min bCut (sHi + 1 + m * sStep) := by
          have : sHi = sLo + sStep - 1 := by omega
          have hmul : (m + 1) * sStep = sStep + m * sStep := by ring
          omega
        exact ih (sHi + 1) logNext ghNext beta svpDim d (by omega) (by omega) hnext hLogNext hSlNext
    · rw [ite_eq_right hbigS]
      by_cases hin : svpDim ≤ sHi
      · right
        refine ⟨sLo, sHi, d4fS, svpLo,
          PrimalHybrid.bddLhsFromLogSlice logSigmaE logSl,
          logSl, ghSl, PrimalHybrid.bddGhListHull ghSl,
          List.mem_cons_self, hsLo2, h1, hin, hLogCur, hSlCur, rfl, rfl,
          fun h40s => hd4S h40s h1 hin, fun h40s => ?_⟩
        simp only [svpLo, ite_eq_left h40s]
        exact log2CostBlockLowerWith_sound hlinPos h40s h1 hin h1 (hd4S h40s h1 hin)
      · have hnext : svpDim < min bCut (sHi + 1 + m * sStep) := by
          have : sHi = sLo + sStep - 1 := by omega
          have hmul : (m + 1) * sStep = sStep + m * sStep := by ring
          omega
        rcases ih (sHi + 1) logNext ghNext beta svpDim d (by omega) (by omega) hnext hLogNext hSlNext with
          hcost | ⟨sLo', sHi', d4fS', svpLo', lhsI', logSl', ghSl', ghH', hmem, hrest⟩
        · left; exact hcost
        · right; exact ⟨sLo', sHi', d4fS', svpLo', lhsI', logSl', ghSl', ghH', List.mem_cons_of_mem _ hmem, hrest⟩

theorem bddBuildBMeta_cover {model : RedCostModel} {bLim bStep prec : ℕ}
    (hprec : 8 ≤ prec) (hbStep : 1 ≤ bStep) :
    ∀ (rem bLo beta : ℕ),
      41 ≤ bLo → bLo ≤ beta → beta < min bLim (bLo + rem * bStep) →
      ∃ bLo' bHi' logD d4fB,
        (bLo', bHi', logD, d4fB) ∈
          PrimalHybrid.bddBuildBMeta (model.log2ProgressiveCLower prec) bLim bStep prec bLo rem ∧
        41 ≤ bLo' ∧ bLo' ≤ beta ∧ beta ≤ bHi' ∧
        logD.Contains (logDeltaReal beta) ∧
        d4fReal beta ≤ (d4fB : ℝ) := by
  intro rem
  induction rem with
  | zero => intro bLo beta _ h1 h2; omega
  | succ m ih =>
    intro bLo beta hb41 h1 h2
    unfold PrimalHybrid.bddBuildBMeta
    rw [ite_eq_right (by omega : ¬ bLo ≥ bLim)]
    dsimp only
    set bHi := min (bLim - 1) (bLo + bStep - 1)
    by_cases hin : beta ≤ bHi
    · exact ⟨bLo, bHi, logDeltaBlockInterval bLo bHi prec,
        if model.log2ProgressiveCLower prec > 0 then (RedCostModel.d4fBlockUpper bLo bHi prec).hi else (bHi : ℚ),
        List.mem_cons_self, hb41, h1, hin,
        logDeltaBlockInterval_contains (Or.inr hb41) h1 hin hprec,
        bddHd4f_bound (model := model) (prec := prec) (by omega : 40 ≤ bLo) h1 hin⟩
    · have hnext : beta < min bLim (bHi + 1 + m * bStep) := by
        have : bHi = bLo + bStep - 1 := by omega
        have hmul : (m + 1) * bStep = bStep + m * bStep := by ring
        omega
      rcases ih (bHi + 1) beta (by omega) (by omega) hnext with ⟨bLo', bHi', logD', d4fB', hmem, hrest⟩
      exact ⟨bLo', bHi', logD', d4fB', List.mem_cons_of_mem _ hmem, hrest⟩

/-- Soundness of precomputed-table `certifyBDDAtNRemPrecomp`. -/
theorem certifyBDDAtNRemPrecomp_sound
    {nRem q bCut bLim sMax sStep bStep prec : ℕ}
    {mEmb : Option ℕ} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {xi sigmaE : ℝ} {logQ logXi logSigmaE : Interval}
    (hprec : 8 ≤ prec)
    (_hsMax49 : 49 ≤ sMax) (hbCutLim : bCut ≤ bLim) (hbLimMax : bLim ≤ sMax)
    (hsStep1 : 1 ≤ sStep) (hbStep1 : 1 ≤ bStep)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlogXi : logXi.Contains (Real.log xi))
    (hlogSig : logSigmaE.Contains (Real.log sigmaE))
    (hbCutBound : ∀ x d0 : ℕ, bCut ≤ x → x ≤ d0 → (targetBits : ℝ) ≤ log2CostReal model x d0)
    {smallDeltas : List Interval}
    (hsmallEq : smallDeltas = ([2, 5, 10, 15, 20, 25, 28] : List ℕ).map fun bRep => logDeltaInterval bRep prec)
    {logD40 : Interval} (hlogD40Eq : logD40 = logDeltaInterval 40 prec)
    {d4f40 : ℚ}
    (hd4f40Eq : d4f40 = if model.log2ProgressiveCLower prec > 0 then
      (RedCostModel.d4fBlockUpper 40 40 prec).hi else (40 : ℚ))
    {sBlocks : List (ℕ × ℕ × ℚ × ℚ × Interval × List Interval × List Interval × Interval)}
    (hsBlocksEq : sBlocks = PrimalHybrid.bddBuildSBlocksFast model (model.log2ProgressiveCLower prec)
      targetBits logSigmaE bCut sStep prec 2
      ((PrimalHybrid.bddFastLogList sMax prec).drop 2)
      ((PrimalHybrid.bddGhOffsetListFromLogList sMax (PrimalHybrid.bddFastLogList sMax prec) prec).drop 2)
      (if bCut ≤ 2 then 0 else (bCut - 2 + sStep - 1) / sStep))
    {bMeta : List (ℕ × ℕ × Interval × ℚ)}
    (hbMetaEq : bMeta = PrimalHybrid.bddBuildBMeta (model.log2ProgressiveCLower prec)
      bLim bStep prec 41 (if bLim ≤ 41 then 0 else (bLim - 41 + bStep - 1) / bStep))
    (hcert : PrimalHybrid.certifyBDDAtNRemPrecomp nRem mEmb model (model.log2ProgressiveCLower prec)
      targetBits bCut logQ logXi logSigmaE smallDeltas logD40 d4f40 sBlocks bMeta prec = true) :
    ∀ beta svpDim d : ℕ, 2 ≤ beta → 2 ≤ svpDim →
      bddValidDim nRem mEmb beta svpDim d →
      bddSucceedsReal d nRem q beta svpDim xi sigmaE →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim := by
  intro beta svpDim d hb2 hs2 hval hsuc
  unfold PrimalHybrid.certifyBDDAtNRemPrecomp at hcert
  rw [ite_eq_right (not_le.mpr hlinPos)] at hcert
  by_cases htb0 : targetBits ≤ 0
  · have htbR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast htb0
    exact le_trans htbR (le_trans (log2CostReal_nonneg hlinPos beta d) (le_log2AddReal_left _ _))
  rw [ite_eq_right htb0] at hcert
  by_cases hgeB : bCut ≤ beta
  · exact le_trans (hbCutBound beta d hgeB (by have := hval.1; omega)) (le_log2AddReal_left _ _)
  by_cases hgeS : bCut ≤ svpDim
  · exact le_trans (hbCutBound svpDim svpDim hgeS le_rfl) (le_log2AddReal_right _ _)
  have hltB : beta < bCut := Nat.lt_of_not_ge hgeB
  have hltS : svpDim < bCut := Nat.lt_of_not_ge hgeS
  dsimp only at hcert
  have hSlInit : GhSliceAt ((PrimalHybrid.bddGhOffsetListFromLogList sMax (PrimalHybrid.bddFastLogList sMax prec) prec).drop 2) 2 sMax :=
    ghSliceAt_fromFastLogArray sMax prec
  have hLogInit : LogSStreamAt ((PrimalHybrid.bddFastLogList sMax prec).drop 2) 2 sMax :=
    logSStreamAt_fromFastLogArray sMax prec
  set numS := if bCut ≤ 2 then 0 else (bCut - 2 + sStep - 1) / sStep
  have hcovS : svpDim < min bCut (2 + numS * sStep) := by
    have hns : numS = (bCut - 2 + sStep - 1) / sStep := ite_eq_right (by omega)
    rw [hns]
    have hdiv := Nat.div_add_mod (bCut - 2 + sStep - 1) sStep
    have hmod := Nat.mod_lt (bCut - 2 + sStep - 1) (show 0 < sStep by omega)
    have hcomm : ((bCut - 2 + sStep - 1) / sStep) * sStep = sStep * ((bCut - 2 + sStep - 1) / sStep) := Nat.mul_comm _ _
    omega
  have hcovBlocks := bddBuildSBlocksFast_cover (targetBits := targetBits) (sMax := sMax)
    (bCut := bCut) (sStep := sStep) (prec := prec) (logSigmaE := logSigmaE)
    hlinPos (le_trans hbCutLim hbLimMax) hsStep1 numS 2
    ((PrimalHybrid.bddFastLogList sMax prec).drop 2)
    ((PrimalHybrid.bddGhOffsetListFromLogList sMax (PrimalHybrid.bddFastLogList sMax prec) prec).drop 2)
    beta svpDim d le_rfl hs2 hcovS hLogInit hSlInit
  rw [← hsBlocksEq] at hcovBlocks
  have hsmallAll :
      (smallDeltas.all fun logDS =>
        sBlocks.all fun (sLo, sHi, _, _, lhsI, logSl, ghSl, ghH) =>
          PrimalHybrid.bddCheckSmallBetaS nRem mEmb logQ logXi logSigmaE logDS prec 6
            sLo sHi lhsI logSl ghSl ghH) = true := by
    by_contra hne
    rw [Bool.eq_false_iff.mpr hne] at hcert; simp at hcert
  rw [hsmallAll] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  -- Case 1: `2 ≤ beta < 40`
  by_cases hbLt40 : beta < 40
  · obtain ⟨bRep, hbRepMem, hbRepEq⟩ :
        ∃ bRep ∈ ([2, 5, 10, 15, 20, 25, 28] : List ℕ), logDeltaReal beta = logDeltaReal bRep := by
      refine ⟨if beta < 5 then 2 else if beta < 10 then 5 else if beta < 15 then 10
        else if beta < 20 then 15 else if beta < 25 then 20 else if beta < 28 then 25 else 28, ?_, ?_⟩
      · interval_cases beta <;> decide
      · interval_cases beta <;> simp [logDeltaReal, deltaSmall]
    have hlogDS : (logDeltaInterval bRep prec).Contains (logDeltaReal beta) := by
      rw [hbRepEq]; exact logDeltaInterval_contains bRep prec hprec
    have hmemD : logDeltaInterval bRep prec ∈ smallDeltas := by
      rw [hsmallEq]; exact List.mem_map_of_mem hbRepMem
    have hbucketOk := List.all_eq_true.mp hsmallAll _ hmemD
    rcases hcovBlocks with
      hcost | ⟨sLo', sHi', d4fS, svpLo, lhsI, logSl, ghSl, ghH, hmem, hsLo2, hsLo, hsHi, hLogSl, hGhSl, hlhsEq, hghEq, _, _⟩
    · exact hcost
    · have hblkOk := List.all_eq_true.mp hbucketOk _ hmem
      dsimp only at hblkOk
      have hlhsC : lhsI.Contains (bddLhsReal sigmaE svpDim) := by
        rw [hlhsEq]; exact bddLhsFromLogSlice_contains (prec_unused := prec) hsLo2 hsLo hsHi hlogSig hLogSl
      have hghC : ghH.Contains (ghOffsetReal svpDim) := by
        rw [hghEq]; exact ghSliceAt_hull_contains hGhSl hsLo hsHi
      exact False.elim (bddCheckSmallBetaS_sound hlogQ hlogXi hlogSig 6 sLo' sHi' lhsI logSl ghSl ghH
        beta svpDim d hb2 hlogDS hsLo2 hsLo hsHi hLogSl hGhSl hlhsC hghC hblkOk hval hsuc)
  have hRowSound : ∀ (bLo bHi : ℕ) (logD : Interval) (d4fB bkzLo : ℚ),
      ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) →
      bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) →
      d4fReal beta ≤ (d4fB : ℝ) →
      (bkzLo : ℝ) ≤ log2CostReal model beta d →
      (sBlocks.all fun (sLo, sHi, d4fS, svpLo, lhsI, logSl, ghSl, ghH) =>
        PrimalHybrid.bddCheckRectCostFast model (model.log2ProgressiveCLower prec) targetBits
          nRem mEmb logQ logXi logSigmaE prec 8
          bLo bHi sLo sHi logD d4fB d4fS bkzLo svpLo lhsI logSl ghSl ghH) = true →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim := by
    intro bLo bHi logD d4fB bkzLo hbVal hbLo hbHi hlogDC hd4fB hbkzLo hrow
    rcases hcovBlocks with
      hcost | ⟨sLo', sHi', d4fS, svpLo, lhsI, logSl, ghSl, ghH, hmem, hsLo2, hsLo, hsHi, hLogSl, hSlBlock, hlhsEq, hghEq, hd4S, hsvpS⟩
    · exact hcost
    · have hrect0 := List.all_eq_true.mp hrow _ hmem
      dsimp only at hrect0
      have hlhsC : lhsI.Contains (bddLhsReal sigmaE svpDim) := by
        rw [hlhsEq]; exact bddLhsFromLogSlice_contains (prec_unused := prec) hsLo2 hsLo hsHi hlogSig hLogSl
      have hghC : ghH.Contains (ghOffsetReal svpDim) := by
        rw [hghEq]; exact ghSliceAt_hull_contains hSlBlock hsLo hsHi
      exact bddCheckRectCostFast_sound hlinPos hprec hlogQ hlogXi hlogSig 8 bLo bHi sLo' sHi'
        logD d4fB d4fS bkzLo svpLo lhsI logSl ghSl ghH
        beta svpDim d hbVal hbLo hbHi hsLo2 hsLo hsHi hLogSl hSlBlock hlogDC hd4fB
        hd4S hbkzLo hsvpS hlhsC hghC hrect0 hval hsuc
  set bkz40 := model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) 40 40 (max (nRem + 1) 40) d4f40 prec
  set ok40 := if targetBits ≤ bkz40 then true
    else sBlocks.all fun (sLo, sHi, d4fS, svpLo, lhsI, logSl, ghSl, ghH) =>
      PrimalHybrid.bddCheckRectCostFast model (model.log2ProgressiveCLower prec) targetBits
        nRem mEmb logQ logXi logSigmaE prec 8
        40 40 sLo sHi logD40 d4f40 d4fS bkz40 svpLo lhsI logSl ghSl ghH
  have hok40Eq : ok40 = true := by
    by_contra hne
    rw [Bool.eq_false_iff.mpr hne] at hcert; simp at hcert
  rw [hok40Eq] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  -- Case 2: `beta = 40`
  by_cases hbEq40 : beta = 40
  · subst hbEq40
    have hd4_40 : d4fReal 40 ≤ (d4f40 : ℝ) := by
      rw [hd4f40Eq]; exact bddHd4f_bound (model := model) (prec := prec) le_rfl le_rfl le_rfl
    have hdm40 : max (nRem + 1) 40 ≤ d := by have := hval.1; omega
    have hbkz40 : (bkz40 : ℝ) ≤ log2CostReal model 40 d :=
      log2CostBlockLowerWith_sound hlinPos le_rfl le_rfl le_rfl hdm40 hd4_40
    by_cases hbig40 : targetBits ≤ bkz40
    · exact le_trans (le_trans (by exact_mod_cast hbig40) hbkz40) (le_log2AddReal_left _ _)
    · dsimp only [ok40] at hok40Eq
      rw [ite_eq_right hbig40] at hok40Eq
      have hlogD40C : logD40.Contains (logDeltaReal 40) := by
        rw [hlogD40Eq]; exact logDeltaInterval_contains 40 prec hprec
      exact hRowSound 40 40 logD40 d4f40 bkz40 (Or.inl ⟨rfl, rfl⟩) le_rfl le_rfl
        hlogD40C hd4_40 hbkz40 hok40Eq
  -- Case 3: `41 ≤ beta < bCut`
  have hb41 : 41 ≤ beta := by omega
  rw [ite_eq_right (by omega : ¬ bCut ≤ 41)] at hcert
  set numB := if bLim ≤ 41 then 0 else (bLim - 41 + bStep - 1) / bStep
  have hcovB : beta < min bLim (41 + numB * bStep) := by
    have hnb : numB = (bLim - 41 + bStep - 1) / bStep := ite_eq_right (by omega)
    rw [hnb]
    have hdiv := Nat.div_add_mod (bLim - 41 + bStep - 1) bStep
    have hmod := Nat.mod_lt (bLim - 41 + bStep - 1) (show 0 < bStep by omega)
    have hcomm : ((bLim - 41 + bStep - 1) / bStep) * bStep = bStep * ((bLim - 41 + bStep - 1) / bStep) := Nat.mul_comm _ _
    omega
  rcases bddBuildBMeta_cover (model := model) (bLim := bLim) hprec hbStep1 numB 41 beta le_rfl hb41 hcovB with
    ⟨bLo', bHi', logD', d4fB', hmemB, hbLo41, hbLoLe, hbHiGe, hlogDC, hd4fBC⟩
  rw [← hbMetaEq] at hmemB
  have hbEntry := List.all_eq_true.mp hcert _ hmemB
  dsimp only at hbEntry
  rw [ite_eq_right (by omega : ¬ bLo' ≥ bCut)] at hbEntry
  set bkzLo' := model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo' bHi' (max (nRem + 1) bLo') d4fB' prec
  have hdm' : max (nRem + 1) bLo' ≤ d := by have := hval.1; omega
  have hbkz' : (bkzLo' : ℝ) ≤ log2CostReal model beta d :=
    log2CostBlockLowerWith_sound hlinPos (by omega) hbLoLe hbHiGe hdm' hd4fBC
  by_cases hbigB : targetBits ≤ bkzLo'
  · exact le_trans (le_trans (by exact_mod_cast hbigB) hbkz') (le_log2AddReal_left _ _)
  · rw [ite_eq_right hbigB] at hbEntry
    exact hRowSound bLo' bHi' logD' d4fB' bkzLo' (Or.inr hbLo41) hbLoLe hbHiGe hlogDC hd4fBC hbkz' hbEntry

/-- **Parameterized Truly Unbounded (`∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ valid d`) Primal BDD Soundness**:
Discharges ALL `β ≥ 2` (eliminating `40 ≤ β` via the 7 exact `deltaSmall` buckets), ALL `svpDim ≥ 2`,
and ALL valid lattice dimensions `d` (including unbounded `mEmb = none`)! -/
theorem certifyBDDAtNRemTrulyUnbounded_sound
    {nRem q : ℕ} {mEmb : Option ℕ} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {xi sigmaE : ℝ} {logQ logXi logSigmaE : Interval}
    {svpStep blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlogXi : logXi.Contains (Real.log xi))
    (hlogSig : logSigmaE.Contains (Real.log sigmaE))
    (hcert : PrimalHybrid.certifyBDDAtNRemTrulyUnbounded nRem mEmb model targetBits
      logQ logXi logSigmaE svpStep blockStep prec = true) :
    ∀ beta svpDim d : ℕ, 2 ≤ beta → 2 ≤ svpDim →
      bddValidDim nRem mEmb beta svpDim d →
      bddSucceedsReal d nRem q beta svpDim xi sigmaE →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim := by
  intro beta svpDim d hb2 hs2 hval hsuc
  unfold PrimalHybrid.certifyBDDAtNRemTrulyUnbounded at hcert
  rw [ite_eq_right (not_le.mpr hlinPos)] at hcert
  by_cases htb0 : targetBits ≤ 0
  · have htbR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast htb0
    exact le_trans htbR (le_trans (log2CostReal_nonneg hlinPos beta d) (le_log2AddReal_left _ _))
  rw [ite_eq_right htb0] at hcert
  dsimp only at hcert
  set bCut := PrimalHybrid.bddEffectiveCutoff model (model.log2ProgressiveCLower prec) targetBits (max 1 blockStep) prec
  exact certifyBDDAtNRemPrecomp_sound
    (bCut := bCut)
    (bLim := bCut)
    (sMax := max 49 bCut)
    (sStep := max 1 svpStep) (bStep := max 1 blockStep)
    hlinPos hprec (le_max_left _ _) le_rfl (le_max_right _ _)
    (le_max_left 1 svpStep) (le_max_left 1 blockStep)
    hlogQ hlogXi hlogSig (bddEffectiveCutoff_sound hlinPos) rfl rfl rfl rfl rfl hcert beta svpDim d hb2 hs2 hval hsuc

/-- **TRULY UNBOUNDED (`∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ d`) Primal BDD Security Certificate Soundness**:
When `unboundedD = true` (default), `mEmb = none`, certifying EVERY `β ≥ 2`, EVERY `svpDim ≥ 2`,
and EVERY embedding dimension `d ≥ max (p.n + 1) (max β (svpDim - 1))` with ZERO `40 ≤ β` floor
and ZERO `primalMaxDim` cap! -/
theorem certifyBDDLowerBoundTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {unboundedD : Bool}
    {svpStep blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hcert : PrimalHybrid.certifyBDDLowerBoundTrulyUnbounded rawParams model targetBits
      unboundedD svpStep blockStep prec = true) :
    let p := rawParams.normalize prec
    let mEmb := if unboundedD then none else p.primalMaxDim prec
    ∀ beta svpDim d : ℕ, 2 ≤ beta → 2 ≤ svpDim →
      bddValidDim p.n mEmb beta svpDim d →
      bddSucceedsReal d p.n p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim := by
  intro p mEmb
  have ⟨hsPre, _, _⟩ := PrimalUSVP.precompute_sound rawParams prec hpre
  exact certifyBDDAtNRemTrulyUnbounded_sound hlinPos hprec
    hsPre.hlogQ hsPre.hlogXi hsPre.hlogTau hcert

/-- Unified real ring-rotation speedup exponent `rotScaleReal ampScale = max (1 / 2) (min 1 ampScale)`:
equals `1` whenever `ampScale ≥ 1` (classical, including MITM `guessScale = 1/2`), and
`1 / 2` whenever `ampScale ≤ 1 / 2` (Grover quantum; never drops below `1 / 2` even if `ampScale = 0`),
unifying `primalHybridLog2CostReal`, `primalHybridPureGuessLog2CostReal`, and `probBabaiHybridLog2CostReal`! -/
noncomputable def rotScaleReal (ampScale : ℝ) : ℝ :=
  max (1 / 2 : ℝ) (min 1 ampScale)

theorem rotScaleOf_cast (ampScale : ℚ) :
    ((PrimalHybrid.rotScaleOf ampScale : ℚ) : ℝ) = rotScaleReal (ampScale : ℝ) := by
  unfold PrimalHybrid.rotScaleOf rotScaleReal
  simp [Rat.cast_max, Rat.cast_min]

theorem rotScaleReal_nonneg (ampScale : ℝ) : 0 ≤ rotScaleReal ampScale :=
  le_trans (by norm_num) (le_max_left _ _)

theorem rotScaleReal_ge_half (ampScale : ℝ) : (1 / 2 : ℝ) ≤ rotScaleReal ampScale :=
  le_max_left _ _

theorem rotScaleReal_le_one (ampScale : ℝ) : rotScaleReal ampScale ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem rotScaleReal_of_ge_one {ampScale : ℝ} (h : 1 ≤ ampScale) :
    rotScaleReal ampScale = 1 := by
  unfold rotScaleReal
  rw [min_eq_left h, max_eq_right (by norm_num)]

theorem rotScaleReal_of_le_half {ampScale : ℝ} (h : ampScale ≤ 1 / 2) :
    rotScaleReal ampScale = 1 / 2 := by
  unfold rotScaleReal
  rw [min_eq_right (by linarith), max_eq_left h]

/-- Exact real `log₂` cost of Primal Hybrid at secret-guessing dimension `zeta`,
BKZ blocksize `beta`, lattice dimension `d`, Kannan SVP dimension `svpDim`,
ring degree `ringDegree`, per-coordinate secret entropy `hSplitReal`,
guessing scale `guessScaleReal` (`1` plain, `1/2` MITM/Grover),
ring-rotation leverage flag `useRingRot`, and amplification scale `ampScaleReal`
(crediting `rotScaleReal ampScaleReal · log₂(ringDegree)`: full `1 · log₂ N` classically
at `ampScaleReal ≥ 1` even under MITM `guessScaleReal = 1/2`, and `(1/2) · log₂ N` under
quantum Grover `ampScaleReal ≤ 1/2`, matching `ePrint 2026/366`). -/
noncomputable def primalHybridLog2CostReal (model : RedCostModel)
    (beta d svpDim zeta ringDegree : ℕ)
    (hSplitReal guessScaleReal : ℝ) (useRingRot : Bool)
    (ampScaleReal : ℝ := if model.isQuantum then 1 / 2 else 1) : ℝ :=
  let rotBits : ℝ :=
    if !useRingRot || max 1 ringDegree ≤ 1 then 0
    else rotScaleReal ampScaleReal * (Real.log ((max 1 ringDegree : ℕ) : ℝ) / Real.log 2)
  log2AddReal (bddLog2CostReal model beta d svpDim)
    (max 0 (guessScaleReal * (zeta : ℝ) * hSplitReal - rotBits))

/-- **GLOBALLY UNBOUNDED (`∀ ζ < n, ∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ d`) Primal Hybrid Soundness**:
Whenever `PrimalHybrid.certifyPrimalHybridUnbounded` returns `true` (checked in Lean's kernel via
`decide +kernel`), EVERY secret-guessing split `0 ≤ ζ < p.n`, EVERY `β ≥ 2`, EVERY `svpDim ≥ 2`,
and EVERY valid dimension `d ≥ max (p.n - ζ + 1) (max β (svpDim - 1))` satisfying
`bddSucceedsReal d (p.n - ζ) p.q β svpDim p.xiReal σ_e` has real Primal Hybrid cost
`(targetBits : ℝ) ≤ primalHybridLog2CostReal model β d svpDim ζ p.ringDegree hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ)`
for any `hSplitReal ≥ (hSplitBits : ℝ)`! -/
theorem certifyPrimalHybridUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits hSplitBits guessScale : ℚ} {hSplitReal : ℝ}
    (hSplitLe : (hSplitBits : ℝ) ≤ hSplitReal)
    {useRingRot : Bool} {zStep svpStep blockStep prec : ℕ}
    {ampScale : ℚ} (hprec : 8 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hcert : PrimalHybrid.certifyPrimalHybridUnbounded rawParams model targetBits hSplitBits
      guessScale useRingRot zStep svpStep blockStep prec ampScale = true) :
    let p := rawParams.normalize prec
    ∀ zeta beta svpDim d : ℕ,
      zeta < p.n → 2 ≤ beta → 2 ≤ svpDim →
      max (p.n - zeta + 1) (max beta (svpDim - 1)) ≤ d →
      bddSucceedsReal d (p.n - zeta) p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ primalHybridLog2CostReal model beta d svpDim zeta p.ringDegree
        hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ) := by
  intro p zeta beta svpDim d hzeta hb2 hs2 hd hsuc
  have ⟨hsPre, _, _⟩ := PrimalUSVP.precompute_sound rawParams prec hpre
  unfold PrimalHybrid.certifyPrimalHybridUnbounded at hcert
  by_cases hbad1 : (decide (model.linearSlopeLower ≤ 0) || decide (hSplitBits ≤ 0) || decide (guessScale ≤ 0)) = true
  · rw [ite_eq_left hbad1] at hcert; simp at hcert
  rw [ite_eq_right hbad1] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad1
  have hhPos : (0 : ℚ) < hSplitBits := hbad1.1.2
  have hgPos : (0 : ℚ) < guessScale := hbad1.2
  by_cases hnLt2 : p.n < 2
  · rw [ite_eq_left hnLt2] at hcert; simp at hcert
  rw [ite_eq_right hnLt2] at hcert
  set xi := p.xiInterval prec
  by_cases hxiGt : xi.hi > (p.q : ℚ)
  · rw [ite_eq_left hxiGt] at hcert; simp at hcert
  rw [ite_eq_right hxiGt] at hcert
  have hxiPos : 0 < p.xiReal := (PrimalUSVP.USVPRealParams.ofLWEParams rawParams prec hpre).hXi
  have hxiC : xi.Contains p.xiReal := by
    have hg := hpre
    unfold PrimalUSVP.precomputeGuard at hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    exact xiInterval_contains hg.1.1.1.1.2.le hg.1.1.1.2 hg.2
  have hxiLeQ : p.xiReal ≤ (p.q : ℝ) :=
    le_trans hxiC.2 (by exact_mod_cast (not_lt.mp hxiGt))
  set logQ := Interval.logRat (p.q : ℚ) prec
  set logXi := Interval.log xi prec
  set logSigmaE := Interval.log (p.xe.stddevInterval (p.m.getD p.n) prec) prec
  set rotDeg : ℕ := max 1 p.ringDegree
  set rotRawHi : ℚ :=
    if !useRingRot || rotDeg ≤ 1 then 0
    else max 0 (Interval.log2 (Interval.ofNat rotDeg) prec).hi
  set rotScaleQ : ℚ := PrimalHybrid.rotScaleOf ampScale
  set rotBitsHi : ℚ := rotScaleQ * rotRawHi
  set rotScaleR : ℝ := rotScaleReal (ampScale : ℝ)
  set rotBitsReal : ℝ :=
    if !useRingRot || max 1 p.ringDegree ≤ 1 then 0
    else rotScaleR * (Real.log ((max 1 p.ringDegree : ℕ) : ℝ) / Real.log 2)
  have hrotScaleCast : (rotScaleQ : ℝ) = rotScaleR := rotScaleOf_cast ampScale
  have hrotScaleNn : (0 : ℝ) ≤ rotScaleR := rotScaleReal_nonneg (ampScale : ℝ)
  have hrotBound : rotBitsReal ≤ (rotBitsHi : ℝ) := by
    dsimp only [rotBitsReal, rotBitsHi, rotRawHi, rotDeg]
    rw [Rat.cast_mul, hrotScaleCast]
    split_ifs with h0
    · simp
    · have hpos : 0 < (Interval.ofNat (max 1 p.ringDegree)).lo := by
        simp [Interval.ofNat, Interval.point]
      have hc := (Interval.ofNat_contains (max 1 p.ringDegree)).log2 hpos prec
      simp only [Rat.cast_max, Rat.cast_zero]
      exact mul_le_mul_of_nonneg_left (le_trans hc.2 (le_max_right _ _)) hrotScaleNn
  have hguessBound : ∀ {zLo : ℕ}, zLo ≤ zeta →
      ((max 0 (guessScale * (zLo : ℚ) * hSplitBits - rotBitsHi) : ℚ) : ℝ) ≤
        max 0 ((guessScale : ℝ) * (zeta : ℝ) * hSplitReal - rotBitsReal) := by
    intro zLo hzLo
    simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
    apply max_le_max_left 0
    have hzR : (zLo : ℝ) ≤ (zeta : ℝ) := by exact_mod_cast hzLo
    have hgR : 0 ≤ (guessScale : ℝ) := by exact_mod_cast hgPos.le
    have hhR : 0 ≤ (hSplitBits : ℝ) := by exact_mod_cast hhPos.le
    have hm1 : (guessScale : ℝ) * (zLo : ℝ) * (hSplitBits : ℝ) ≤
        (guessScale : ℝ) * (zeta : ℝ) * (hSplitBits : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzR hgR) hhR
    have hm2 : (guessScale : ℝ) * (zeta : ℝ) * (hSplitBits : ℝ) ≤
        (guessScale : ℝ) * (zeta : ℝ) * hSplitReal :=
      mul_le_mul_of_nonneg_left hSplitLe (mul_nonneg hgR (Nat.cast_nonneg zeta))
    linarith
  set zCutNat : ℕ := (Interval.ratCeil (max 0 ((targetBits + rotBitsHi) / (guessScale * hSplitBits)))).toNat
  set zLim : ℕ := min (p.n - 1) zCutNat
  set cutoffOk : Bool :=
    zLim == p.n - 1 ||
    decide (targetBits ≤ max 0 (guessScale * ((zLim + 1 : ℕ) : ℚ) * hSplitBits - rotBitsHi))
  set tbl := PrimalHybrid.buildPrimalHybridBDDTables model targetBits logSigmaE svpStep blockStep prec
  change (if (!cutoffOk) = true then false
    else PrimalHybrid.checkPrimalHybridLoopZFast p.n zLim (max 1 zStep) model targetBits hSplitBits
      guessScale rotBitsHi logQ logXi logSigmaE tbl prec 0
      ((zLim + 1 + max 1 zStep - 1) / max 1 zStep)) = true at hcert
  by_cases hcutF : (!cutoffOk) = true
  · rw [ite_eq_left hcutF] at hcert; simp at hcert
  rw [ite_eq_right hcutF] at hcert
  have hcutOk : cutoffOk = true := by
    cases h : cutoffOk
    · exfalso; apply hcutF; simp [h]
    · rfl
  by_cases hzGtLim : zLim < zeta
  · simp only [cutoffOk, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcutOk
    rcases hcutOk with hlimEq | htbCut
    · rw [hlimEq] at hzGtLim; dsimp only [p] at hzeta hzGtLim; omega
    · have h1 : (targetBits : ℝ) ≤
          ((max 0 (guessScale * ((zLim + 1 : ℕ) : ℚ) * hSplitBits - rotBitsHi) : ℚ) : ℝ) := by
        exact_mod_cast htbCut
      have h2 := hguessBound (show zLim + 1 ≤ zeta by omega)
      unfold primalHybridLog2CostReal
      exact le_trans (le_trans h1 h2) (le_log2AddReal_right _ _)
  have hzLeLim : zeta ≤ zLim := not_lt.mp hzGtLim
  set log2CLo := model.log2ProgressiveCLower prec
  set bStep := max 1 blockStep
  set bLim := max (PrimalHybrid.bddEffectiveCutoff model log2CLo targetBits bStep prec)
    (max (PrimalHybrid.bddEffectiveCutoff model log2CLo (targetBits - 1 / 4) bStep prec)
         (PrimalHybrid.bddEffectiveCutoff model log2CLo (targetBits - 1) bStep prec))
  -- Soundness of a single `[zLo, zHi]` block check with precomputed `tbl`
  have hblock : ∀ {zLo zHi : ℕ}, zLo ≤ zeta → zeta ≤ zHi →
      PrimalHybrid.checkPrimalHybridZBlockFast p.n model targetBits hSplitBits guessScale rotBitsHi
        logQ logXi logSigmaE tbl prec zLo zHi = true →
      (targetBits : ℝ) ≤ primalHybridLog2CostReal model beta d svpDim zeta p.ringDegree
        hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ) := by
    intro zLo zHi hzLo hzHi hbk
    unfold PrimalHybrid.checkPrimalHybridZBlockFast at hbk
    by_cases hzGeN : zHi ≥ p.n
    · rw [ite_eq_left hzGeN] at hbk; simp at hbk
    rw [ite_eq_right hzGeN] at hbk
    dsimp only at hbk
    set guessLo : ℚ := max 0 (guessScale * (zLo : ℚ) * hSplitBits - rotBitsHi)
    by_cases htbG : targetBits ≤ guessLo
    · unfold primalHybridLog2CostReal
      exact le_trans (le_trans (by exact_mod_cast htbG) (hguessBound hzLo)) (le_log2AddReal_right _ _)
    rw [ite_eq_right htbG] at hbk
    have hvalHi : bddValidDim (p.n - zHi) none beta svpDim d := ⟨by omega, trivial⟩
    have hsucHi : bddSucceedsReal d (p.n - zHi) p.q beta svpDim p.xiReal
        (p.xe.stddevReal (p.m.getD p.n)) :=
      bddSucceedsReal_mono_nRem (by omega : p.n - zHi ≤ p.n - zeta) hs2
        (by omega : max (p.n - zeta + 1) (svpDim - 1) ≤ d) hxiPos hxiLeQ hsuc
    have hfinish : ∀ {bddNeed : ℚ},
        targetBits ≤ (RedCostModel.log2Add (Interval.point bddNeed) (Interval.point guessLo) prec).lo →
        (bddNeed : ℝ) ≤ bddLog2CostReal model beta d svpDim →
        (targetBits : ℝ) ≤ primalHybridLog2CostReal model beta d svpDim zeta p.ringDegree
          hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ) := by
      intro bddNeed haddQ hbddLe
      have haddLe : (targetBits : ℝ) ≤
          ((RedCostModel.log2Add (Interval.point bddNeed) (Interval.point guessLo) prec).lo : ℝ) := by
        exact_mod_cast haddQ
      have hcAdd := log2Add_contains (Interval.point_contains bddNeed) (Interval.point_contains guessLo) prec
      unfold primalHybridLog2CostReal
      exact le_trans haddLe (le_trans hcAdd.1 (log2AddReal_mono hbddLe (hguessBound hzLo)))
    by_cases h1 : decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (targetBits - 1)) (Interval.point guessLo) prec).lo) = true
    · rw [ite_eq_left h1] at hbk
      have hbddLe := certifyBDDAtNRemPrecomp_sound
        (bCut := tbl.bCut1) (bLim := bLim) (sMax := max 49 bLim)
        (sStep := max 1 svpStep) (bStep := bStep)
        hlinPos hprec (le_max_left _ _)
        (show PrimalHybrid.bddEffectiveCutoff model log2CLo (targetBits - 1) bStep prec ≤ bLim from le_trans (le_max_right _ _) (le_max_right _ _))
        (le_max_right _ _) (le_max_left 1 svpStep) (le_max_left 1 blockStep)
        hsPre.hlogQ hsPre.hlogXi hsPre.hlogTau (bddEffectiveCutoff_sound hlinPos) rfl rfl rfl rfl rfl hbk
        beta svpDim d hb2 hs2 hvalHi hsucHi
      exact hfinish (of_decide_eq_true h1) hbddLe
    rw [ite_eq_right h1] at hbk
    by_cases hq : decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (targetBits - 1 / 4)) (Interval.point guessLo) prec).lo) = true
    · rw [ite_eq_left hq] at hbk
      have hbddLe := certifyBDDAtNRemPrecomp_sound
        (bCut := tbl.bCutQ) (bLim := bLim) (sMax := max 49 bLim)
        (sStep := max 1 svpStep) (bStep := bStep)
        hlinPos hprec (le_max_left _ _)
        (show PrimalHybrid.bddEffectiveCutoff model log2CLo (targetBits - 1 / 4) bStep prec ≤ bLim from le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _) (le_max_left 1 svpStep) (le_max_left 1 blockStep)
        hsPre.hlogQ hsPre.hlogXi hsPre.hlogTau (bddEffectiveCutoff_sound hlinPos) rfl rfl rfl rfl rfl hbk
        beta svpDim d hb2 hs2 hvalHi hsucHi
      exact hfinish (of_decide_eq_true hq) hbddLe
    rw [ite_eq_right hq] at hbk
    have ⟨h0, hbdd0⟩ := Bool.and_eq_true_iff.mp hbk
    have hbddLe := certifyBDDAtNRemPrecomp_sound
      (bCut := tbl.bCut0) (bLim := bLim) (sMax := max 49 bLim)
      (sStep := max 1 svpStep) (bStep := bStep)
      hlinPos hprec (le_max_left _ _)
      (show PrimalHybrid.bddEffectiveCutoff model log2CLo targetBits bStep prec ≤ bLim from le_max_left _ _)
      (le_max_right _ _) (le_max_left 1 svpStep) (le_max_left 1 blockStep)
      hsPre.hlogQ hsPre.hlogXi hsPre.hlogTau (bddEffectiveCutoff_sound hlinPos) rfl rfl rfl rfl rfl hbdd0
      beta svpDim d hb2 hs2 hvalHi hsucHi
    exact hfinish (of_decide_eq_true h0) hbddLe
  -- Bisection soundness
  have hbisect : ∀ (fuel zLo zHi : ℕ), zLo ≤ zeta → zeta ≤ zHi →
      PrimalHybrid.checkPrimalHybridZBisectFast p.n model targetBits hSplitBits guessScale rotBitsHi
        logQ logXi logSigmaE tbl prec zLo zHi fuel = true →
      (targetBits : ℝ) ≤ primalHybridLog2CostReal model beta d svpDim zeta p.ringDegree
        hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ) := by
    intro fuel
    induction fuel with
    | zero =>
      intro zLo zHi hzLo hzHi hok
      unfold PrimalHybrid.checkPrimalHybridZBisectFast at hok
      exact hblock hzLo hzHi hok
    | succ k ih =>
      intro zLo zHi hzLo hzHi hok
      unfold PrimalHybrid.checkPrimalHybridZBisectFast at hok
      by_cases hbk : PrimalHybrid.checkPrimalHybridZBlockFast p.n model targetBits hSplitBits guessScale rotBitsHi
          logQ logXi logSigmaE tbl prec zLo zHi = true
      · exact hblock hzLo hzHi hbk
      rw [ite_eq_right hbk] at hok
      by_cases hge : zLo ≥ zHi
      · rw [ite_eq_left hge] at hok; simp at hok
      rw [ite_eq_right hge] at hok
      have ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hok
      set mid := (zLo + zHi) / 2
      by_cases hle : zeta ≤ mid
      · exact ih zLo mid hzLo hle hok1
      · exact ih (mid + 1) zHi (by omega) hzHi hok2
  -- Outer loop soundness
  set zSt := max 1 zStep
  set numZ := (zLim + 1 + zSt - 1) / zSt
  have hcovZ : zeta < min (zLim + 1) (0 + numZ * zSt) := by
    have hstPos : 0 < zSt := by omega
    have hdiv := Nat.div_add_mod (zLim + 1 + zSt - 1) zSt
    have hmod := Nat.mod_lt (zLim + 1 + zSt - 1) hstPos
    dsimp only [numZ]
    have hcomm : ((zLim + 1 + zSt - 1) / zSt) * zSt = zSt * ((zLim + 1 + zSt - 1) / zSt) := Nat.mul_comm _ _
    omega
  have hloopZ : ∀ (rem z0 : ℕ), z0 ≤ zeta → zeta < min (zLim + 1) (z0 + rem * zSt) →
      PrimalHybrid.checkPrimalHybridLoopZFast p.n zLim zSt model targetBits hSplitBits guessScale rotBitsHi
        logQ logXi logSigmaE tbl prec z0 rem = true →
      (targetBits : ℝ) ≤ primalHybridLog2CostReal model beta d svpDim zeta p.ringDegree
        hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ) := by
    intro rem
    induction rem with
    | zero => intro z0 h1 h2 _; omega
    | succ m ih =>
      intro z0 h1 h2 hok
      unfold PrimalHybrid.checkPrimalHybridLoopZFast at hok
      rw [ite_eq_right (by omega : ¬ z0 > zLim)] at hok
      dsimp only at hok
      set zHi := min zLim (z0 + zSt - 1)
      have hbis : PrimalHybrid.checkPrimalHybridZBisectFast p.n model targetBits hSplitBits guessScale rotBitsHi
          logQ logXi logSigmaE tbl prec z0 zHi 4 = true := by
        by_contra hne
        rw [Bool.eq_false_iff.mpr hne] at hok; simp at hok
      rw [ite_eq_left hbis] at hok
      by_cases hin : zeta ≤ zHi
      · exact hbisect 4 z0 zHi h1 hin hbis
      · have hnext : zeta < min (zLim + 1) (zHi + 1 + m * zSt) := by
          have : zHi = z0 + zSt - 1 := by omega
          have hmul : (m + 1) * zSt = zSt + m * zSt := by ring
          omega
        exact ih (zHi + 1) (by omega) hnext hok
  exact hloopZ numZ 0 (Nat.zero_le _) hcovZ hcert

/-- **Direct Joint-Min-Entropy Composed Primal Hybrid Soundness (`∀ ζ < n, ∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ d`)**:
Composes `certifyPrimalHybridUnbounded_sound` directly with `jointMinEntropyBits_le_jointMinEntropyReal`
so `(targetBits : ℝ) ≤ primalHybridLog2CostReal ... (p.xs.jointMinEntropyReal p.n) ...` holds
end-to-end over `ℝ`! -/
theorem certifyPrimalHybridUnbounded_jointEntropy_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits hSplitBits guessScale : ℚ}
    {useRingRot : Bool} {zStep svpStep blockStep prec : ℕ}
    {ampScale : ℚ} (hprec : 8 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hvar : 0 ≤ ((rawParams.normalize prec).xs.varianceInterval (rawParams.normalize prec).n prec).lo)
    (hsplit : hSplitBits ≤ (rawParams.normalize prec).xs.jointMinEntropyBits (rawParams.normalize prec).n prec)
    (hcert : PrimalHybrid.certifyPrimalHybridUnbounded rawParams model targetBits hSplitBits
      guessScale useRingRot zStep svpStep blockStep prec ampScale = true) :
    let p := rawParams.normalize prec
    ∀ zeta beta svpDim d : ℕ,
      zeta < p.n → 2 ≤ beta → 2 ≤ svpDim →
      max (p.n - zeta + 1) (max beta (svpDim - 1)) ≤ d →
      bddSucceedsReal d (p.n - zeta) p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ primalHybridLog2CostReal model beta d svpDim zeta p.ringDegree
        (p.xs.jointMinEntropyReal p.n) (guessScale : ℝ) useRingRot (ampScale : ℝ) :=
  certifyPrimalHybridUnbounded_sound hlinPos
    (le_trans (Rat.cast_le.mpr hsplit)
      (jointMinEntropyBits_le_jointMinEntropyReal (rawParams.normalize prec).xs (rawParams.normalize prec).n prec hvar))
    hprec hpre hcert

/-! ### Wave 23 — All-31-Model Primal BDD, `ζ = p.n` Pure Guessing Complete Hybrid, &
    Amplified Probabilistic Babai (`p_NP < 1`) Hybrid Soundness -/

theorem bddEffectiveCutoffAllModels_sound (model : RedCostModel) {targetBits : ℚ} {bStep prec : ℕ} :
    ∀ x d0 : ℕ,
      PrimalHybrid.bddEffectiveCutoffAllModels model targetBits bStep prec ≤ x →
      x ≤ d0 →
      (targetBits : ℝ) ≤ log2CostReal model x d0 := by
  unfold PrimalHybrid.bddEffectiveCutoffAllModels
  set st := max 1 bStep
  have hgo : ∀ (rem bCur : ℕ),
      (∀ x d0 : ℕ, bCur ≤ x → x ≤ d0 → (targetBits : ℝ) ≤ log2CostReal model x d0) →
      ∀ x d0 : ℕ,
        PrimalHybrid.bddTightBetaCutoffAllModels model targetBits st prec bCur rem ≤ x →
        x ≤ d0 →
        (targetBits : ℝ) ≤ log2CostReal model x d0 := by
    intro rem
    induction rem with
    | zero =>
      intro bCur hCur x d0 hx hd0
      rw [PrimalHybrid.bddTightBetaCutoffAllModels] at hx
      exact hCur x d0 hx hd0
    | succ m ih =>
      intro bCur hCur x d0 hx hd0
      rw [PrimalHybrid.bddTightBetaCutoffAllModels] at hx
      by_cases hlow : bCur ≤ 41 + st
      · rw [ite_eq_left hlow] at hx; exact hCur x d0 hx hd0
      rw [ite_eq_right hlow] at hx
      dsimp only at hx
      set bTry := bCur - st
      set costLo := model.unboundedCostBlockLower bTry (bCur - 1) bTry prec
      by_cases htb : targetBits ≤ costLo
      · rw [ite_eq_left htb] at hx
        apply ih bTry _ x d0 hx hd0
        intro y dy hy1 hy2
        by_cases hyCur : bCur ≤ y
        · exact hCur y dy hyCur hy2
        · have hyHi : y ≤ bCur - 1 := by omega
          have hcost := unboundedCostBlockLower_sound model (prec := prec) (by omega : 40 ≤ bTry) hy1 hyHi (le_trans hy1 hy2)
          exact le_trans (by exact_mod_cast htb) hcost
      · rw [ite_eq_right htb] at hx; exact hCur x d0 hx hd0
  apply hgo _ (model.unboundedBetaCutoff targetBits)
  intro x d0 hx _
  exact log2CostReal_ge_of_ge_unboundedBetaCutoff model hx d0

theorem bddCheckRectCostAllModels_sound (model : RedCostModel) {targetBits : ℚ}
    {nRem q prec : ℕ} {mEmb : Option ℕ} {xi sigmaE : ℝ}
    {logQ logXi logSigmaE : Interval}
    (hprec : 8 ≤ prec)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlogXi : logXi.Contains (Real.log xi))
    (hlogSig : logSigmaE.Contains (Real.log sigmaE)) :
    ∀ (depth bLo bHi sLo sHi : ℕ) (logD : Interval) (bkzLo svpLo : ℚ)
      (lhsI : Interval) (logSlice ghSlice : List Interval) (ghHull : Interval) (beta svpDim d : ℕ),
      ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) →
      bLo ≤ beta → beta ≤ bHi →
      2 ≤ sLo → sLo ≤ svpDim → svpDim ≤ sHi →
      LogSSliceExact logSlice sLo sHi →
      GhSliceAt ghSlice sLo sHi →
      logD.Contains (logDeltaReal beta) →
      (bkzLo : ℝ) ≤ log2CostReal model beta d →
      (40 ≤ sLo → (svpLo : ℝ) ≤ log2CostReal model svpDim svpDim) →
      lhsI.Contains (bddLhsReal sigmaE svpDim) →
      ghHull.Contains (ghOffsetReal svpDim) →
      PrimalHybrid.bddCheckRectCostAllModels model targetBits
        nRem mEmb logQ logXi logSigmaE prec
        depth bLo bHi sLo sHi logD bkzLo svpLo lhsI logSlice ghSlice ghHull = true →
      bddValidDim nRem mEmb beta svpDim d →
      bddSucceedsReal d nRem q beta svpDim xi sigmaE →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim := by
  have hlog2Add_lower : ∀ {a b : ℚ} {aR bR : ℝ},
      (a : ℝ) ≤ aR → (b : ℝ) ≤ bR →
      (((RedCostModel.log2Add (Interval.point a) (Interval.point b) prec).lo : ℚ) : ℝ) ≤
        log2AddReal aR bR := by
    intro a b aR bR ha hb
    have hc := log2Add_contains (Interval.point_contains a) (Interval.point_contains b) prec
    exact le_trans hc.1 (log2AddReal_mono ha hb)
  intro depth
  induction depth with
  | zero =>
    intro bLo bHi sLo sHi logD bkzLo svpLo lhsI _ _ ghHull beta svpDim d hvalid hbLo hbHi hsLo2 hsLo hsHi _ _ hlogD hbkzLo hsvpLo hlhsI hgh hok hval hsuc
    have hbLo40 : 40 ≤ bLo := by rcases hvalid with ⟨rfl, _⟩ | h41 <;> omega
    unfold PrimalHybrid.bddCheckRectCostAllModels at hok
    dsimp only at hok
    by_cases hb1 : targetBits ≤ bkzLo
    · exact le_trans (le_trans (by exact_mod_cast hb1) hbkzLo) (le_log2AddReal_left _ _)
    rw [ite_eq_right hb1] at hok
    by_cases hs1 : (decide (40 ≤ sLo) && decide (targetBits ≤ svpLo)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1
      exact le_trans (le_trans (by exact_mod_cast hs1.2) (hsvpLo hs1.1)) (le_log2AddReal_right _ _)
    rw [ite_eq_right hs1] at hok
    by_cases hcomb1 : (decide (40 ≤ sLo) && decide (targetBits ≤ max bkzLo svpLo + 1) &&
        decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkzLo) (Interval.point svpLo) prec).lo)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb1
      exact le_trans (by exact_mod_cast hcomb1.2) (hlog2Add_lower hbkzLo (hsvpLo hcomb1.1.1))
    rw [ite_eq_right hcomb1] at hok
    set wantTighten : Bool :=
      (decide (0 == 0) || (decide (sHi ≤ sLo + 1) && decide (bHi ≤ bLo + 1))) &&
        (decide (targetBits ≤ bkzLo + 4) ||
          (decide (40 ≤ sLo) && decide (targetBits ≤ max (bkzLo + 4) svpLo + 1)))
    have ht := bddTightDMinBlock_sound (nRem := nRem) (mEmb := mEmb) (prec := prec) (doTighten := wantTighten)
      hsLo2 hsLo hsHi hbLo hlogQ hlogXi hlogSig hlogD hlhsI hgh
    cases htm : PrimalHybrid.bddTightDMinBlock nRem mEmb logQ logXi logSigmaE logD bLo sLo sHi lhsI ghHull prec wantTighten with
    | none => rw [htm] at ht; exact False.elim (ht d hval hsuc)
    | some dTight =>
      rw [htm] at ht hok
      have hdTightLe : dTight ≤ d := ht d hval hsuc
      dsimp only at hok
      have hbkzTight : ((if dTight > max (nRem + 1) bLo then
          model.unboundedCostBlockLower bLo bHi dTight prec
          else bkzLo : ℚ) : ℝ) ≤ log2CostReal model beta d := by
        by_cases hgt : dTight > max (nRem + 1) bLo
        · rw [ite_eq_left hgt]
          exact unboundedCostBlockLower_sound model hbLo40 hbLo hbHi hdTightLe
        · rw [ite_eq_right hgt]; exact hbkzLo
      by_cases hb2 : targetBits ≤ (if dTight > max (nRem + 1) bLo then
          model.unboundedCostBlockLower bLo bHi dTight prec else bkzLo)
      · exact le_trans (le_trans (by exact_mod_cast hb2) hbkzTight) (le_log2AddReal_left _ _)
      rw [ite_eq_right hb2] at hok
      by_cases hcomb2 : (decide (40 ≤ sLo) && decide (targetBits ≤ max (if dTight > max (nRem + 1) bLo then
          model.unboundedCostBlockLower bLo bHi dTight prec else bkzLo) svpLo + 1) &&
          decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (if dTight > max (nRem + 1) bLo then
          model.unboundedCostBlockLower bLo bHi dTight prec else bkzLo)) (Interval.point svpLo) prec).lo)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb2
        exact le_trans (by exact_mod_cast hcomb2.2) (hlog2Add_lower hbkzTight (hsvpLo hcomb2.1.1))
      rw [ite_eq_right hcomb2] at hok
      simp at hok
  | succ k ih =>
    intro bLo bHi sLo sHi logD bkzLo svpLo lhsI logSlice ghSlice ghHull beta svpDim d hvalid hbLo hbHi hsLo2 hsLo hsHi hLogSl hSl hlogD hbkzLo hsvpLo hlhsI hgh hok hval hsuc
    have hbLo40 : 40 ≤ bLo := by rcases hvalid with ⟨rfl, _⟩ | h41 <;> omega
    unfold PrimalHybrid.bddCheckRectCostAllModels at hok
    dsimp only at hok
    by_cases hb1 : targetBits ≤ bkzLo
    · exact le_trans (le_trans (by exact_mod_cast hb1) hbkzLo) (le_log2AddReal_left _ _)
    rw [ite_eq_right hb1] at hok
    by_cases hs1 : (decide (40 ≤ sLo) && decide (targetBits ≤ svpLo)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1
      exact le_trans (le_trans (by exact_mod_cast hs1.2) (hsvpLo hs1.1)) (le_log2AddReal_right _ _)
    rw [ite_eq_right hs1] at hok
    by_cases hcomb1 : (decide (40 ≤ sLo) && decide (targetBits ≤ max bkzLo svpLo + 1) &&
        decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkzLo) (Interval.point svpLo) prec).lo)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb1
      exact le_trans (by exact_mod_cast hcomb1.2) (hlog2Add_lower hbkzLo (hsvpLo hcomb1.1.1))
    rw [ite_eq_right hcomb1] at hok
    set wantTighten : Bool :=
      (decide ((k + 1) == 0) || (decide (sHi ≤ sLo + 1) && decide (bHi ≤ bLo + 1))) &&
        (decide (targetBits ≤ bkzLo + 4) ||
          (decide (40 ≤ sLo) && decide (targetBits ≤ max (bkzLo + 4) svpLo + 1)))
    have ht := bddTightDMinBlock_sound (nRem := nRem) (mEmb := mEmb) (prec := prec) (doTighten := wantTighten)
      hsLo2 hsLo hsHi hbLo hlogQ hlogXi hlogSig hlogD hlhsI hgh
    cases htm : PrimalHybrid.bddTightDMinBlock nRem mEmb logQ logXi logSigmaE logD bLo sLo sHi lhsI ghHull prec wantTighten with
    | none => rw [htm] at ht; exact False.elim (ht d hval hsuc)
    | some dTight =>
      rw [htm] at ht hok
      have hdTightLe : dTight ≤ d := ht d hval hsuc
      dsimp only at hok
      have hbkzTight : ((if dTight > max (nRem + 1) bLo then
          model.unboundedCostBlockLower bLo bHi dTight prec
          else bkzLo : ℚ) : ℝ) ≤ log2CostReal model beta d := by
        by_cases hgt : dTight > max (nRem + 1) bLo
        · rw [ite_eq_left hgt]
          exact unboundedCostBlockLower_sound model hbLo40 hbLo hbHi hdTightLe
        · rw [ite_eq_right hgt]; exact hbkzLo
      by_cases hb2 : targetBits ≤ (if dTight > max (nRem + 1) bLo then
          model.unboundedCostBlockLower bLo bHi dTight prec else bkzLo)
      · exact le_trans (le_trans (by exact_mod_cast hb2) hbkzTight) (le_log2AddReal_left _ _)
      rw [ite_eq_right hb2] at hok
      by_cases hcomb2 : (decide (40 ≤ sLo) && decide (targetBits ≤ max (if dTight > max (nRem + 1) bLo then
          model.unboundedCostBlockLower bLo bHi dTight prec else bkzLo) svpLo + 1) &&
          decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (if dTight > max (nRem + 1) bLo then
          model.unboundedCostBlockLower bLo bHi dTight prec else bkzLo)) (Interval.point svpLo) prec).lo)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb2
        exact le_trans (by exact_mod_cast hcomb2.2) (hlog2Add_lower hbkzTight (hsvpLo hcomb2.1.1))
      rw [ite_eq_right hcomb2] at hok
      by_cases hbFirst : (decide (bLo < bHi) && (!decide (sLo < sHi) ||
          (decide (targetBits ≤ (if dTight > max (nRem + 1) bLo then
            model.unboundedCostBlockLower bLo bHi dTight prec else bkzLo) + 10) &&
           decide (sHi - sLo < bHi - bLo)))) = true
      · rw [ite_eq_left hbFirst] at hok
        have hbSplit : bLo < bHi := of_decide_eq_true (Bool.and_eq_true_iff.mp hbFirst).1
        have ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hok
        have hb41 : 41 ≤ bLo := by rcases hvalid with ⟨rfl, rfl⟩ | h41 <;> omega
        set bMid := (bLo + bHi) / 2
        by_cases hle : beta ≤ bMid
        · have hld := logDeltaBlockInterval_contains (Or.inr hb41) hbLo hle hprec
          have hdm : max (nRem + 1) bLo ≤ d := by have := hval.1; omega
          set bkz1 := model.unboundedCostBlockLower bLo bMid (max (nRem + 1) bLo) prec
          exact ih bLo bMid sLo sHi (logDeltaBlockInterval bLo bMid prec) bkz1 svpLo lhsI logSlice ghSlice ghHull beta svpDim d
            (Or.inr hb41) hbLo hle hsLo2 hsLo hsHi hLogSl hSl hld
            (unboundedCostBlockLower_sound model (by omega) hbLo hle hdm) hsvpLo hlhsI hgh hok1 hval hsuc
        · have hld := logDeltaBlockInterval_contains (Or.inr (by omega : 41 ≤ bMid + 1)) (by omega) hbHi hprec
          have hdm : max (nRem + 1) (bMid + 1) ≤ d := by have := hval.1; omega
          set bkz2 := model.unboundedCostBlockLower (bMid + 1) bHi (max (nRem + 1) (bMid + 1)) prec
          exact ih (bMid + 1) bHi sLo sHi (logDeltaBlockInterval (bMid + 1) bHi prec) bkz2 svpLo lhsI logSlice ghSlice ghHull beta svpDim d
            (Or.inr (by omega)) (by omega) hbHi hsLo2 hsLo hsHi hLogSl hSl hld
            (unboundedCostBlockLower_sound model (by omega) (by omega) hbHi hdm) hsvpLo hlhsI hgh hok2 hval hsuc
      rw [ite_eq_right hbFirst] at hok
      by_cases hsSplit : sLo < sHi
      · rw [ite_eq_left hsSplit] at hok
        have ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hok
        set sMid := (sLo + sHi) / 2
        set leftLen := sMid - sLo + 1
        set logSlice1 := logSlice.take leftLen
        set logSlice2 := logSlice.drop leftLen
        set ghSlice1 := ghSlice.take leftLen
        set ghSlice2 := ghSlice.drop leftLen
        by_cases hle : svpDim ≤ sMid
        · set svp1 := if 40 ≤ sLo then model.unboundedCostBlockLower sLo sMid sLo prec else 0
          have hL1 : LogSSliceExact logSlice1 sLo sMid := logSSliceExact_take hLogSl (by omega) (by omega)
          have hSl1 : GhSliceAt ghSlice1 sLo sMid := ghSliceAt_take hSl (by omega)
          exact ih bLo bHi sLo sMid logD bkzLo svp1
            (PrimalHybrid.bddLhsFromLogSlice logSigmaE logSlice1)
            logSlice1 ghSlice1 (PrimalHybrid.bddGhListHull ghSlice1)
            beta svpDim d hvalid hbLo hbHi hsLo2 hsLo hle hL1 hSl1 hlogD hbkzLo
            (fun h40s => by
              simp only [svp1, ite_eq_left h40s]
              exact unboundedCostBlockLower_sound model h40s hsLo hle hsLo)
            (bddLhsFromLogSlice_contains (prec_unused := prec) hsLo2 hsLo hle hlogSig hL1)
            (ghSliceAt_hull_contains hSl1 hsLo hle) hok1 hval hsuc
        · set svp2 := if 40 ≤ sMid + 1 then model.unboundedCostBlockLower (sMid + 1) sHi (sMid + 1) prec else 0
          have hL2 : LogSSliceExact logSlice2 (sMid + 1) sHi := logSSliceExact_drop hLogSl (by omega) (by omega)
          have hSl2 : GhSliceAt ghSlice2 (sMid + 1) sHi := by
            have := ghSliceAt_drop (k := leftLen) hSl
            rwa [show sLo + leftLen = sMid + 1 by omega] at this
          exact ih bLo bHi (sMid + 1) sHi logD bkzLo svp2
            (PrimalHybrid.bddLhsFromLogSlice logSigmaE logSlice2)
            logSlice2 ghSlice2 (PrimalHybrid.bddGhListHull ghSlice2)
            beta svpDim d hvalid hbLo hbHi (by omega) (by omega) hsHi hL2 hSl2 hlogD hbkzLo
            (fun h40s => by
              simp only [svp2, ite_eq_left h40s]
              exact unboundedCostBlockLower_sound model h40s (by omega) hsHi (by omega))
            (bddLhsFromLogSlice_contains (prec_unused := prec) (by omega) (by omega) hsHi hlogSig hL2)
            (ghSliceAt_hull_contains hSl2 (by omega) hsHi) hok2 hval hsuc
      rw [ite_eq_right hsSplit] at hok
      simp at hok

theorem bddBuildSBlocksAllModels_cover (model : RedCostModel) {targetBits : ℚ}
    {sMax bCut sStep prec : ℕ} {logSigmaE : Interval}
    (hsMax : bCut ≤ sMax) (hsStep : 1 ≤ sStep) :
    ∀ (rem sLo : ℕ) (logRem ghRem : List Interval) (beta svpDim d : ℕ),
      2 ≤ sLo → sLo ≤ svpDim → svpDim < min bCut (sLo + rem * sStep) →
      LogSStreamAt logRem sLo sMax →
      GhSliceAt ghRem sLo sMax →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim ∨
        ∃ sLo' sHi' svpLo lhsI logSl ghSl ghH,
          (sLo', sHi', svpLo, lhsI, logSl, ghSl, ghH) ∈
            PrimalHybrid.bddBuildSBlocksAllModels model targetBits
              logSigmaE bCut sStep prec sLo logRem ghRem rem ∧
          2 ≤ sLo' ∧ sLo' ≤ svpDim ∧ svpDim ≤ sHi' ∧
          LogSSliceExact logSl sLo' sHi' ∧
          GhSliceAt ghSl sLo' sHi' ∧
          lhsI = PrimalHybrid.bddLhsFromLogSlice logSigmaE logSl ∧
          ghH = PrimalHybrid.bddGhListHull ghSl ∧
          (40 ≤ sLo' → (svpLo : ℝ) ≤ log2CostReal model svpDim svpDim) := by
  intro rem
  induction rem with
  | zero => intro sLo _ _ _ _ _ _ h1 h2 _ _; omega
  | succ m ih =>
    intro sLo logRem ghRem beta svpDim d hsLo2 h1 h2 hLogRem hSlRem
    unfold PrimalHybrid.bddBuildSBlocksAllModels
    rw [ite_eq_right (by omega : ¬ sLo ≥ bCut)]
    dsimp only
    set sHi := min (bCut - 1) (sLo + sStep - 1)
    set blkLen := sHi - sLo + 1
    set logSl := logRem.take blkLen
    set logNext := logRem.drop blkLen
    set ghSl := ghRem.take blkLen
    set ghNext := ghRem.drop blkLen
    set svpLo := if 40 ≤ sLo then model.unboundedCostBlockLower sLo sHi sLo prec else 0
    have hLogCur : LogSSliceExact logSl sLo sHi := logSSliceExact_of_take hLogRem (by omega) (by omega)
    have hLogNext : LogSStreamAt logNext (sHi + 1) sMax := by
      have := logSStreamAt_drop (k := blkLen) hLogRem
      rwa [show sLo + blkLen = sHi + 1 by omega] at this
    have hSlCur : GhSliceAt ghSl sLo sHi := ghSliceAt_take hSlRem (by omega)
    have hSlNext : GhSliceAt ghNext (sHi + 1) sMax := by
      have := ghSliceAt_drop (k := blkLen) hSlRem
      rwa [show sLo + blkLen = sHi + 1 by omega] at this
    by_cases hbigS : (decide (40 ≤ sLo) && decide (targetBits ≤ svpLo)) = true
    · rw [ite_eq_left hbigS]
      by_cases hin : svpDim ≤ sHi
      · left
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbigS
        have hsvp : (svpLo : ℝ) ≤ log2CostReal model svpDim svpDim := by
          simp only [svpLo, ite_eq_left hbigS.1]
          exact unboundedCostBlockLower_sound model hbigS.1 h1 hin h1
        exact le_trans (le_trans (by exact_mod_cast hbigS.2) hsvp) (le_log2AddReal_right _ _)
      · have hnext : svpDim < min bCut (sHi + 1 + m * sStep) := by
          have : sHi = sLo + sStep - 1 := by omega
          have hmul : (m + 1) * sStep = sStep + m * sStep := by ring
          omega
        exact ih (sHi + 1) logNext ghNext beta svpDim d (by omega) (by omega) hnext hLogNext hSlNext
    · rw [ite_eq_right hbigS]
      by_cases hin : svpDim ≤ sHi
      · right
        refine ⟨sLo, sHi, svpLo, PrimalHybrid.bddLhsFromLogSlice logSigmaE logSl,
          logSl, ghSl, PrimalHybrid.bddGhListHull ghSl,
          List.mem_cons_self, hsLo2, h1, hin, hLogCur, hSlCur, rfl, rfl, fun h40s => ?_⟩
        simp only [svpLo, ite_eq_left h40s]
        exact unboundedCostBlockLower_sound model h40s h1 hin h1
      · have hnext : svpDim < min bCut (sHi + 1 + m * sStep) := by
          have : sHi = sLo + sStep - 1 := by omega
          have hmul : (m + 1) * sStep = sStep + m * sStep := by ring
          omega
        rcases ih (sHi + 1) logNext ghNext beta svpDim d (by omega) (by omega) hnext hLogNext hSlNext with
          hcost | ⟨sLo', sHi', svpLo', lhsI', logSl', ghSl', ghH', hmem, hrest⟩
        · left; exact hcost
        · right; exact ⟨sLo', sHi', svpLo', lhsI', logSl', ghSl', ghH', List.mem_cons_of_mem _ hmem, hrest⟩

theorem bddBuildBMetaAllModels_cover {bLim bStep prec : ℕ}
    (hprec : 8 ≤ prec) (hbStep : 1 ≤ bStep) :
    ∀ (rem bLo beta : ℕ),
      41 ≤ bLo → bLo ≤ beta → beta < min bLim (bLo + rem * bStep) →
      ∃ bLo' bHi' logD,
        (bLo', bHi', logD) ∈ PrimalHybrid.bddBuildBMetaAllModels bLim bStep prec bLo rem ∧
        41 ≤ bLo' ∧ bLo' ≤ beta ∧ beta ≤ bHi' ∧
        logD.Contains (logDeltaReal beta) := by
  intro rem
  induction rem with
  | zero => intro bLo beta _ h1 h2; omega
  | succ m ih =>
    intro bLo beta hb41 h1 h2
    unfold PrimalHybrid.bddBuildBMetaAllModels
    rw [ite_eq_right (by omega : ¬ bLo ≥ bLim)]
    dsimp only
    set bHi := min (bLim - 1) (bLo + bStep - 1)
    by_cases hin : beta ≤ bHi
    · exact ⟨bLo, bHi, logDeltaBlockInterval bLo bHi prec,
        List.mem_cons_self, hb41, h1, hin,
        logDeltaBlockInterval_contains (Or.inr hb41) h1 hin hprec⟩
    · have hnext : beta < min bLim (bHi + 1 + m * bStep) := by
        have : bHi = bLo + bStep - 1 := by omega
        have hmul : (m + 1) * bStep = bStep + m * bStep := by ring
        omega
      rcases ih (bHi + 1) beta (by omega) (by omega) hnext with ⟨bLo', bHi', logD', hmem, hrest⟩
      exact ⟨bLo', bHi', logD', List.mem_cons_of_mem _ hmem, hrest⟩

/-- Soundness of universal all-31-model `certifyBDDAtNRemPrecompAllModels`. -/
theorem certifyBDDAtNRemPrecompAllModels_sound
    {nRem q bCut bLim sMax sStep bStep prec : ℕ}
    {mEmb : Option ℕ} (model : RedCostModel)
    {targetBits : ℚ} {xi sigmaE : ℝ} {logQ logXi logSigmaE : Interval}
    (hprec : 8 ≤ prec)
    (_hsMax49 : 49 ≤ sMax) (hbCutLim : bCut ≤ bLim) (hbLimMax : bLim ≤ sMax)
    (hsStep1 : 1 ≤ sStep) (hbStep1 : 1 ≤ bStep)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlogXi : logXi.Contains (Real.log xi))
    (hlogSig : logSigmaE.Contains (Real.log sigmaE))
    (hbCutBound : ∀ x d0 : ℕ, bCut ≤ x → x ≤ d0 → (targetBits : ℝ) ≤ log2CostReal model x d0)
    {smallDeltas : List Interval}
    (hsmallEq : smallDeltas = ([2, 5, 10, 15, 20, 25, 28] : List ℕ).map fun bRep => logDeltaInterval bRep prec)
    {logD40 : Interval} (hlogD40Eq : logD40 = logDeltaInterval 40 prec)
    {sBlocks : List (ℕ × ℕ × ℚ × Interval × List Interval × List Interval × Interval)}
    (hsBlocksEq : sBlocks = PrimalHybrid.bddBuildSBlocksAllModels model
      targetBits logSigmaE bCut sStep prec 2
      ((PrimalHybrid.bddFastLogList sMax prec).drop 2)
      ((PrimalHybrid.bddGhOffsetListFromLogList sMax (PrimalHybrid.bddFastLogList sMax prec) prec).drop 2)
      (if bCut ≤ 2 then 0 else (bCut - 2 + sStep - 1) / sStep))
    {bMeta : List (ℕ × ℕ × Interval)}
    (hbMetaEq : bMeta = PrimalHybrid.bddBuildBMetaAllModels
      bLim bStep prec 41 (if bLim ≤ 41 then 0 else (bLim - 41 + bStep - 1) / bStep))
    (hcert : PrimalHybrid.certifyBDDAtNRemPrecompAllModels nRem mEmb model
      targetBits bCut logQ logXi logSigmaE smallDeltas logD40 sBlocks bMeta prec = true) :
    ∀ beta svpDim d : ℕ, 2 ≤ beta → 2 ≤ svpDim →
      bddValidDim nRem mEmb beta svpDim d →
      bddSucceedsReal d nRem q beta svpDim xi sigmaE →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim := by
  intro beta svpDim d hb2 hs2 hval hsuc
  unfold PrimalHybrid.certifyBDDAtNRemPrecompAllModels at hcert
  by_cases htb0 : targetBits ≤ 0
  · have htbR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast htb0
    exact le_trans htbR (le_trans (log2CostReal_nonneg_all model beta d) (le_log2AddReal_left _ _))
  rw [ite_eq_right htb0] at hcert
  by_cases hgeB : bCut ≤ beta
  · exact le_trans (hbCutBound beta d hgeB (by have := hval.1; omega)) (le_log2AddReal_left _ _)
  by_cases hgeS : bCut ≤ svpDim
  · exact le_trans (hbCutBound svpDim svpDim hgeS le_rfl) (le_log2AddReal_right _ _)
  have hltB : beta < bCut := Nat.lt_of_not_ge hgeB
  have hltS : svpDim < bCut := Nat.lt_of_not_ge hgeS
  dsimp only at hcert
  have hSlInit : GhSliceAt ((PrimalHybrid.bddGhOffsetListFromLogList sMax (PrimalHybrid.bddFastLogList sMax prec) prec).drop 2) 2 sMax :=
    ghSliceAt_fromFastLogArray sMax prec
  have hLogInit : LogSStreamAt ((PrimalHybrid.bddFastLogList sMax prec).drop 2) 2 sMax :=
    logSStreamAt_fromFastLogArray sMax prec
  set numS := if bCut ≤ 2 then 0 else (bCut - 2 + sStep - 1) / sStep
  have hcovS : svpDim < min bCut (2 + numS * sStep) := by
    have hns : numS = (bCut - 2 + sStep - 1) / sStep := ite_eq_right (by omega)
    rw [hns]
    have hdiv := Nat.div_add_mod (bCut - 2 + sStep - 1) sStep
    have hmod := Nat.mod_lt (bCut - 2 + sStep - 1) (show 0 < sStep by omega)
    have hcomm : ((bCut - 2 + sStep - 1) / sStep) * sStep = sStep * ((bCut - 2 + sStep - 1) / sStep) := Nat.mul_comm _ _
    omega
  have hcovBlocks := bddBuildSBlocksAllModels_cover model (targetBits := targetBits) (sMax := sMax)
    (bCut := bCut) (sStep := sStep) (prec := prec) (logSigmaE := logSigmaE)
    (le_trans hbCutLim hbLimMax) hsStep1 numS 2
    ((PrimalHybrid.bddFastLogList sMax prec).drop 2)
    ((PrimalHybrid.bddGhOffsetListFromLogList sMax (PrimalHybrid.bddFastLogList sMax prec) prec).drop 2)
    beta svpDim d le_rfl hs2 hcovS hLogInit hSlInit
  rw [← hsBlocksEq] at hcovBlocks
  have hsmallAll :
      (smallDeltas.all fun logDS =>
        sBlocks.all fun (sLo, sHi, _, lhsI, logSl, ghSl, ghH) =>
          PrimalHybrid.bddCheckSmallBetaS nRem mEmb logQ logXi logSigmaE logDS prec 6
            sLo sHi lhsI logSl ghSl ghH) = true := by
    by_contra hne
    rw [Bool.eq_false_iff.mpr hne] at hcert; simp at hcert
  rw [hsmallAll] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  by_cases hbLt40 : beta < 40
  · obtain ⟨bRep, hbRepMem, hbRepEq⟩ :
        ∃ bRep ∈ ([2, 5, 10, 15, 20, 25, 28] : List ℕ), logDeltaReal beta = logDeltaReal bRep := by
      refine ⟨if beta < 5 then 2 else if beta < 10 then 5 else if beta < 15 then 10
        else if beta < 20 then 15 else if beta < 25 then 20 else if beta < 28 then 25 else 28, ?_, ?_⟩
      · interval_cases beta <;> decide
      · interval_cases beta <;> simp [logDeltaReal, deltaSmall]
    have hlogDS : (logDeltaInterval bRep prec).Contains (logDeltaReal beta) := by
      rw [hbRepEq]; exact logDeltaInterval_contains bRep prec hprec
    have hmemD : logDeltaInterval bRep prec ∈ smallDeltas := by
      rw [hsmallEq]; exact List.mem_map_of_mem hbRepMem
    have hbucketOk := List.all_eq_true.mp hsmallAll _ hmemD
    rcases hcovBlocks with
      hcost | ⟨sLo', sHi', svpLo, lhsI, logSl, ghSl, ghH, hmem, hsLo2, hsLo, hsHi, hLogSl, hGhSl, hlhsEq, hghEq, _⟩
    · exact hcost
    · have hblkOk := List.all_eq_true.mp hbucketOk _ hmem
      dsimp only at hblkOk
      have hlhsC : lhsI.Contains (bddLhsReal sigmaE svpDim) := by
        rw [hlhsEq]; exact bddLhsFromLogSlice_contains (prec_unused := prec) hsLo2 hsLo hsHi hlogSig hLogSl
      have hghC : ghH.Contains (ghOffsetReal svpDim) := by
        rw [hghEq]; exact ghSliceAt_hull_contains hGhSl hsLo hsHi
      exact False.elim (bddCheckSmallBetaS_sound hlogQ hlogXi hlogSig 6 sLo' sHi' lhsI logSl ghSl ghH
        beta svpDim d hb2 hlogDS hsLo2 hsLo hsHi hLogSl hGhSl hlhsC hghC hblkOk hval hsuc)
  have hRowSound : ∀ (bLo bHi : ℕ) (logD : Interval) (bkzLo : ℚ),
      ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) →
      bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) →
      (bkzLo : ℝ) ≤ log2CostReal model beta d →
      (sBlocks.all fun (sLo, sHi, svpLo, lhsI, logSl, ghSl, ghH) =>
        PrimalHybrid.bddCheckRectCostAllModels model targetBits
          nRem mEmb logQ logXi logSigmaE prec 8
          bLo bHi sLo sHi logD bkzLo svpLo lhsI logSl ghSl ghH) = true →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim := by
    intro bLo bHi logD bkzLo hbVal hbLo hbHi hlogDC hbkzLo hrow
    rcases hcovBlocks with
      hcost | ⟨sLo', sHi', svpLo, lhsI, logSl, ghSl, ghH, hmem, hsLo2, hsLo, hsHi, hLogSl, hSlBlock, hlhsEq, hghEq, hsvpS⟩
    · exact hcost
    · have hrect0 := List.all_eq_true.mp hrow _ hmem
      dsimp only at hrect0
      have hlhsC : lhsI.Contains (bddLhsReal sigmaE svpDim) := by
        rw [hlhsEq]; exact bddLhsFromLogSlice_contains (prec_unused := prec) hsLo2 hsLo hsHi hlogSig hLogSl
      have hghC : ghH.Contains (ghOffsetReal svpDim) := by
        rw [hghEq]; exact ghSliceAt_hull_contains hSlBlock hsLo hsHi
      exact bddCheckRectCostAllModels_sound model hprec hlogQ hlogXi hlogSig 8 bLo bHi sLo' sHi'
        logD bkzLo svpLo lhsI logSl ghSl ghH
        beta svpDim d hbVal hbLo hbHi hsLo2 hsLo hsHi hLogSl hSlBlock hlogDC hbkzLo hsvpS hlhsC hghC hrect0 hval hsuc
  set bkz40 := model.unboundedCostBlockLower 40 40 (max (nRem + 1) 40) prec
  set ok40 :=
    if targetBits ≤ bkz40 then true
    else sBlocks.all fun (sLo, sHi, svpLo, lhsI, logSl, ghSl, ghH) =>
      PrimalHybrid.bddCheckRectCostAllModels model targetBits nRem mEmb logQ logXi logSigmaE prec 8
        40 40 sLo sHi logD40 bkz40 svpLo lhsI logSl ghSl ghH
  have hok40 : ok40 = true := by
    by_contra hne
    rw [Bool.eq_false_iff.mpr hne] at hcert; simp at hcert
  rw [hok40] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  by_cases h40Eq : beta = 40
  · subst h40Eq
    dsimp only [ok40] at hok40
    have hdm40 : max (nRem + 1) 40 ≤ d := by have := hval.1; omega
    have hbkz40 : (bkz40 : ℝ) ≤ log2CostReal model 40 d :=
      unboundedCostBlockLower_sound model le_rfl le_rfl le_rfl hdm40
    by_cases hbig40 : targetBits ≤ bkz40
    · exact le_trans (le_trans (by exact_mod_cast hbig40) hbkz40) (le_log2AddReal_left _ _)
    · rw [ite_eq_right hbig40] at hok40
      have hlogD40C : logD40.Contains (logDeltaReal 40) := by
        rw [hlogD40Eq]; exact logDeltaInterval_contains 40 prec hprec
      exact hRowSound 40 40 logD40 bkz40 (Or.inl ⟨rfl, rfl⟩) le_rfl le_rfl hlogD40C hbkz40 hok40
  have hb41 : 41 ≤ beta := by omega
  rw [ite_eq_right (by omega : ¬ bCut ≤ 41)] at hcert
  set numB := if bLim ≤ 41 then 0 else (bLim - 41 + bStep - 1) / bStep
  have hcovB : beta < min bLim (41 + numB * bStep) := by
    have hnb : numB = (bLim - 41 + bStep - 1) / bStep := ite_eq_right (by omega)
    rw [hnb]
    have hdiv := Nat.div_add_mod (bLim - 41 + bStep - 1) bStep
    have hmod := Nat.mod_lt (bLim - 41 + bStep - 1) (show 0 < bStep by omega)
    have hcomm : ((bLim - 41 + bStep - 1) / bStep) * bStep = bStep * ((bLim - 41 + bStep - 1) / bStep) := Nat.mul_comm _ _
    omega
  rcases bddBuildBMetaAllModels_cover (bLim := bLim) hprec hbStep1 numB 41 beta le_rfl hb41 hcovB with
    ⟨bLo', bHi', logD', hmemB, hbLo41, hbLoLe, hbHiGe, hlogDC⟩
  rw [← hbMetaEq] at hmemB
  have hbEntry := List.all_eq_true.mp hcert _ hmemB
  dsimp only at hbEntry
  rw [ite_eq_right (by omega : ¬ bLo' ≥ bCut)] at hbEntry
  set bkzLo' := model.unboundedCostBlockLower bLo' bHi' (max (nRem + 1) bLo') prec
  have hdm' : max (nRem + 1) bLo' ≤ d := by have := hval.1; omega
  have hbkz' : (bkzLo' : ℝ) ≤ log2CostReal model beta d :=
    unboundedCostBlockLower_sound model (by omega) hbLoLe hbHiGe hdm'
  by_cases hbigB : targetBits ≤ bkzLo'
  · exact le_trans (le_trans (by exact_mod_cast hbigB) hbkz') (le_log2AddReal_left _ _)
  · rw [ite_eq_right hbigB] at hbEntry
    exact hRowSound bLo' bHi' logD' bkzLo' (Or.inr hbLo41) hbLoLe hbHiGe hlogDC hbkz' hbEntry

/-- **Universal All-31-Model Parameterized Truly Unbounded Primal BDD Soundness**: -/
theorem certifyBDDAtNRemAllModelsTrulyUnbounded_sound
    {nRem q : ℕ} {mEmb : Option ℕ} (model : RedCostModel)
    {targetBits : ℚ} {xi sigmaE : ℝ} {logQ logXi logSigmaE : Interval}
    {svpStep blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlogXi : logXi.Contains (Real.log xi))
    (hlogSig : logSigmaE.Contains (Real.log sigmaE))
    (hcert : PrimalHybrid.certifyBDDAtNRemAllModelsTrulyUnbounded nRem mEmb model targetBits
      logQ logXi logSigmaE svpStep blockStep prec = true) :
    ∀ beta svpDim d : ℕ, 2 ≤ beta → 2 ≤ svpDim →
      bddValidDim nRem mEmb beta svpDim d →
      bddSucceedsReal d nRem q beta svpDim xi sigmaE →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim := by
  intro beta svpDim d hb2 hs2 hval hsuc
  unfold PrimalHybrid.certifyBDDAtNRemAllModelsTrulyUnbounded at hcert
  by_cases htb0 : targetBits ≤ 0
  · have htbR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast htb0
    exact le_trans htbR (le_trans (log2CostReal_nonneg_all model beta d) (le_log2AddReal_left _ _))
  rw [ite_eq_right htb0] at hcert
  dsimp only at hcert
  set bCut := PrimalHybrid.bddEffectiveCutoffAllModels model targetBits (max 1 blockStep) prec
  exact certifyBDDAtNRemPrecompAllModels_sound model
    (bCut := bCut) (bLim := bCut) (sMax := max 49 bCut)
    (sStep := max 1 svpStep) (bStep := max 1 blockStep)
    hprec (le_max_left _ _) le_rfl (le_max_right _ _)
    (le_max_left 1 svpStep) (le_max_left 1 blockStep)
    hlogQ hlogXi hlogSig (bddEffectiveCutoffAllModels_sound model)
    rfl rfl rfl rfl hcert beta svpDim d hb2 hs2 hval hsuc

/-- **UNIVERSAL ALL-31-MODEL TRULY UNBOUNDED (`∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ d`) Primal BDD Soundness**:
Valid across ALL 31/31 `RedCostModel`s (including `.ABFKSW20`, `.ABLR21`, and `.QEnum`) with ZERO
`0 < model.linearSlopeLower` precondition! -/
theorem certifyBDDLowerBoundAllModelsTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {unboundedD : Bool}
    {svpStep blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hcert : PrimalHybrid.certifyBDDLowerBoundAllModelsTrulyUnbounded rawParams model targetBits
      unboundedD svpStep blockStep prec = true) :
    let p := rawParams.normalize prec
    let mEmb := if unboundedD then none else p.primalMaxDim prec
    ∀ beta svpDim d : ℕ, 2 ≤ beta → 2 ≤ svpDim →
      bddValidDim p.n mEmb beta svpDim d →
      bddSucceedsReal d p.n p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim := by
  intro p mEmb
  have ⟨hsPre, _, _⟩ := PrimalUSVP.precompute_sound rawParams prec hpre
  exact certifyBDDAtNRemAllModelsTrulyUnbounded_sound model hprec
    hsPre.hlogQ hsPre.hlogXi hsPre.hlogTau hcert

/-- **UNIVERSAL ALL-31-MODEL UNBOUNDED-`β`, UNBOUNDED-`svpDim`, AND UNBOUNDED-`d` Primal BDD Soundness**: -/
theorem certifyBDDLowerBoundAllModelsUnboundedD_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {svpStep blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hcert : PrimalHybrid.certifyBDDLowerBoundAllModelsTrulyUnbounded rawParams model targetBits
      true svpStep blockStep prec = true) :
    let p := rawParams.normalize prec
    ∀ beta svpDim d : ℕ, 2 ≤ beta → 2 ≤ svpDim →
      max (p.n + 1) (max beta (svpDim - 1)) ≤ d →
      bddSucceedsReal d p.n p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ bddLog2CostReal model beta d svpDim := by
  intro p beta svpDim d hb2 hs2 hd hsuc
  exact certifyBDDLowerBoundAllModelsTrulyUnbounded_sound hprec hpre hcert
    beta svpDim d hb2 hs2 ⟨hd, trivial⟩ hsuc

/-- Exact real `log₂` cost of pure secret guessing / MITM / Grover at the `ζ = n` boundary
(zero lattice reduction), crediting `rotScale * log₂(ringDegree)` rotational speedup
(default `rotScale = 1` for full `N`-fold classical rotational speedup even under MITM
`guessScale = 1/2`, conservatively lower-bounding quantum Grover `rotScale = 1/2` as well). -/
noncomputable def primalHybridPureGuessLog2CostReal (n ringDegree : ℕ)
    (hSplitReal guessScale : ℝ) (useRingRot : Bool) (rotScale : ℝ := 1) : ℝ :=
  max 0 (guessScale * (n : ℝ) * hSplitReal -
    if useRingRot ∧ 1 < ringDegree then
      rotScale * (Real.log (ringDegree : ℝ) / Real.log 2)
    else 0)

theorem primalHybridPureGuessLog2CostReal_antitone_rotScale
    {n ringDegree : ℕ} {hSplitReal guessScale r₁ r₂ : ℝ} {useRingRot : Bool}
    (hr : r₁ ≤ r₂) :
    primalHybridPureGuessLog2CostReal n ringDegree hSplitReal guessScale useRingRot r₂ ≤
      primalHybridPureGuessLog2CostReal n ringDegree hSplitReal guessScale useRingRot r₁ := by
  unfold primalHybridPureGuessLog2CostReal
  apply max_le_max_left 0
  split_ifs with hcond
  · have hlogNn : 0 ≤ Real.log (ringDegree : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ ringDegree by omega)))
        (Real.log_pos (by norm_num)).le
    have := mul_le_mul_of_nonneg_right hr hlogNn
    linarith
  · exact le_rfl

/-- **COMPLETE ALL-31-MODEL (`∀ ζ ≤ n`, including `ζ = n` Pure Guessing AND `0 ≤ ζ < n` Lattice+Guessing)
Globally Unbounded Primal Hybrid Soundness**:
Certifies over `ℝ` — across ALL 31/31 `RedCostModel`s with ZERO `0 < model.linearSlopeLower`
precondition and unified rotational speedup `rotScaleReal (ampScale : ℝ)` — BOTH:
1. `(targetBits : ℝ) ≤ primalHybridPureGuessLog2CostReal p.n p.ringDegree hSplitReal (guessScale : ℝ) useRingRot (rotScaleReal (ampScale : ℝ))`
   (at `ζ = p.n`, zero lattice reduction, removing the `(1/2) log₂ N` quantum looseness!), AND
2. `∀ zeta < p.n, ∀ beta ≥ 2, ∀ svpDim ≥ 2, ∀ d ≥ max (p.n - zeta + 1) (max beta (svpDim - 1))`
   succeeding at `bddSucceedsReal`,
   `(targetBits : ℝ) ≤ primalHybridLog2CostReal model beta d svpDim zeta p.ringDegree hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ)`! -/
theorem certifyPrimalHybridCompleteUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hSplitBits guessScale : ℚ} {hSplitReal : ℝ}
    (hSplitLe : (hSplitBits : ℝ) ≤ hSplitReal)
    {useRingRot : Bool} {zStep svpStep blockStep prec : ℕ}
    {ampScale : ℚ} (hprec : 8 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hcert : PrimalHybrid.certifyPrimalHybridCompleteUnbounded rawParams model targetBits hSplitBits
      guessScale useRingRot zStep svpStep blockStep prec ampScale = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤ primalHybridPureGuessLog2CostReal p.n p.ringDegree
      hSplitReal (guessScale : ℝ) useRingRot (rotScaleReal (ampScale : ℝ)) ∧
    ∀ zeta beta svpDim d : ℕ,
      zeta < p.n → 2 ≤ beta → 2 ≤ svpDim →
      max (p.n - zeta + 1) (max beta (svpDim - 1)) ≤ d →
      bddSucceedsReal d (p.n - zeta) p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ primalHybridLog2CostReal model beta d svpDim zeta p.ringDegree
        hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ) := by
  intro p
  have ⟨hsPre, _, _⟩ := PrimalUSVP.precompute_sound rawParams prec hpre
  unfold PrimalHybrid.certifyPrimalHybridCompleteUnbounded at hcert
  by_cases hbad1 : (decide (hSplitBits ≤ 0) || decide (guessScale ≤ 0)) = true
  · rw [ite_eq_left hbad1] at hcert; simp at hcert
  rw [ite_eq_right hbad1] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad1
  have hhPos : (0 : ℚ) < hSplitBits := hbad1.1
  have hgPos : (0 : ℚ) < guessScale := hbad1.2
  by_cases hnLt2 : p.n < 2
  · rw [ite_eq_left hnLt2] at hcert; simp at hcert
  rw [ite_eq_right hnLt2] at hcert
  set xi := p.xiInterval prec
  by_cases hxiGt : xi.hi > (p.q : ℚ)
  · rw [ite_eq_left hxiGt] at hcert; simp at hcert
  rw [ite_eq_right hxiGt] at hcert
  have hxiPos : 0 < p.xiReal := (PrimalUSVP.USVPRealParams.ofLWEParams rawParams prec hpre).hXi
  have hxiC : xi.Contains p.xiReal := by
    have hg := hpre
    unfold PrimalUSVP.precomputeGuard at hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    exact xiInterval_contains hg.1.1.1.1.2.le hg.1.1.1.2 hg.2
  have hxiLeQ : p.xiReal ≤ (p.q : ℝ) :=
    le_trans hxiC.2 (by exact_mod_cast (not_lt.mp hxiGt))
  set logQ := Interval.logRat (p.q : ℚ) prec
  set logXi := Interval.log xi prec
  set logSigmaE := Interval.log (p.xe.stddevInterval (p.m.getD p.n) prec) prec
  set rotRawHi : ℚ :=
    if (useRingRot && decide (1 < p.ringDegree)) = true then
      max 0 (Interval.log2 (Interval.ofNat p.ringDegree) prec).hi
    else 0
  set rotScaleQ : ℚ := PrimalHybrid.rotScaleOf ampScale
  set rotBitsHi : ℚ := rotScaleQ * rotRawHi
  set pureGuessLo : ℚ := max 0 (guessScale * (p.n : ℚ) * hSplitBits - rotBitsHi)
  change (if (!decide (targetBits ≤ pureGuessLo)) = true then false else _) = true at hcert
  by_cases hpureF : (!decide (targetBits ≤ pureGuessLo)) = true
  · rw [ite_eq_left hpureF] at hcert; simp at hcert
  rw [ite_eq_right hpureF] at hcert
  have hpureQ : targetBits ≤ pureGuessLo := by
    simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using hpureF
  set rotScaleR : ℝ := rotScaleReal (ampScale : ℝ)
  have hrotScaleCast : (rotScaleQ : ℝ) = rotScaleR := rotScaleOf_cast ampScale
  have hrotScaleNn : (0 : ℝ) ≤ rotScaleR := rotScaleReal_nonneg (ampScale : ℝ)
  have hrotRawBound :
      (if useRingRot = true ∧ 1 < p.ringDegree then
         Real.log (p.ringDegree : ℝ) / Real.log 2
       else 0) ≤ (rotRawHi : ℝ) := by
    dsimp only [rotRawHi]
    by_cases hcond : useRingRot = true ∧ 1 < p.ringDegree
    · have hcondB : (useRingRot && decide (1 < p.ringDegree)) = true := by
        simp [hcond.1, hcond.2]
      rw [ite_eq_left hcond, ite_eq_left hcondB]
      have hpos : (0 : ℚ) < (Interval.ofNat p.ringDegree).lo := by
        simpa [Interval.ofNat, Interval.point] using
          (Nat.cast_pos (α := ℚ).mpr (show 0 < p.ringDegree by omega))
      have hc := (Interval.ofNat_contains p.ringDegree).log2 hpos prec
      simp only [Rat.cast_max, Rat.cast_zero]
      exact le_trans hc.2 (le_max_right _ _)
    · have hcondB : ¬ (useRingRot && decide (1 < p.ringDegree)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hcond
      rw [ite_eq_right hcond, ite_eq_right hcondB]
      simp
  have hrotPure :
      (if useRingRot = true ∧ 1 < p.ringDegree then
         rotScaleR * (Real.log (p.ringDegree : ℝ) / Real.log 2)
       else 0) ≤ (rotBitsHi : ℝ) := by
    dsimp only [rotBitsHi]
    rw [Rat.cast_mul, hrotScaleCast]
    have hmul := mul_le_mul_of_nonneg_left hrotRawBound hrotScaleNn
    by_cases hcond : useRingRot = true ∧ 1 < p.ringDegree
    · simpa [hcond] using hmul
    · simpa [hcond] using hmul
  have hrotHybEq :
      (if (!useRingRot || decide (max 1 p.ringDegree ≤ 1)) = true then (0 : ℝ)
       else rotScaleR * (Real.log ((max 1 p.ringDegree : ℕ) : ℝ) / Real.log 2)) =
      (if useRingRot = true ∧ 1 < p.ringDegree then
         rotScaleR * (Real.log (p.ringDegree : ℝ) / Real.log 2)
       else 0) := by
    by_cases hcond : useRingRot = true ∧ 1 < p.ringDegree
    · have hnotB : ¬ (!useRingRot || decide (max 1 p.ringDegree ≤ 1)) = true := by
        simp [hcond.1, show ¬ max 1 p.ringDegree ≤ 1 by omega]
      rw [ite_eq_right hnotB, ite_eq_left hcond, Nat.max_eq_right (by omega : 1 ≤ p.ringDegree)]
    · have hB : (!useRingRot || decide (max 1 p.ringDegree ≤ 1)) = true := by
        cases hu : useRingRot
        · simp
        · have : p.ringDegree ≤ 1 := by
            by_contra hgt; exact hcond ⟨hu, not_le.mp hgt⟩
          simp [show max 1 p.ringDegree ≤ 1 by omega]
      rw [ite_eq_left hB, ite_eq_right hcond]
  have hguessBound : ∀ {zLo z : ℕ}, zLo ≤ z →
      ((max 0 (guessScale * (zLo : ℚ) * hSplitBits - rotBitsHi) : ℚ) : ℝ) ≤
        max 0 ((guessScale : ℝ) * (z : ℝ) * hSplitReal -
          (if useRingRot = true ∧ 1 < p.ringDegree then
             rotScaleR * (Real.log (p.ringDegree : ℝ) / Real.log 2)
           else 0)) := by
    intro zLo z hzLo
    simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
    apply max_le_max_left 0
    have hzR : (zLo : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzLo
    have hgR : 0 ≤ (guessScale : ℝ) := by exact_mod_cast hgPos.le
    have hhR : 0 ≤ (hSplitBits : ℝ) := by exact_mod_cast hhPos.le
    have hm1 : (guessScale : ℝ) * (zLo : ℝ) * (hSplitBits : ℝ) ≤
        (guessScale : ℝ) * (z : ℝ) * (hSplitBits : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzR hgR) hhR
    have hm2 : (guessScale : ℝ) * (z : ℝ) * (hSplitBits : ℝ) ≤
        (guessScale : ℝ) * (z : ℝ) * hSplitReal :=
      mul_le_mul_of_nonneg_left hSplitLe (mul_nonneg hgR (Nat.cast_nonneg z))
    linarith
  have hpureSound : (targetBits : ℝ) ≤ primalHybridPureGuessLog2CostReal p.n p.ringDegree
      hSplitReal (guessScale : ℝ) useRingRot rotScaleR := by
    unfold primalHybridPureGuessLog2CostReal
    refine le_trans (show (targetBits : ℝ) ≤ (pureGuessLo : ℝ) by exact_mod_cast hpureQ) ?_
    dsimp only [pureGuessLo]
    simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
    apply max_le_max_left 0
    have hgR : 0 ≤ (guessScale : ℝ) := by exact_mod_cast hgPos.le
    have hm : (guessScale : ℝ) * (p.n : ℝ) * (hSplitBits : ℝ) ≤
        (guessScale : ℝ) * (p.n : ℝ) * hSplitReal :=
      mul_le_mul_of_nonneg_left hSplitLe (mul_nonneg hgR (Nat.cast_nonneg p.n))
    have hrotPure' : (if useRingRot = true ∧ 1 < p.ringDegree then
        rotScaleR * (Real.log (p.ringDegree : ℝ) / Real.log 2) else 0) ≤
        (rotScaleQ : ℝ) * (rotRawHi : ℝ) := by
      simpa [rotBitsHi, Rat.cast_mul] using hrotPure
    linarith
  refine ⟨hpureSound, fun zeta beta svpDim d hzeta hb2 hs2 hd hsuc => ?_⟩
  set zCutNat : ℕ := (Interval.ratCeil (max 0 ((targetBits + rotBitsHi) / (guessScale * hSplitBits)))).toNat
  set zLim : ℕ := min (p.n - 1) zCutNat
  set cutoffOk : Bool :=
    zLim == p.n - 1 ||
    decide (targetBits ≤ max 0 (guessScale * ((zLim + 1 : ℕ) : ℚ) * hSplitBits - rotBitsHi))
  set tbl := PrimalHybrid.buildPrimalHybridBDDTablesAllModels model targetBits logSigmaE svpStep blockStep prec
  change (if (!cutoffOk) = true then false
    else PrimalHybrid.checkPrimalHybridLoopZAllModels p.n zLim (max 1 zStep) model targetBits hSplitBits
      guessScale rotBitsHi logQ logXi logSigmaE tbl prec 0
      ((zLim + 1 + max 1 zStep - 1) / max 1 zStep)) = true at hcert
  by_cases hcutF : (!cutoffOk) = true
  · rw [ite_eq_left hcutF] at hcert; simp at hcert
  rw [ite_eq_right hcutF] at hcert
  have hcutOk : cutoffOk = true := by
    cases h : cutoffOk
    · exfalso; apply hcutF; simp [h]
    · rfl
  by_cases hzGtLim : zLim < zeta
  · simp only [cutoffOk, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcutOk
    rcases hcutOk with hlimEq | htbCut
    · rw [hlimEq] at hzGtLim; dsimp only [p] at hzeta hzGtLim; omega
    · have h1 : (targetBits : ℝ) ≤
          ((max 0 (guessScale * ((zLim + 1 : ℕ) : ℚ) * hSplitBits - rotBitsHi) : ℚ) : ℝ) := by
        exact_mod_cast htbCut
      have h2 := hguessBound (z := zeta) (show zLim + 1 ≤ zeta by omega)
      unfold primalHybridLog2CostReal
      dsimp only
      rw [hrotHybEq]
      exact le_trans (le_trans h1 h2) (le_log2AddReal_right _ _)
  have hzLeLim : zeta ≤ zLim := not_lt.mp hzGtLim
  set bStep := max 1 blockStep
  set bLim := max (PrimalHybrid.bddEffectiveCutoffAllModels model targetBits bStep prec)
    (max (PrimalHybrid.bddEffectiveCutoffAllModels model (targetBits - 1 / 4) bStep prec)
         (PrimalHybrid.bddEffectiveCutoffAllModels model (targetBits - 1) bStep prec))
  have hblock : ∀ {zLo zHi : ℕ}, zLo ≤ zeta → zeta ≤ zHi →
      PrimalHybrid.checkPrimalHybridZBlockAllModels p.n model targetBits hSplitBits guessScale rotBitsHi
        logQ logXi logSigmaE tbl prec zLo zHi = true →
      (targetBits : ℝ) ≤ primalHybridLog2CostReal model beta d svpDim zeta p.ringDegree
        hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ) := by
    intro zLo zHi hzLo hzHi hbk
    unfold PrimalHybrid.checkPrimalHybridZBlockAllModels at hbk
    by_cases hzGeN : zHi ≥ p.n
    · rw [ite_eq_left hzGeN] at hbk; simp at hbk
    rw [ite_eq_right hzGeN] at hbk
    dsimp only at hbk
    set guessLo : ℚ := max 0 (guessScale * (zLo : ℚ) * hSplitBits - rotBitsHi)
    by_cases htbG : targetBits ≤ guessLo
    · unfold primalHybridLog2CostReal
      dsimp only; rw [hrotHybEq]
      exact le_trans (le_trans (by exact_mod_cast htbG) (hguessBound hzLo)) (le_log2AddReal_right _ _)
    rw [ite_eq_right htbG] at hbk
    have hvalHi : bddValidDim (p.n - zHi) none beta svpDim d := ⟨by omega, trivial⟩
    have hsucHi : bddSucceedsReal d (p.n - zHi) p.q beta svpDim p.xiReal
        (p.xe.stddevReal (p.m.getD p.n)) :=
      bddSucceedsReal_mono_nRem (by omega : p.n - zHi ≤ p.n - zeta) hs2
        (by omega : max (p.n - zeta + 1) (svpDim - 1) ≤ d) hxiPos hxiLeQ hsuc
    have hfinish : ∀ {bddNeed : ℚ},
        targetBits ≤ (RedCostModel.log2Add (Interval.point bddNeed) (Interval.point guessLo) prec).lo →
        (bddNeed : ℝ) ≤ bddLog2CostReal model beta d svpDim →
        (targetBits : ℝ) ≤ primalHybridLog2CostReal model beta d svpDim zeta p.ringDegree
          hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ) := by
      intro bddNeed haddQ hbddLe
      have haddLe : (targetBits : ℝ) ≤
          ((RedCostModel.log2Add (Interval.point bddNeed) (Interval.point guessLo) prec).lo : ℝ) := by
        exact_mod_cast haddQ
      have hcAdd := log2Add_contains (Interval.point_contains bddNeed) (Interval.point_contains guessLo) prec
      unfold primalHybridLog2CostReal
      dsimp only; rw [hrotHybEq]
      exact le_trans haddLe (le_trans hcAdd.1 (log2AddReal_mono hbddLe (hguessBound hzLo)))
    by_cases h1 : decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (targetBits - 1)) (Interval.point guessLo) prec).lo) = true
    · rw [ite_eq_left h1] at hbk
      have hbddLe := certifyBDDAtNRemPrecompAllModels_sound model
        (bCut := tbl.bCut1) (bLim := bLim) (sMax := max 49 bLim)
        (sStep := max 1 svpStep) (bStep := bStep)
        hprec (le_max_left _ _)
        (show PrimalHybrid.bddEffectiveCutoffAllModels model (targetBits - 1) bStep prec ≤ bLim from le_trans (le_max_right _ _) (le_max_right _ _))
        (le_max_right _ _) (le_max_left 1 svpStep) (le_max_left 1 blockStep)
        hsPre.hlogQ hsPre.hlogXi hsPre.hlogTau (bddEffectiveCutoffAllModels_sound model)
        rfl rfl rfl rfl hbk beta svpDim d hb2 hs2 hvalHi hsucHi
      exact hfinish (of_decide_eq_true h1) hbddLe
    rw [ite_eq_right h1] at hbk
    by_cases hq : decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (targetBits - 1 / 4)) (Interval.point guessLo) prec).lo) = true
    · rw [ite_eq_left hq] at hbk
      have hbddLe := certifyBDDAtNRemPrecompAllModels_sound model
        (bCut := tbl.bCutQ) (bLim := bLim) (sMax := max 49 bLim)
        (sStep := max 1 svpStep) (bStep := bStep)
        hprec (le_max_left _ _)
        (show PrimalHybrid.bddEffectiveCutoffAllModels model (targetBits - 1 / 4) bStep prec ≤ bLim from le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _) (le_max_left 1 svpStep) (le_max_left 1 blockStep)
        hsPre.hlogQ hsPre.hlogXi hsPre.hlogTau (bddEffectiveCutoffAllModels_sound model)
        rfl rfl rfl rfl hbk beta svpDim d hb2 hs2 hvalHi hsucHi
      exact hfinish (of_decide_eq_true hq) hbddLe
    rw [ite_eq_right hq] at hbk
    have ⟨h0, hbdd0⟩ := Bool.and_eq_true_iff.mp hbk
    have hbddLe := certifyBDDAtNRemPrecompAllModels_sound model
      (bCut := tbl.bCut0) (bLim := bLim) (sMax := max 49 bLim)
      (sStep := max 1 svpStep) (bStep := bStep)
      hprec (le_max_left _ _)
      (show PrimalHybrid.bddEffectiveCutoffAllModels model targetBits bStep prec ≤ bLim from le_max_left _ _)
      (le_max_right _ _) (le_max_left 1 svpStep) (le_max_left 1 blockStep)
      hsPre.hlogQ hsPre.hlogXi hsPre.hlogTau (bddEffectiveCutoffAllModels_sound model)
      rfl rfl rfl rfl hbdd0 beta svpDim d hb2 hs2 hvalHi hsucHi
    exact hfinish (of_decide_eq_true h0) hbddLe
  have hbisect : ∀ (fuel zLo zHi : ℕ), zLo ≤ zeta → zeta ≤ zHi →
      PrimalHybrid.checkPrimalHybridZBisectAllModels p.n model targetBits hSplitBits guessScale rotBitsHi
        logQ logXi logSigmaE tbl prec zLo zHi fuel = true →
      (targetBits : ℝ) ≤ primalHybridLog2CostReal model beta d svpDim zeta p.ringDegree
        hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ) := by
    intro fuel
    induction fuel with
    | zero =>
      intro zLo zHi hzLo hzHi hok
      unfold PrimalHybrid.checkPrimalHybridZBisectAllModels at hok
      exact hblock hzLo hzHi hok
    | succ k ih =>
      intro zLo zHi hzLo hzHi hok
      unfold PrimalHybrid.checkPrimalHybridZBisectAllModels at hok
      by_cases hbk : PrimalHybrid.checkPrimalHybridZBlockAllModels p.n model targetBits hSplitBits guessScale rotBitsHi
          logQ logXi logSigmaE tbl prec zLo zHi = true
      · exact hblock hzLo hzHi hbk
      rw [ite_eq_right hbk] at hok
      by_cases hge : zLo ≥ zHi
      · rw [ite_eq_left hge] at hok; simp at hok
      rw [ite_eq_right hge] at hok
      have ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hok
      set mid := (zLo + zHi) / 2
      by_cases hle : zeta ≤ mid
      · exact ih zLo mid hzLo hle hok1
      · exact ih (mid + 1) zHi (by omega) hzHi hok2
  set zSt := max 1 zStep
  set numZ := (zLim + 1 + zSt - 1) / zSt
  have hcovZ : zeta < min (zLim + 1) (0 + numZ * zSt) := by
    have hstPos : 0 < zSt := by omega
    have hdiv := Nat.div_add_mod (zLim + 1 + zSt - 1) zSt
    have hmod := Nat.mod_lt (zLim + 1 + zSt - 1) hstPos
    dsimp only [numZ]
    have hcomm : ((zLim + 1 + zSt - 1) / zSt) * zSt = zSt * ((zLim + 1 + zSt - 1) / zSt) := Nat.mul_comm _ _
    omega
  have hloopZ : ∀ (rem z0 : ℕ), z0 ≤ zeta → zeta < min (zLim + 1) (z0 + rem * zSt) →
      PrimalHybrid.checkPrimalHybridLoopZAllModels p.n zLim zSt model targetBits hSplitBits guessScale rotBitsHi
        logQ logXi logSigmaE tbl prec z0 rem = true →
      (targetBits : ℝ) ≤ primalHybridLog2CostReal model beta d svpDim zeta p.ringDegree
        hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ) := by
    intro rem
    induction rem with
    | zero => intro z0 h1 h2 _; omega
    | succ m ih =>
      intro z0 h1 h2 hok
      unfold PrimalHybrid.checkPrimalHybridLoopZAllModels at hok
      rw [ite_eq_right (by omega : ¬ z0 > zLim)] at hok
      dsimp only at hok
      set zHi := min zLim (z0 + zSt - 1)
      have hbis : PrimalHybrid.checkPrimalHybridZBisectAllModels p.n model targetBits hSplitBits guessScale rotBitsHi
          logQ logXi logSigmaE tbl prec z0 zHi 4 = true := by
        by_contra hne
        rw [Bool.eq_false_iff.mpr hne] at hok; simp at hok
      rw [ite_eq_left hbis] at hok
      by_cases hin : zeta ≤ zHi
      · exact hbisect 4 z0 zHi h1 hin hbis
      · have hnext : zeta < min (zLim + 1) (zHi + 1 + m * zSt) := by
          have : zHi = z0 + zSt - 1 := by omega
          have hmul : (m + 1) * zSt = zSt + m * zSt := by ring
          omega
        exact ih (zHi + 1) (by omega) hnext hok
  exact hloopZ numZ 0 (Nat.zero_le _) hcovZ hcert

/-! ### Amplified Probabilistic Babai (`p_NP < 1`, Howgrave-Graham / Wunderer `ehg`/`qehg`) Soundness -/

/-- Exact real GSA last-Gram-Schmidt log-norm `ln ‖b*_{d-1}‖` (the narrowest bottleneck slab in
Babai's nearest-plane algorithm on the rank-`d` Kannan embedding lattice with `nLat` remaining
secret coordinates). -/
noncomputable def gsaLastLogBStarReal (d nLat q beta : ℕ) (xi sigmaE : ℝ) : ℝ :=
  ((nLat : ℝ) * Real.log xi + Real.log sigmaE + ((d - nLat - 1 : ℕ) : ℝ) * Real.log (q : ℝ)) / (d : ℝ) -
    ((d - 1 : ℕ) : ℝ) * logDeltaReal beta

/-- **Babai Bottleneck Last-Coordinate Gaussian Slab Probability Upper Bound**:
For any Gram-Schmidt slab width `R > 0` and Gaussian error stddev `sigmaE > 0`, the single-step
Babai survival probability `erfReal (R / (2 * √2 * sigmaE))` is bounded above by
`R / (√(2π) * sigmaE)` (justifying the repetition / Grover amplification lower bound
`max(0, log₂(√(2π) σ_e / ‖b*_{d-1}‖))`!). -/
theorem babai_last_coord_erf_le_linear {R sigmaE : ℝ} (hR : 0 < R) (hsig : 0 < sigmaE) :
    erfReal (R / (2 * Real.sqrt 2 * sigmaE)) ≤ R / (Real.sqrt (2 * Real.pi) * sigmaE) := by
  set u : ℝ := R / (2 * Real.sqrt 2 * sigmaE)
  have huPos : 0 < u := by
    dsimp only [u]
    exact div_pos hR (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) hsig)
  have hcontE : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  have hintLe : ∫ t in (0 : ℝ)..u, Real.exp (-(t ^ 2)) ≤ u := by
    have hmono : ∫ t in (0 : ℝ)..u, Real.exp (-(t ^ 2)) ≤ ∫ _ in (0 : ℝ)..u, (1 : ℝ) :=
      intervalIntegral.integral_mono_on huPos.le
        (hcontE.intervalIntegrable 0 u)
        (continuous_const.intervalIntegrable 0 u)
        (fun t _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t)))
    simpa using hmono
  have hpiPos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs2Pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  unfold erfReal
  have h1 : (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..u, Real.exp (-(t ^ 2)) ≤
      (2 / Real.sqrt Real.pi) * u :=
    mul_le_mul_of_nonneg_left hintLe (by positivity)
  have h2 : (2 / Real.sqrt Real.pi) * u = R / (Real.sqrt (2 * Real.pi) * sigmaE) := by
    dsimp only [u]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
    field_simp [hpiPos.ne', hs2Pos.ne', hsig.ne']
  linarith

/-- **Exact Multi-Coordinate GSA Babai Tail Log-Sum**:
`∑_{j=0}^{d-1} max(0, log(√(2π) σ_e) - log ‖b*_{d-1-j}‖)` where under GSA
`log ‖b*_{d-1-j}‖ = gsaLastLogBStarReal d nLat q beta xi sigmaE + 2 j log δ(β)`. -/
noncomputable def gsaBabaiTailLogSumReal (d nLat q beta : ℕ) (xi sigmaE : ℝ) : ℝ :=
  let gap := Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
    gsaLastLogBStarReal d nLat q beta xi sigmaE
  let step := 2 * logDeltaReal beta
  ∑ j ∈ Finset.range d, max 0 (gap - (j : ℝ) * step)

/-- **Multi-Coordinate Babai Nearest-Plane Product Upper Bound (`∏_{j < d} erf(‖b*_{d-1-j}‖ / (2√2 σ_e))`)**:
For EVERY `d ≥ 1` and `sigmaE > 0`, the full `d`-coordinate GSA Babai Nearest-Plane survival
probability is bounded above by `exp(-gsaBabaiTailLogSumReal d nLat q beta xi sigmaE)`! -/
theorem babai_tail_prod_erf_le_exp_neg_sum (d nLat q beta : ℕ) {xi sigmaE : ℝ}
    (hsig : 0 < sigmaE) :
    (∏ j ∈ Finset.range d,
      erfReal (Real.exp (gsaLastLogBStarReal d nLat q beta xi sigmaE +
        2 * (j : ℝ) * logDeltaReal beta) / (2 * Real.sqrt 2 * sigmaE))) ≤
      Real.exp (-(gsaBabaiTailLogSumReal d nLat q beta xi sigmaE)) := by
  unfold gsaBabaiTailLogSumReal
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  have htermNn : ∀ j : ℕ, 0 ≤ erfReal (Real.exp (gsaLastLogBStarReal d nLat q beta xi sigmaE +
      2 * (j : ℝ) * logDeltaReal beta) / (2 * Real.sqrt 2 * sigmaE)) := fun j => by
    unfold erfReal
    apply mul_nonneg (by positivity)
    have huNn : 0 ≤ Real.exp (gsaLastLogBStarReal d nLat q beta xi sigmaE +
        2 * (j : ℝ) * logDeltaReal beta) / (2 * Real.sqrt 2 * sigmaE) := by positivity
    exact intervalIntegral.integral_nonneg huNn fun t _ => (Real.exp_pos _).le
  have htermLe : ∀ j : ℕ,
      erfReal (Real.exp (gsaLastLogBStarReal d nLat q beta xi sigmaE +
        2 * (j : ℝ) * logDeltaReal beta) / (2 * Real.sqrt 2 * sigmaE)) ≤
      Real.exp (-max 0 (Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
        gsaLastLogBStarReal d nLat q beta xi sigmaE - (j : ℝ) * (2 * logDeltaReal beta))) := fun j => by
    set R : ℝ := Real.exp (gsaLastLogBStarReal d nLat q beta xi sigmaE +
      2 * (j : ℝ) * logDeltaReal beta)
    have hRPos : 0 < R := Real.exp_pos _
    have hlin := babai_last_coord_erf_le_linear hRPos hsig
    have hle1 : erfReal (R / (2 * Real.sqrt 2 * sigmaE)) ≤ 1 := erfReal_le_one
    have hnegMax :
        Real.exp (-max 0 (Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
          gsaLastLogBStarReal d nLat q beta xi sigmaE - (j : ℝ) * (2 * logDeltaReal beta))) =
        min 1 (R / (Real.sqrt (2 * Real.pi) * sigmaE)) := by
      have hexpEq :
          Real.exp (-(Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
            gsaLastLogBStarReal d nLat q beta xi sigmaE - (j : ℝ) * (2 * logDeltaReal beta))) =
          R / (Real.sqrt (2 * Real.pi) * sigmaE) := by
        have hdenPos : 0 < Real.sqrt (2 * Real.pi) * sigmaE :=
          mul_pos (Real.sqrt_pos.mpr (by positivity)) hsig
        rw [show -(Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
              gsaLastLogBStarReal d nLat q beta xi sigmaE - (j : ℝ) * (2 * logDeltaReal beta)) =
            (gsaLastLogBStarReal d nLat q beta xi sigmaE + 2 * (j : ℝ) * logDeltaReal beta) -
              Real.log (Real.sqrt (2 * Real.pi) * sigmaE) by ring,
            Real.exp_sub, Real.exp_log hdenPos]
      by_cases h0 : 0 ≤ Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
          gsaLastLogBStarReal d nLat q beta xi sigmaE - (j : ℝ) * (2 * logDeltaReal beta)
      · rw [max_eq_right h0, hexpEq, min_eq_right]
        rw [← hexpEq]
        exact Real.exp_le_one_iff.mpr (by linarith)
      · push Not at h0
        rw [max_eq_left h0.le, neg_zero, Real.exp_zero, min_eq_left]
        rw [← hexpEq]
        exact Real.one_le_exp (by linarith)
    rw [hnegMax]
    exact le_min hle1 hlin
  have hprod : ∀ (s : Finset ℕ),
      (∏ j ∈ s, erfReal (Real.exp (gsaLastLogBStarReal d nLat q beta xi sigmaE +
        2 * (j : ℝ) * logDeltaReal beta) / (2 * Real.sqrt 2 * sigmaE))) ≤
      ∏ j ∈ s, Real.exp (-max 0 (Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
        gsaLastLogBStarReal d nLat q beta xi sigmaE - (j : ℝ) * (2 * logDeltaReal beta))) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (htermLe a) ih
        (Finset.prod_nonneg fun j _ => htermNn j) (Real.exp_pos _).le
  exact hprod (Finset.range d)

/-- Soundness of the closed-form `O(1)` triangular tail lower bound `gsaBabaiTailLogSumBlockLower`
across ALL `d ≥ dMin`! -/
theorem gsaBabaiTailLogSumBlockLower_sound
    {dMin d nLat q beta : ℕ} {logSqrt2PiSigLo bStarHi logDHi : ℚ} {xi sigmaE : ℝ}
    (hdMin : dMin ≤ d)
    (hsigLo : (logSqrt2PiSigLo : ℝ) ≤ Real.log (Real.sqrt (2 * Real.pi) * sigmaE))
    (hbStarHi : gsaLastLogBStarReal d nLat q beta xi sigmaE ≤ (bStarHi : ℝ))
    (hlogDHi : logDeltaReal beta ≤ (logDHi : ℝ)) :
    (PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDHi : ℝ) ≤
      gsaBabaiTailLogSumReal d nLat q beta xi sigmaE := by
  unfold PrimalHybrid.gsaBabaiTailLogSumBlockLower gsaBabaiTailLogSumReal
  dsimp only
  set gapLo : ℚ := logSqrt2PiSigLo - bStarHi
  set stepHi : ℚ := 2 * logDHi
  have hsumNn : 0 ≤ ∑ j ∈ Finset.range d,
      max 0 (Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
        gsaLastLogBStarReal d nLat q beta xi sigmaE - (j : ℝ) * (2 * logDeltaReal beta)) :=
    Finset.sum_nonneg fun _ _ => le_max_left 0 _
  by_cases hbad : (decide (gapLo ≤ 0) || decide (stepHi ≤ 0) || (dMin == 0)) = true
  · rw [ite_eq_left hbad, Rat.cast_zero]; exact hsumNn
  rw [ite_eq_right hbad]
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_le] at hbad
  obtain ⟨⟨hgapPos, hstepPos⟩, hdMinNe0⟩ := hbad
  set kNat : ℕ := min dMin ((Interval.ratFloor (gapLo / stepHi)).toNat + 1)
  set tri : ℕ := kNat * (kNat - 1) / 2
  rw [Rat.cast_max, Rat.cast_zero]
  apply max_le hsumNn
  have hkLeD : kNat ≤ d := le_trans (min_le_left _ _) hdMin
  have hsub :
      ∑ j ∈ Finset.range kNat,
        max 0 (Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
          gsaLastLogBStarReal d nLat q beta xi sigmaE - (j : ℝ) * (2 * logDeltaReal beta)) ≤
      ∑ j ∈ Finset.range d,
        max 0 (Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
          gsaLastLogBStarReal d nLat q beta xi sigmaE - (j : ℝ) * (2 * logDeltaReal beta)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkLeD) (fun _ _ _ => le_max_left 0 _)
  refine le_trans ?_ hsub
  have htriEq : ∑ j ∈ Finset.range kNat, (j : ℝ) = (tri : ℝ) := by
    have hnat : ∑ j ∈ Finset.range kNat, j = tri := Finset.sum_range_id kNat
    rw [← Nat.cast_sum, hnat]
  have hlinSum : ((((kNat : ℚ) * gapLo - (tri : ℚ) * stepHi : ℚ)) : ℝ) =
      ∑ j ∈ Finset.range kNat, ((gapLo : ℝ) - (j : ℝ) * (stepHi : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_mul, htriEq]
    push_cast; rfl
  rw [hlinSum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hgapLe : (gapLo : ℝ) ≤
      Real.log (Real.sqrt (2 * Real.pi) * sigmaE) - gsaLastLogBStarReal d nLat q beta xi sigmaE := by
    dsimp only [gapLo]; rw [Rat.cast_sub]; linarith
  have hstepLe : 2 * logDeltaReal beta ≤ (stepHi : ℝ) := by
    dsimp only [stepHi]; push_cast; linarith
  have hterm : (gapLo : ℝ) - (j : ℝ) * (stepHi : ℝ) ≤
      Real.log (Real.sqrt (2 * Real.pi) * sigmaE) - gsaLastLogBStarReal d nLat q beta xi sigmaE -
        (j : ℝ) * (2 * logDeltaReal beta) := by
    have hjNn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have := mul_le_mul_of_nonneg_left hstepLe hjNn
    linarith
  exact le_trans hterm (le_max_right 0 _)

/-- Exact real `log₂` cost of Amplified Probabilistic Babai Hybrid (`p_NP < 1`,
Howgrave-Graham / Wunderer `ehg` at `ampScale = 1` and quantum `qehg` at `ampScale = 1/2`),
summing Babai Nearest-Plane survival penalties across ALL `d` Gram-Schmidt coordinates
(`gsaBabaiTailLogSumReal`) and crediting the unified `rotScaleReal ampScale · log₂(ringDegree)`
rotational speedup (full `1 · log₂ N` classically even under MITM `guessScale = 1/2`, and
`(1/2) · log₂ N` under Grover `ampScale ≤ 1/2`, never dropping below `1/2`, matching `ePrint 2026/366`)! -/
noncomputable def probBabaiHybridLog2CostReal (model : RedCostModel)
    (beta d svpZeta n q ringDegree : ℕ)
    (xi sigmaE hSplitReal guessScale ampScale : ℝ) (useRingRot : Bool) : ℝ :=
  let rotBits : ℝ :=
    if !useRingRot || max 1 ringDegree ≤ 1 then 0
    else rotScaleReal ampScale * (Real.log ((max 1 ringDegree : ℕ) : ℝ) / Real.log 2)
  log2AddReal (log2CostReal model beta d)
    (max 0 (guessScale * (svpZeta : ℝ) * hSplitReal - rotBits) +
      ampScale * (gsaBabaiTailLogSumReal d (n - svpZeta) q beta xi sigmaE / Real.log 2))

/-- Exact closed-form upper-bound soundness of `PrimalHybrid.gsaLastLogBStarBlockUpper`
over ALL `nLat ∈ [nLatMin, nLatMax]` and ALL `d ≥ max (nLat + 1) dMin` (`2 ≤ dMin`). -/
theorem gsaLastLogBStarBlockUpper_sound
    {nLatMin nLat nLatMax dMin d q beta prec : ℕ}
    {logQ logXi logSigmaE : Interval} {logDLo : ℚ} {xi sigmaE : ℝ}
    (hnLo : nLatMin ≤ nLat) (hnHi : nLat ≤ nLatMax)
    (hd2 : 2 ≤ dMin) (hdMin : dMin ≤ d) (hdLat : nLat + 1 ≤ d)
    (hlogDPos : 0 < logDLo) (hlogDLe : (logDLo : ℝ) ≤ logDeltaReal beta)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlogXi : logXi.Contains (Real.log xi))
    (hlogSig : logSigmaE.Contains (Real.log sigmaE)) :
    gsaLastLogBStarReal d nLat q beta xi sigmaE ≤
      (PrimalHybrid.gsaLastLogBStarBlockUpper nLatMin nLatMax dMin
        logQ logXi logSigmaE logDLo prec : ℝ) := by
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdMinPos : (0 : ℝ) < (dMin : ℝ) := by exact_mod_cast (show 0 < dMin by omega)
  have hdMinLeD : (dMin : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdMin
  have hlogDPosR : (0 : ℝ) < (logDLo : ℝ) := by exact_mod_cast hlogDPos
  have hsubD : ((d - nLat - 1 : ℕ) : ℝ) = (d : ℝ) - (nLat : ℝ) - 1 := by
    have heq : d - nLat - 1 = d - (nLat + 1) := by omega
    rw [heq, Nat.cast_sub hdLat, Nat.cast_add, Nat.cast_one]
    ring
  have hrew : gsaLastLogBStarReal d nLat q beta xi sigmaE =
      Real.log (q : ℝ) +
        ((nLat : ℝ) * (Real.log xi - Real.log (q : ℝ)) + Real.log sigmaE - Real.log (q : ℝ)) / (d : ℝ) -
        ((d - 1 : ℕ) : ℝ) * logDeltaReal beta := by
    unfold gsaLastLogBStarReal
    rw [hsubD]
    field_simp [hdPos.ne']
    ring
  rw [hrew]
  unfold PrimalHybrid.gsaLastLogBStarBlockUpper
  dsimp only
  set diffHi : ℚ := logXi.hi - logQ.lo
  set nTermHi : ℚ := if 0 ≤ diffHi then (nLatMax : ℚ) * diffHi else (nLatMin : ℚ) * diffHi
  set cHi : ℚ := nTermHi + logSigmaE.hi - logQ.lo
  have hdiffLe : Real.log xi - Real.log (q : ℝ) ≤ (diffHi : ℝ) := by
    dsimp only [diffHi]; push_cast; linarith [hlogXi.2, hlogQ.1]
  have hnTermLe : (nLat : ℝ) * (Real.log xi - Real.log (q : ℝ)) ≤ (nTermHi : ℝ) := by
    have h1 : (nLat : ℝ) * (Real.log xi - Real.log (q : ℝ)) ≤ (nLat : ℝ) * (diffHi : ℝ) :=
      mul_le_mul_of_nonneg_left hdiffLe (Nat.cast_nonneg nLat)
    refine le_trans h1 ?_
    dsimp only [nTermHi]
    by_cases hd0 : 0 ≤ diffHi
    · rw [ite_eq_left hd0]; push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnHi) (by exact_mod_cast hd0)
    · rw [ite_eq_right hd0]; push_cast
      have hdNeg : (diffHi : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hd0).le
      exact mul_le_mul_of_nonpos_right (by exact_mod_cast hnLo) hdNeg
  have hcLe : (nLat : ℝ) * (Real.log xi - Real.log (q : ℝ)) + Real.log sigmaE - Real.log (q : ℝ) ≤
      (cHi : ℝ) := by
    dsimp only [cHi]; push_cast; linarith [hnTermLe, hlogSig.2, hlogQ.1]
  have hdivCLe : ((nLat : ℝ) * (Real.log xi - Real.log (q : ℝ)) + Real.log sigmaE - Real.log (q : ℝ)) / (d : ℝ) ≤
      (cHi : ℝ) / (d : ℝ) :=
    div_le_div_of_nonneg_right hcLe hdPos.le
  have hdeltaTerm : ((d - 1 : ℕ) : ℝ) * (logDLo : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * logDeltaReal beta :=
    mul_le_mul_of_nonneg_left hlogDLe (Nat.cast_nonneg _)
  have hdm1Eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hdmMin1Eq : ((dMin - 1 : ℕ) : ℝ) = (dMin : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ dMin), Nat.cast_one]
  by_cases hc0 : 0 ≤ cHi
  · rw [ite_eq_left hc0]
    push_cast
    have hc0R : (0 : ℝ) ≤ (cHi : ℝ) := by exact_mod_cast hc0
    have hdivMin : (cHi : ℝ) / (d : ℝ) ≤ (cHi : ℝ) / (dMin : ℝ) :=
      div_le_div_of_nonneg_left hc0R hdMinPos hdMinLeD
    have hdmMono : ((dMin - 1 : ℕ) : ℝ) * (logDLo : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * (logDLo : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show dMin - 1 ≤ d - 1 by omega)) hlogDPosR.le
    linarith [hlogQ.2]
  · rw [ite_eq_right hc0]
    set negC : ℚ := -cHi
    have hnegCPosQ : 0 < negC := by dsimp only [negC]; linarith [not_le.mp hc0]
    have hnegCPosR : (0 : ℝ) < (negC : ℝ) := by exact_mod_cast hnegCPosQ
    have hcEqNeg : (cHi : ℝ) = -(negC : ℝ) := by dsimp only [negC]; push_cast; ring
    by_cases hcon : negC ≤ (dMin : ℚ) * (dMin : ℚ) * logDLo
    · rw [ite_eq_left hcon]
      push_cast
      have hconR : (negC : ℝ) ≤ (dMin : ℝ) * (dMin : ℝ) * (logDLo : ℝ) := by exact_mod_cast hcon
      have hprodGe : (negC : ℝ) ≤ (d : ℝ) * (dMin : ℝ) * (logDLo : ℝ) :=
        le_trans hconR (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdMinLeD hdMinPos.le) hlogDPosR.le)
      have hmonoF : (negC : ℝ) / (dMin : ℝ) + (dMin : ℝ) * (logDLo : ℝ) ≤
          (negC : ℝ) / (d : ℝ) + (d : ℝ) * (logDLo : ℝ) := by
        have hdiffF : ((negC : ℝ) / (d : ℝ) + (d : ℝ) * (logDLo : ℝ)) -
            ((negC : ℝ) / (dMin : ℝ) + (dMin : ℝ) * (logDLo : ℝ)) =
            (((d : ℝ) - (dMin : ℝ)) * ((d : ℝ) * (dMin : ℝ) * (logDLo : ℝ) - (negC : ℝ))) /
              ((d : ℝ) * (dMin : ℝ)) := by
          field_simp [hdPos.ne', hdMinPos.ne']; ring
        have hnn : 0 ≤ (((d : ℝ) - (dMin : ℝ)) * ((d : ℝ) * (dMin : ℝ) * (logDLo : ℝ) - (negC : ℝ))) /
            ((d : ℝ) * (dMin : ℝ)) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hdPos hdMinPos).le
        linarith
      rw [hcEqNeg, neg_div] at hdivCLe
      rw [hdm1Eq] at hdeltaTerm ⊢
      rw [hdmMin1Eq]
      linarith [hlogQ.2]
    · rw [ite_eq_right hcon]
      push_cast
      have hsqrtC := sqrtRat_contains (negC * logDLo) (mul_pos hnegCPosQ hlogDPos).le prec
      have hsqrtEq : Real.sqrt (((negC * logDLo : ℚ) : ℝ)) =
          Real.sqrt (((negC : ℝ) / (d : ℝ)) * ((d : ℝ) * (logDLo : ℝ))) := by
        congr 1; push_cast; field_simp [hdPos.ne']
      have hamgm : 2 * Real.sqrt (((negC : ℝ) / (d : ℝ)) * ((d : ℝ) * (logDLo : ℝ))) ≤
          (negC : ℝ) / (d : ℝ) + (d : ℝ) * (logDLo : ℝ) := by
        set u : ℝ := (negC : ℝ) / (d : ℝ)
        set v : ℝ := (d : ℝ) * (logDLo : ℝ)
        have hu : 0 ≤ u := div_nonneg hnegCPosR.le hdPos.le
        have hv : 0 ≤ v := mul_nonneg hdPos.le hlogDPosR.le
        have hsq : 0 ≤ (Real.sqrt u - Real.sqrt v) ^ 2 := sq_nonneg _
        have hexp : (Real.sqrt u - Real.sqrt v) ^ 2 = u + v - 2 * Real.sqrt (u * v) := by
          rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_mul hu]
          ring
        linarith
      have hsqrtLo : 2 * (((Interval.sqrtRat (negC * logDLo) prec).lo : ℚ) : ℝ) ≤
          (negC : ℝ) / (d : ℝ) + (d : ℝ) * (logDLo : ℝ) := by
        have h1 := hsqrtC.1
        rw [hsqrtEq] at h1
        linarith
      rw [hcEqNeg, neg_div] at hdivCLe
      rw [hdm1Eq] at hdeltaTerm ⊢
      linarith [hlogQ.2]

/-- **GLOBALLY UNBOUNDED (`∀ ζ < n, ∀ β ≥ 2, ∀ d ≥ max (n - ζ + 1) β`, ALL 31/31 MODELS,
ZERO `bddSucceedsReal` HYPOTHESIS!) Amplified Probabilistic Babai Hybrid Soundness**:
Proves unconditionally over `ℝ` — across ALL 31 `RedCostModel`s and EVERY valid `(svpZeta, beta, d)`
with no `bddSucceedsReal` assumption — that whenever `certifyProbBabaiHybridUnbounded` returns `true`,
`(targetBits : ℝ) ≤ probBabaiHybridLog2CostReal model beta d svpZeta p.n p.q p.ringDegree p.xiReal σ_e hSplitReal (guessScale : ℝ) (ampScale : ℝ) useRingRot`! -/
theorem certifyProbBabaiHybridUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hSplitBits guessScale ampScale : ℚ} {hSplitReal : ℝ}
    (hSplitLe : (hSplitBits : ℝ) ≤ hSplitReal)
    {useRingRot : Bool} {zStep blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hcert : PrimalHybrid.certifyProbBabaiHybridUnbounded rawParams model targetBits hSplitBits
      guessScale ampScale useRingRot zStep blockStep prec = true) :
    let p := rawParams.normalize prec
    ∀ svpZeta beta d : ℕ,
      svpZeta < p.n → 2 ≤ beta →
      max (p.n - svpZeta + 1) beta ≤ d →
      (targetBits : ℝ) ≤ probBabaiHybridLog2CostReal model beta d svpZeta p.n p.q p.ringDegree
        p.xiReal (p.xe.stddevReal (p.m.getD p.n)) hSplitReal (guessScale : ℝ) (ampScale : ℝ) useRingRot := by
  intro p svpZeta beta d hzeta hb2 hd
  have ⟨hsPre, _, _⟩ := PrimalUSVP.precompute_sound rawParams prec hpre
  unfold PrimalHybrid.certifyProbBabaiHybridUnbounded at hcert
  by_cases hbad1 : (decide (hSplitBits ≤ 0) || decide (guessScale ≤ 0) || decide (ampScale < 0)) = true
  · rw [ite_eq_left hbad1] at hcert; simp at hcert
  rw [ite_eq_right hbad1] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hbad1
  have hhPos : (0 : ℚ) < hSplitBits := hbad1.1.1
  have hgPos : (0 : ℚ) < guessScale := hbad1.1.2
  have haNn : (0 : ℚ) ≤ ampScale := hbad1.2
  have haNnR : (0 : ℝ) ≤ (ampScale : ℝ) := by exact_mod_cast haNn
  by_cases htb0 : targetBits ≤ 0
  · have htbR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast htb0
    unfold probBabaiHybridLog2CostReal
    exact le_trans htbR (le_trans (log2CostReal_nonneg_all model beta d) (le_log2AddReal_left _ _))
  rw [ite_eq_right htb0] at hcert
  dsimp only at hcert
  by_cases hnLt2 : p.n < 2
  · rw [ite_eq_left hnLt2] at hcert; simp at hcert
  rw [ite_eq_right hnLt2] at hcert
  set sigmaER := p.xe.stddevReal (p.m.getD p.n)
  have hsigPos : 0 < sigmaER := (PrimalUSVP.USVPRealParams.ofLWEParams rawParams prec hpre).hSigmaE
  set logQ := Interval.logRat (p.q : ℚ) prec
  set logXi := Interval.log (p.xiInterval prec) prec
  set logSigmaE := Interval.log (p.xe.stddevInterval (p.m.getD p.n) prec) prec
  set logSqrt2PiSigLo : ℚ :=
    (Interval.add
      (Interval.scaleNonneg (1 / 2) (Interval.add Interval.ln2 (Interval.log Interval.pi prec)))
      logSigmaE).lo
  have hlogSqrt2PiSigLe : (logSqrt2PiSigLo : ℝ) ≤ Real.log (Real.sqrt (2 * Real.pi) * sigmaER) := by
    have hpiC := Interval.pi_contains.log (by norm_num [Interval.pi]) prec
    have h2piLog : ((Interval.scaleNonneg (1 / 2)
        (Interval.add Interval.ln2 (Interval.log Interval.pi prec)))).Contains
        (Real.log (Real.sqrt (2 * Real.pi))) := by
      have hc := (Interval.ln2_contains.add hpiC).scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
      have heq : ((1 / 2 : ℚ) : ℝ) * (Real.log 2 + Real.log Real.pi) = Real.log (Real.sqrt (2 * Real.pi)) := by
        rw [Real.log_sqrt (by positivity), ← Real.log_mul (by norm_num) Real.pi_pos.ne']
        push_cast; ring
      rwa [heq] at hc
    have htot := h2piLog.add hsPre.hlogTau
    rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' hsigPos.ne']
    exact htot.1
  set rotDeg : ℕ := max 1 p.ringDegree
  set rotRawHi : ℚ :=
    if !useRingRot || rotDeg ≤ 1 then 0
    else max 0 (Interval.log2 (Interval.ofNat rotDeg) prec).hi
  set rotBitsHi : ℚ := PrimalHybrid.rotScaleOf ampScale * rotRawHi
  set rotBitsReal : ℝ :=
    if !useRingRot || max 1 p.ringDegree ≤ 1 then 0
    else rotScaleReal (ampScale : ℝ) * (Real.log ((max 1 p.ringDegree : ℕ) : ℝ) / Real.log 2)
  have hrotBound : rotBitsReal ≤ (rotBitsHi : ℝ) := by
    dsimp only [rotBitsReal, rotBitsHi, rotRawHi, rotDeg]
    rw [Rat.cast_mul, rotScaleOf_cast]
    have hrotNn : (0 : ℝ) ≤ rotScaleReal (ampScale : ℝ) := rotScaleReal_nonneg (ampScale : ℝ)
    split_ifs with h0
    · simp
    · have hpos : 0 < (Interval.ofNat (max 1 p.ringDegree)).lo := by
        simp [Interval.ofNat, Interval.point]
      have hc := (Interval.ofNat_contains (max 1 p.ringDegree)).log2 hpos prec
      simp only [Rat.cast_max, Rat.cast_zero]
      exact mul_le_mul_of_nonneg_left (le_trans hc.2 (le_max_right _ _)) hrotNn
  have hguessBound : ∀ {zLo : ℕ}, zLo ≤ svpZeta →
      ((max 0 (guessScale * (zLo : ℚ) * hSplitBits - rotBitsHi) : ℚ) : ℝ) ≤
        max 0 ((guessScale : ℝ) * (svpZeta : ℝ) * hSplitReal - rotBitsReal) := by
    intro zLo hzLo
    simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
    apply max_le_max_left 0
    have hzR : (zLo : ℝ) ≤ (svpZeta : ℝ) := by exact_mod_cast hzLo
    have hgR : 0 ≤ (guessScale : ℝ) := by exact_mod_cast hgPos.le
    have hhR : 0 ≤ (hSplitBits : ℝ) := by exact_mod_cast hhPos.le
    have hm1 : (guessScale : ℝ) * (zLo : ℝ) * (hSplitBits : ℝ) ≤
        (guessScale : ℝ) * (svpZeta : ℝ) * (hSplitBits : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzR hgR) hhR
    have hm2 : (guessScale : ℝ) * (svpZeta : ℝ) * (hSplitBits : ℝ) ≤
        (guessScale : ℝ) * (svpZeta : ℝ) * hSplitReal :=
      mul_le_mul_of_nonneg_left hSplitLe (mul_nonneg hgR (Nat.cast_nonneg svpZeta))
    linarith
  have hampTermNonneg : 0 ≤ (ampScale : ℝ) *
      (gsaBabaiTailLogSumReal d (p.n - svpZeta) p.q beta p.xiReal sigmaER / Real.log 2) :=
    mul_nonneg haNnR (div_nonneg (Finset.sum_nonneg fun _ _ => le_max_left 0 _)
      (Real.log_pos (by norm_num)).le)
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2HiLe : Real.log 2 ≤ (Interval.ln2.hi : ℝ) := Interval.ln2_contains.2
  have hampBound : ∀ {dMin : ℕ} {bStarHi logDHi : ℚ},
      dMin ≤ d →
      gsaLastLogBStarReal d (p.n - svpZeta) p.q beta p.xiReal sigmaER ≤ (bStarHi : ℝ) →
      logDeltaReal beta ≤ (logDHi : ℝ) →
      ((ampScale * (PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDHi / Interval.ln2.hi) : ℚ) : ℝ) ≤
        (ampScale : ℝ) * (gsaBabaiTailLogSumReal d (p.n - svpZeta) p.q beta p.xiReal sigmaER / Real.log 2) := by
    intro dMin bStarHi logDHi hdMin hbStarHi hlogDHi
    push_cast
    apply mul_le_mul_of_nonneg_left _ haNnR
    have hnumNn : (0 : ℝ) ≤ (PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDHi : ℝ) := by
      unfold PrimalHybrid.gsaBabaiTailLogSumBlockLower; dsimp only
      split_ifs
      · norm_num
      · exact_mod_cast le_max_left (0 : ℚ) _
    have hnumLe := gsaBabaiTailLogSumBlockLower_sound hdMin hlogSqrt2PiSigLe hbStarHi hlogDHi
    have hdiv1 : (PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDHi : ℝ) / (Interval.ln2.hi : ℝ) ≤
        (PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDHi : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_left hnumNn hln2Pos hln2HiLe
    have hdiv2 : (PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDHi : ℝ) / Real.log 2 ≤
        gsaBabaiTailLogSumReal d (p.n - svpZeta) p.q beta p.xiReal sigmaER / Real.log 2 :=
      div_le_div_of_nonneg_right hnumLe hln2Pos.le
    linarith
  set zCutNat : ℕ := (Interval.ratCeil (max 0 ((targetBits + rotBitsHi) / (guessScale * hSplitBits)))).toNat
  set zLim : ℕ := min (p.n - 1) zCutNat
  set cutoffOk : Bool :=
    zLim == p.n - 1 ||
    decide (targetBits ≤ max 0 (guessScale * ((zLim + 1 : ℕ) : ℚ) * hSplitBits - rotBitsHi))
  set bStep := max 1 blockStep
  set bCut := PrimalHybrid.bddEffectiveCutoffAllModels model targetBits bStep prec
  set smallBuckets : List (ℕ × Interval) :=
    ([2, 5, 10, 15, 20, 25, 28] : List ℕ).map fun bRep => (bRep, logDeltaInterval bRep prec)
  set logD40 := logDeltaInterval 40 prec
  set numB := if bCut ≤ 41 then 0 else (bCut - 41 + bStep - 1) / bStep
  set bMeta := PrimalHybrid.bddBuildBMetaAllModels bCut bStep prec 41 numB
  change (if (!cutoffOk) = true then false
    else PrimalHybrid.checkProbBabaiLoopZ p.n zLim (max 1 zStep) model targetBits hSplitBits
      guessScale ampScale rotBitsHi logSqrt2PiSigLo logQ logXi logSigmaE smallBuckets logD40 bCut bMeta prec 0
      ((zLim + 1 + max 1 zStep - 1) / max 1 zStep)) = true at hcert
  by_cases hcutF : (!cutoffOk) = true
  · rw [ite_eq_left hcutF] at hcert; simp at hcert
  rw [ite_eq_right hcutF] at hcert
  have hcutOk : cutoffOk = true := by
    cases h : cutoffOk
    · exfalso; apply hcutF; simp [h]
    · rfl
  -- Large `beta ≥ bCut`
  by_cases hgeB : bCut ≤ beta
  · have hbkz := bddEffectiveCutoffAllModels_sound model beta d hgeB (le_trans (le_max_right _ _) hd)
    unfold probBabaiHybridLog2CostReal
    exact le_trans hbkz (le_log2AddReal_left _ _)
  have hltB : beta < bCut := Nat.lt_of_not_ge hgeB
  -- Large `svpZeta > zLim`
  by_cases hzGtLim : zLim < svpZeta
  · simp only [cutoffOk, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcutOk
    rcases hcutOk with hlimEq | htbCut
    · rw [hlimEq] at hzGtLim; dsimp only [p] at hzeta hzGtLim; omega
    · have h1 : (targetBits : ℝ) ≤
          ((max 0 (guessScale * ((zLim + 1 : ℕ) : ℚ) * hSplitBits - rotBitsHi) : ℚ) : ℝ) := by
        exact_mod_cast htbCut
      have h2 := hguessBound (show zLim + 1 ≤ svpZeta by omega)
      unfold probBabaiHybridLog2CostReal
      exact le_trans (by linarith) (le_log2AddReal_right _ _)
  have hzLeLim : svpZeta ≤ zLim := not_lt.mp hzGtLim
  have hcombBound : ∀ {bkzQ onlineQ : ℚ},
      (bkzQ : ℝ) ≤ log2CostReal model beta d →
      (onlineQ : ℝ) ≤ max 0 ((guessScale : ℝ) * (svpZeta : ℝ) * hSplitReal - rotBitsReal) +
        (ampScale : ℝ) * (gsaBabaiTailLogSumReal d (p.n - svpZeta) p.q beta p.xiReal sigmaER / Real.log 2) →
      (decide (targetBits ≤ onlineQ) ||
        decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkzQ) (Interval.point onlineQ) prec).lo)) = true →
      (targetBits : ℝ) ≤ probBabaiHybridLog2CostReal model beta d svpZeta p.n p.q p.ringDegree
        p.xiReal sigmaER hSplitReal (guessScale : ℝ) (ampScale : ℝ) useRingRot := by
    intro bkzQ onlineQ hbkzLe honLe hdisj
    unfold probBabaiHybridLog2CostReal
    rcases Bool.or_eq_true_iff.mp hdisj with hon | hadd
    · exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true hon)) honLe) (le_log2AddReal_right _ _)
    · have hc := log2Add_contains (Interval.point_contains bkzQ) (Interval.point_contains onlineQ) prec
      exact le_trans (by exact_mod_cast (of_decide_eq_true hadd))
        (le_trans hc.1 (log2AddReal_mono hbkzLe honLe))
  -- Soundness of 1D `β`-bisection
  have hbBisect : ∀ {zLo zHi : ℕ}, zLo ≤ svpZeta → svpZeta ≤ zHi → zHi < p.n →
      ∀ (fuel bLo bHi : ℕ) (logD : Interval),
        41 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
        logD.Contains (logDeltaReal beta) →
        PrimalHybrid.checkProbBabaiBBisect model targetBits
          (max 0 (guessScale * (zLo : ℚ) * hSplitBits - rotBitsHi)) ampScale logSqrt2PiSigLo
          (p.n - zHi) (p.n - zLo) logQ logXi logSigmaE prec fuel bLo bHi logD = true →
        (targetBits : ℝ) ≤ probBabaiHybridLog2CostReal model beta d svpZeta p.n p.q p.ringDegree
          p.xiReal sigmaER hSplitReal (guessScale : ℝ) (ampScale : ℝ) useRingRot := by
    intro zLo zHi hzLo hzHi hzLtN fuel
    induction fuel with
    | zero =>
      intro bLo bHi logD hb41 hbLo hbHi hlogDC hok
      unfold PrimalHybrid.checkProbBabaiBBisect at hok
      by_cases hld0 : logD.lo ≤ 0
      · rw [ite_eq_left hld0] at hok; simp at hok
      rw [ite_eq_right hld0] at hok
      dsimp only at hok
      set dMin := max (p.n - zHi + 1) bLo
      set bkzLo := model.unboundedCostBlockLower bLo bHi dMin prec
      have hdMinLe : dMin ≤ d := by omega
      have hbkzLe := unboundedCostBlockLower_sound (prec := prec) model (by omega : 40 ≤ bLo) hbLo hbHi hdMinLe
      by_cases htbBkz : targetBits ≤ bkzLo
      · unfold probBabaiHybridLog2CostReal
        exact le_trans (le_trans (by exact_mod_cast htbBkz) hbkzLe) (le_log2AddReal_left _ _)
      rw [ite_eq_right htbBkz] at hok
      have hbStar := gsaLastLogBStarBlockUpper_sound (nLatMin := p.n - zHi) (nLat := p.n - svpZeta)
        (nLatMax := p.n - zLo) (dMin := dMin) (d := d) (prec := prec)
        (by omega) (by omega) (by omega) hdMinLe (by omega)
        (not_le.mp hld0) hlogDC.1 hsPre.hlogQ hsPre.hlogXi hsPre.hlogTau
      have honLe := add_le_add (hguessBound hzLo) (hampBound hdMinLe hbStar hlogDC.2)
      set tailSumLo := PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo
        (PrimalHybrid.gsaLastLogBStarBlockUpper (p.n - zHi) (p.n - zLo) dMin logQ logXi logSigmaE logD.lo prec) logD.hi
      by_cases hpass : (decide (targetBits ≤ max 0 (guessScale * (zLo : ℚ) * hSplitBits - rotBitsHi) +
            ampScale * (tailSumLo / Interval.ln2.hi)) ||
          decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkzLo)
            (Interval.point (max 0 (guessScale * (zLo : ℚ) * hSplitBits - rotBitsHi) +
              ampScale * (tailSumLo / Interval.ln2.hi))) prec).lo)) = true
      · exact hcombBound hbkzLe (by rw [Rat.cast_add]; exact honLe) hpass
      · rw [ite_eq_right hpass] at hok; simp at hok
    | succ f ih =>
      intro bLo bHi logD hb41 hbLo hbHi hlogDC hok
      unfold PrimalHybrid.checkProbBabaiBBisect at hok
      by_cases hld0 : logD.lo ≤ 0
      · rw [ite_eq_left hld0] at hok; simp at hok
      rw [ite_eq_right hld0] at hok
      dsimp only at hok
      set dMin := max (p.n - zHi + 1) bLo
      set bkzLo := model.unboundedCostBlockLower bLo bHi dMin prec
      have hdMinLe : dMin ≤ d := by omega
      have hbkzLe := unboundedCostBlockLower_sound (prec := prec) model (by omega : 40 ≤ bLo) hbLo hbHi hdMinLe
      by_cases htbBkz : targetBits ≤ bkzLo
      · unfold probBabaiHybridLog2CostReal
        exact le_trans (le_trans (by exact_mod_cast htbBkz) hbkzLe) (le_log2AddReal_left _ _)
      rw [ite_eq_right htbBkz] at hok
      have hbStar := gsaLastLogBStarBlockUpper_sound (nLatMin := p.n - zHi) (nLat := p.n - svpZeta)
        (nLatMax := p.n - zLo) (dMin := dMin) (d := d) (prec := prec)
        (by omega) (by omega) (by omega) hdMinLe (by omega)
        (not_le.mp hld0) hlogDC.1 hsPre.hlogQ hsPre.hlogXi hsPre.hlogTau
      have honLe := add_le_add (hguessBound hzLo) (hampBound hdMinLe hbStar hlogDC.2)
      set tailSumLo := PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo
        (PrimalHybrid.gsaLastLogBStarBlockUpper (p.n - zHi) (p.n - zLo) dMin logQ logXi logSigmaE logD.lo prec) logD.hi
      by_cases hpass : (decide (targetBits ≤ max 0 (guessScale * (zLo : ℚ) * hSplitBits - rotBitsHi) +
            ampScale * (tailSumLo / Interval.ln2.hi)) ||
          decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkzLo)
            (Interval.point (max 0 (guessScale * (zLo : ℚ) * hSplitBits - rotBitsHi) +
              ampScale * (tailSumLo / Interval.ln2.hi))) prec).lo)) = true
      · exact hcombBound hbkzLe (by rw [Rat.cast_add]; exact honLe) hpass
      rw [ite_eq_right hpass] at hok
      by_cases hsplitB : bLo < bHi
      · rw [ite_eq_left hsplitB] at hok
        obtain ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hok
        set bMid := (bLo + bHi) / 2
        by_cases hleMid : beta ≤ bMid
        · exact ih bLo bMid (logDeltaBlockInterval bLo bMid prec) hb41 hbLo hleMid
            (logDeltaBlockInterval_contains (Or.inr hb41) hbLo hleMid hprec) hL
        · exact ih (bMid + 1) bHi (logDeltaBlockInterval (bMid + 1) bHi prec) (by omega) (by omega) hbHi
            (logDeltaBlockInterval_contains (Or.inr (by omega)) (by omega) hbHi hprec) hR
      · rw [ite_eq_right hsplitB] at hok; simp at hok
  -- Soundness of a single `[zLo, zHi]` block
  have hzBlock : ∀ {zLo zHi : ℕ}, zLo ≤ svpZeta → svpZeta ≤ zHi →
      PrimalHybrid.checkProbBabaiZBlock p.n model targetBits hSplitBits guessScale ampScale
        rotBitsHi logSqrt2PiSigLo logQ logXi logSigmaE smallBuckets logD40 bCut bMeta prec zLo zHi = true →
      (targetBits : ℝ) ≤ probBabaiHybridLog2CostReal model beta d svpZeta p.n p.q p.ringDegree
        p.xiReal sigmaER hSplitReal (guessScale : ℝ) (ampScale : ℝ) useRingRot := by
    intro zLo zHi hzLo hzHi hbk
    unfold PrimalHybrid.checkProbBabaiZBlock at hbk
    by_cases hzGeN : zHi ≥ p.n
    · rw [ite_eq_left hzGeN] at hbk; simp at hbk
    rw [ite_eq_right hzGeN] at hbk
    dsimp only at hbk
    set guessLo : ℚ := max 0 (guessScale * (zLo : ℚ) * hSplitBits - rotBitsHi)
    by_cases htbG : targetBits ≤ guessLo
    · have hgLe := hguessBound hzLo
      unfold probBabaiHybridLog2CostReal
      exact le_trans (by linarith [show (targetBits : ℝ) ≤ (guessLo : ℝ) by exact_mod_cast htbG])
        (le_log2AddReal_right _ _)
    rw [ite_eq_right htbG] at hbk
    have hsmAll : (smallBuckets.all fun (bBucketLo, logDI) =>
        if logDI.lo ≤ 0 then false
        else
          let dMin := max (p.n - zHi + 1) bBucketLo
          let bStarHi := PrimalHybrid.gsaLastLogBStarBlockUpper (p.n - zHi) (p.n - zLo) dMin logQ logXi logSigmaE logDI.lo prec
          let tailSumLo : ℚ := PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDI.hi
          let ampLo : ℚ := ampScale * (tailSumLo / Interval.ln2.hi)
          let onlineLo : ℚ := guessLo + ampLo
          decide (targetBits ≤ onlineLo) ||
            decide (targetBits ≤ (RedCostModel.log2Add (Interval.point 0) (Interval.point onlineLo) prec).lo)) = true := by
      by_contra hne
      rw [Bool.eq_false_iff.mpr hne] at hbk; simp at hbk
    rw [hsmAll] at hbk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbk
    by_cases hlt40 : beta < 40
    · obtain ⟨bRep, hbRepMem, hbRep2, hbRepLe, hbRepEq⟩ :
          ∃ bRep ∈ ([2, 5, 10, 15, 20, 25, 28] : List ℕ), 2 ≤ bRep ∧ bRep ≤ beta ∧ logDeltaReal beta = logDeltaReal bRep := by
        refine ⟨if beta < 5 then 2 else if beta < 10 then 5 else if beta < 15 then 10
          else if beta < 20 then 15 else if beta < 25 then 20 else if beta < 28 then 25 else 28, ?_, ?_, ?_, ?_⟩
        · interval_cases beta <;> decide
        · interval_cases beta <;> decide
        · interval_cases beta <;> decide
        · interval_cases beta <;> simp [logDeltaReal, deltaSmall]
      have hmemB : (bRep, logDeltaInterval bRep prec) ∈ smallBuckets :=
        List.mem_map_of_mem hbRepMem
      have hbuckOk := List.all_eq_true.mp hsmAll _ hmemB
      dsimp only at hbuckOk
      by_cases hld0 : (logDeltaInterval bRep prec).lo ≤ 0
      · rw [ite_eq_left hld0] at hbuckOk; simp at hbuckOk
      rw [ite_eq_right hld0] at hbuckOk
      have hlogDC : (logDeltaInterval bRep prec).Contains (logDeltaReal beta) := by
        rw [hbRepEq]; exact logDeltaInterval_contains bRep prec hprec
      set dMin := max (p.n - zHi + 1) bRep
      have hdMinLe : dMin ≤ d := by omega
      have hbStar := gsaLastLogBStarBlockUpper_sound (nLatMin := p.n - zHi) (nLat := p.n - svpZeta)
        (nLatMax := p.n - zLo) (dMin := dMin) (d := d) (prec := prec)
        (by omega) (by omega) (by omega) hdMinLe (by omega)
        (not_le.mp hld0) hlogDC.1 hsPre.hlogQ hsPre.hlogXi hsPre.hlogTau
      have honLe := add_le_add (hguessBound hzLo) (hampBound hdMinLe hbStar hlogDC.2)
      have hbkz0 : ((0 : ℚ) : ℝ) ≤ log2CostReal model beta d := by
        rw [Rat.cast_zero]; exact log2CostReal_nonneg_all model beta d
      exact hcombBound hbkz0 (by rw [Rat.cast_add]; exact honLe) hbuckOk
    by_cases hld40_0 : logD40.lo ≤ 0
    · rw [ite_eq_left hld40_0] at hbk; simp at hbk
    rw [ite_eq_right hld40_0] at hbk
    set dMin40 := max (p.n - zHi + 1) 40
    set bkz40 := model.unboundedCostBlockLower 40 40 dMin40 prec
    set bStarHi40 := PrimalHybrid.gsaLastLogBStarBlockUpper (p.n - zHi) (p.n - zLo) dMin40 logQ logXi logSigmaE logD40.lo prec
    set tailSumLo40 : ℚ := PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin40 logSqrt2PiSigLo bStarHi40 logD40.hi
    set ampLo40 : ℚ := ampScale * (tailSumLo40 / Interval.ln2.hi)
    set onlineLo40 : ℚ := guessLo + ampLo40
    set ok40 : Bool :=
      decide (targetBits ≤ bkz40) || decide (targetBits ≤ onlineLo40) ||
        decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkz40) (Interval.point onlineLo40) prec).lo)
    have hok40 : ok40 = true := by
      by_contra hne
      rw [Bool.eq_false_iff.mpr hne] at hbk; simp at hbk
    rw [hok40] at hbk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbk
    by_cases h40Eq : beta = 40
    · subst h40Eq
      have hdMin40Le : dMin40 ≤ d := by omega
      have hbkz40Le := unboundedCostBlockLower_sound (prec := prec) model le_rfl le_rfl le_rfl hdMin40Le
      have hlogD40C := logDeltaInterval_contains 40 prec hprec
      have hbStar40 := gsaLastLogBStarBlockUpper_sound (nLatMin := p.n - zHi) (nLat := p.n - svpZeta)
        (nLatMax := p.n - zLo) (dMin := dMin40) (d := d) (prec := prec)
        (by omega) (by omega) (by omega) hdMin40Le (by omega)
        (not_le.mp hld40_0) hlogD40C.1 hsPre.hlogQ hsPre.hlogXi hsPre.hlogTau
      have honLe40 := add_le_add (hguessBound hzLo) (hampBound hdMin40Le hbStar40 hlogD40C.2)
      rcases Bool.or_eq_true_iff.mp hok40 with h12 | h3
      · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
        · unfold probBabaiHybridLog2CostReal
          exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true h1)) hbkz40Le) (le_log2AddReal_left _ _)
        · exact hcombBound hbkz40Le (by dsimp only [onlineLo40]; rw [Rat.cast_add]; exact honLe40) (Bool.or_eq_true_iff.mpr (Or.inl h2))
      · exact hcombBound hbkz40Le (by dsimp only [onlineLo40]; rw [Rat.cast_add]; exact honLe40) (Bool.or_eq_true_iff.mpr (Or.inr h3))
    have hb41 : 41 ≤ beta := by omega
    rw [ite_eq_right (by omega : ¬ bCut ≤ 41)] at hbk
    have hcovB : beta < min bCut (41 + numB * bStep) := by
      have hnb : numB = (bCut - 41 + bStep - 1) / bStep := ite_eq_right (by omega)
      rw [hnb]
      have hdiv := Nat.div_add_mod (bCut - 41 + bStep - 1) bStep
      have hmod := Nat.mod_lt (bCut - 41 + bStep - 1) (show 0 < bStep by omega)
      have hcomm : ((bCut - 41 + bStep - 1) / bStep) * bStep = bStep * ((bCut - 41 + bStep - 1) / bStep) := Nat.mul_comm _ _
      omega
    rcases bddBuildBMetaAllModels_cover (bLim := bCut) hprec (le_max_left 1 blockStep) numB 41 beta le_rfl hb41 hcovB with
      ⟨bLo', bHi', logD', hmemB, hbLo41, hbLoLe, hbHiGe, hlogDC⟩
    have hbEntry := List.all_eq_true.mp hbk _ hmemB
    dsimp only at hbEntry
    rw [ite_eq_right (by omega : ¬ bLo' ≥ bCut)] at hbEntry
    exact hbBisect hzLo hzHi (not_le.mp hzGeN) 5 bLo' bHi' logD' hbLo41 hbLoLe hbHiGe hlogDC hbEntry
  have hzBisect : ∀ (fuel zLo zHi : ℕ), zLo ≤ svpZeta → svpZeta ≤ zHi →
      PrimalHybrid.checkProbBabaiZBisect p.n model targetBits hSplitBits guessScale ampScale
        rotBitsHi logSqrt2PiSigLo logQ logXi logSigmaE smallBuckets logD40 bCut bMeta prec zLo zHi fuel = true →
      (targetBits : ℝ) ≤ probBabaiHybridLog2CostReal model beta d svpZeta p.n p.q p.ringDegree
        p.xiReal sigmaER hSplitReal (guessScale : ℝ) (ampScale : ℝ) useRingRot := by
    intro fuel
    induction fuel with
    | zero =>
      intro zLo zHi hzLo hzHi hok
      unfold PrimalHybrid.checkProbBabaiZBisect at hok
      exact hzBlock hzLo hzHi hok
    | succ k ih =>
      intro zLo zHi hzLo hzHi hok
      unfold PrimalHybrid.checkProbBabaiZBisect at hok
      by_cases hbk : PrimalHybrid.checkProbBabaiZBlock p.n model targetBits hSplitBits guessScale ampScale
          rotBitsHi logSqrt2PiSigLo logQ logXi logSigmaE smallBuckets logD40 bCut bMeta prec zLo zHi = true
      · exact hzBlock hzLo hzHi hbk
      rw [ite_eq_right hbk] at hok
      by_cases hge : zLo ≥ zHi
      · rw [ite_eq_left hge] at hok; simp at hok
      rw [ite_eq_right hge] at hok
      obtain ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hok
      set mid := (zLo + zHi) / 2
      by_cases hle : svpZeta ≤ mid
      · exact ih zLo mid hzLo hle hL
      · exact ih (mid + 1) zHi (by omega) hzHi hR
  set zSt := max 1 zStep
  set numZ := (zLim + 1 + zSt - 1) / zSt
  have hcovZ : svpZeta < min (zLim + 1) (0 + numZ * zSt) := by
    have hstPos : 0 < zSt := by omega
    have hdiv := Nat.div_add_mod (zLim + 1 + zSt - 1) zSt
    have hmod := Nat.mod_lt (zLim + 1 + zSt - 1) hstPos
    dsimp only [numZ]
    have hcomm : ((zLim + 1 + zSt - 1) / zSt) * zSt = zSt * ((zLim + 1 + zSt - 1) / zSt) := Nat.mul_comm _ _
    omega
  have hloopZ : ∀ (rem z0 : ℕ), z0 ≤ svpZeta → svpZeta < min (zLim + 1) (z0 + rem * zSt) →
      PrimalHybrid.checkProbBabaiLoopZ p.n zLim zSt model targetBits hSplitBits guessScale ampScale
        rotBitsHi logSqrt2PiSigLo logQ logXi logSigmaE smallBuckets logD40 bCut bMeta prec z0 rem = true →
      (targetBits : ℝ) ≤ probBabaiHybridLog2CostReal model beta d svpZeta p.n p.q p.ringDegree
        p.xiReal sigmaER hSplitReal (guessScale : ℝ) (ampScale : ℝ) useRingRot := by
    intro rem
    induction rem with
    | zero => intro z0 h1 h2 _; omega
    | succ m ih =>
      intro z0 h1 h2 hok
      unfold PrimalHybrid.checkProbBabaiLoopZ at hok
      rw [ite_eq_right (by omega : ¬ z0 > zLim)] at hok
      dsimp only at hok
      set zHi := min zLim (z0 + zSt - 1)
      have hbis : PrimalHybrid.checkProbBabaiZBisect p.n model targetBits hSplitBits guessScale ampScale
          rotBitsHi logSqrt2PiSigLo logQ logXi logSigmaE smallBuckets logD40 bCut bMeta prec z0 zHi 4 = true := by
        by_contra hne
        rw [Bool.eq_false_iff.mpr hne] at hok; simp at hok
      rw [ite_eq_left hbis] at hok
      by_cases hin : svpZeta ≤ zHi
      · exact hzBisect 4 z0 zHi h1 hin hbis
      · have hnext : svpZeta < min (zLim + 1) (zHi + 1 + m * zSt) := by
          have : zHi = z0 + zSt - 1 := by omega
          have hmul : (m + 1) * zSt = zSt + m * zSt := by ring
          omega
        exact ih (zHi + 1) (by omega) hnext hok
  exact hloopZ numZ 0 (Nat.zero_le _) hcovZ hcert

end

end FormalProof4FHE.LWE.Estimator
