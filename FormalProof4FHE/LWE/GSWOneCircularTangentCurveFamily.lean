import FormalProof4FHE.LWE.GSWOneCircularTangentCurve

/-! # Finite stored-key bound after pathwise polynomial cancellation -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Block.Curve
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Recycle Prediction

variable {u v : ℕ → ℕ} (fit : ∀ k, u k ≤ dimension k) (liftDim : ∀ k, u k ≤ v k)
  (D : ∀ k, ViewObserver k)
local notation "B" k:arg => Bits (dimension k)
local notation "W" k:arg => Vec (modulus k) (dimension k)
local notation "K" k:arg => High.observer Slot.full D k

variable (k : ℕ) (l r : B k → W k → ℕ) (R : ℕ)

noncomputable def error :=
  Pooled.statistical k + ((2*R+1 : ℕ) : ℝ) *
    Real.sqrt (((dimension k-u k+1 : ℕ) : ℝ) * 16 *
      (2^(v k-u k) * Pooled.expense fit liftDim D k))

include fit liftDim in
theorem finite (hk : 7 ≤ k) (low : ∀ s w, u k ≤ l s w) (order : ∀ s w, r s w ≤ R) :
    |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
      (|remainder (narrow k) (cutoff k) (K k) l r|)| ≤ error fit liftDim D k R := by
  let L : ℝ := ((dimension k-u k+1 : ℕ) : ℝ)
  let T : ℝ := ((2*R+1 : ℕ) : ℝ)
  let x := Tangent.response D k - remainder (narrow k) (cutoff k) (K k) l r
  let C := 2^(v k-u k) * Pooled.expense fit liftDim D k
  have hb : x^2 ≤ T^2 * (L * (4 * Block.expense fit D k)) :=
    energy (narrow k) (fit k) (cutoff k) (K k) l r R low order
  have hp : 4 * C = (zeroCost D k)^2 + 2 * Block.expense fit D k :=
    Pooled.family_identity fit liftDim D k
  have hl : 1 ≤ L := by unfold L; norm_cast; omega
  have ht : 1 ≤ T := by unfold T; norm_cast; omega
  have hz : (zeroCost D k)^2 ≤ T^2 * (L * (2 * (zeroCost D k)^2)) := by
    have he : 1 ≤ T^2 * (L * 2) := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ ht) (by linarith)
    rw [← mul_assoc L, ← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) he
  have hs : zeroCost D k + |x| ≤ T * Real.sqrt (L * 16 * C) := by
    rw [← Real.sqrt_sq (show 0 ≤ T by linarith), ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hz, hb, sq_nonneg (zeroCost D k - |x|), sq_abs x,
      congrArg (fun y ↦ T^2 * (L * y)) hp]
  refine (abs_sub_le _ |Tangent.response D k| _).trans ?_
  refine (add_le_add (Pooled.transfer D k hk) (abs_abs_sub_abs_le _ _)).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl hs

theorem approximation (hk : 7 ≤ k) (low : ∀ s w, u k ≤ l s w)
    (order : ∀ s w, r s w ≤ R) (P : B k → W k → Polynomial ℝ)
    (deg : ∀ s w, (P s w).natDegree < r s w) (ε : B k → W k → ℝ)
    (close : ∀ s w i, i ≤ 2*r s w →
      let m := Extrapolate.node (l s w) (r s w) i
      |path (narrow k) (cutoff k) (K k) s w m - (P s w).eval (m : ℝ)| ≤ ε s w) :
    advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) ≤
      error fit liftDim D k R + ((2*R+1 : ℕ) : ℝ) * (𝔼 s, 𝔼 w, ε s w) := by
  refine (sub_le_iff_le_add.mp (le_trans (le_abs_self _) (finite fit liftDim D k l r R
    hk low order))).trans (add_le_add le_rfl ?_)
  rw [remainder, Finset.mul_expect]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  rw [Finset.mul_expect]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun w _ ↦ ?_)
  rw [defect, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine (Extrapolate.approximation _ _ _ _ (deg s w) _ (close s w)).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by have := order s w; omega))
    ((abs_nonneg _).trans (close s w 0 (Nat.zero_le _)))

/-- Strides can vary inside the expectation, even for approximation of the mean alone. -/
theorem average {α : Type} [Fintype α] (stride : α → ℕ) (f : α → ℕ → ℝ) :
    (𝔼 x, defect (stride x) R (f x)) =
      defect 1 R (fun m ↦ 𝔼 x, f x (stride x * m)) := by
  simp only [defect, Extrapolate.difference, div_eq_mul_inv, ← Finset.mul_expect,
    ← Finset.expect_mul, Finset.expect_sum_comm, Extrapolate.node, one_mul]

noncomputable def meanPath (m : ℕ) :=
  𝔼 s, 𝔼 w, path (narrow k) (cutoff k) (K k) s w (l s w * m)

theorem mean_bound (hk : 7 ≤ k) (low : ∀ s w, u k ≤ l s w)
    (P : Polynomial ℝ) (deg : P.natDegree < R) (ε : ℝ)
    (close : ∀ i ≤ 2*R,
      let m := Extrapolate.node 1 R i
      |meanPath D k l m - P.eval (m : ℝ)| ≤ ε) :
    advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) ≤
      error fit liftDim D k R + ((2*R+1 : ℕ) : ℝ) * ε := by
  have he : remainder (narrow k) (cutoff k) (K k) l (fun _ _ ↦ R) =
      defect 1 R (meanPath D k l) := by
    unfold remainder
    simp_rw [average R (l _) (path (narrow k) (cutoff k) (K k) _)]
    rw [average R (fun _ ↦ 1)]
    simp only [one_mul]
    rfl
  have hf := finite fit liftDim D k l (fun _ _ ↦ R) R hk low (fun _ _ ↦ le_rfl)
  rw [he] at hf
  refine (sub_le_iff_le_add.mp (le_trans (le_abs_self _) hf)).trans (add_le_add le_rfl ?_)
  rw [defect, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact Extrapolate.approximation _ _ _ _ deg ε close

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Block.Curve
