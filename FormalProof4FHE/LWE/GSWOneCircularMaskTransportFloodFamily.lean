import FormalProof4FHE.LWE.GSWOneCircularMaskTransportPost

/-! # Negligible cost of clean quadratic updates on the native parameter family -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Flood
open Restriction Prediction GSWSampling GSWSelfKey Tangent.Clique
  Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem loss_negligible (B : ℕ → ℕ) (Q : Polynomial ℕ)
    (hb : ∀ k, B k ≤ (Q.eval k + 1) * (narrowPrecision k + weight k)) :
    negligible (fun k ↦ ENNReal.ofReal
      (Reduction.loss (count k) (wideRadius k) (retries k) (B k))) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul native_overhead_negligible (Q + 1))
  intro k
  rw [Polynomial.eval_add, Polynomial.eval_one, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold overhead Reduction.loss
  rw [mul_left_comm (↑(Q.eval k + 1 : ℕ) : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  conv_rhs => rw [mul_add, ← mul_div_assoc]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (hb k)
  · exact le_mul_of_one_le_left (by positivity) (by norm_cast; omega)

variable {r N : ℕ → ℕ} [∀ k, NeZero (N k)]
  (D : ∀ k, ViewObserver k)
  (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))
  (C : ∀ k, Fin (N k) → Outside (native k) (publicSamples k) (r k) (dimension k) →
    Update (modulus k) (r k) (count k))
  (i : ∀ k, Outside (native k) (publicSamples k) (r k) (dimension k) → Bits (r k) → Fin (N k))

def trial (k : ℕ) := pooled (native k) (publicSamples k)
  (post (native k) (publicSamples k) (wideRadius k) (retries k) (D k)) (E k)
  (fun j ↦ updatePlan (native k) (publicSamples k) (C k j))

noncomputable def cost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (r k) (count k + count k) (narrow k))
    (trial D E C k)

noncomputable def model (k : ℕ) :=
  selected (native k) (publicSamples k) (wideRadius k) (retries k) (D k) (E k) (C k) (i k)

theorem model_negligible (P : Polynomial ℕ) (hp : ∀ k, 16 * N k ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D E C k)))
    (B : ℕ → ℕ) (Q : Polynomial ℕ)
    (hb : ∀ k, B k ≤ (Q.eval k + 1) * (narrowPrecision k + weight k))
    (hs : ∀ k j z, (C k j z).Small (narrowPrecision k) (B k)) :
    negligible (fun k ↦ ENNReal.ofReal |model D E C i k|) := by
  let x := fun k ↦ measured (native k) (publicSamples k) (narrow k) (wideRadius k)
    (retries k) (D k) (E k) (C k) (i k)
  have ht : negligible (fun k ↦ ENNReal.ofReal |model D E C i k - x k|) := by
    refine negligible_of_le ?_ (negligible_ofReal_add (loss_negligible B Q hb)
      (loss_negligible narrowPrecision 0 (fun k ↦ by simp)))
    intro k
    exact ENNReal.ofReal_le_ofReal (distance (native k) (publicSamples k) (narrow k)
      (wideRadius k) (retries k) (D k) (E k) (C k) (i k) (hs k) (narrow_support_bound k))
  apply (Internal.Shuffle.transfer _ _ ht).mpr
  apply Tangent.Joint.decay
  refine negligible_of_le ?_ (negligible_polynomial_mul hc P)
  intro k
  rw [sq_abs]
  refine (ENNReal.ofReal_le_ofReal (square (native k) (publicSamples k) (narrow k)
    (wideRadius k) (retries k) (D k) (E k) (C k) (i k))).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast hp k

theorem circular_iff (P : Polynomial ℕ) (hp : ∀ k, 16 * N k ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D E C k)))
    (B : ℕ → ℕ) (Q : Polynomial ℕ)
    (hb : ∀ k, B k ≤ (Q.eval k + 1) * (narrowPrecision k + weight k))
    (hs : ∀ k j z, (C k j z).Small (narrowPrecision k) (B k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |Direct.curve (native k) (publicSamples k)
      (fresh k) (D k) ∅ - model D E C i k|) := by
  simp_rw [← Direct.origin]
  apply Internal.Shuffle.transfer
  simp only [sub_sub_cancel]
  exact model_negligible D E C i P hp hc B Q hb hs

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Flood
