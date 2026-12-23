import FormalProof4FHE.LWE.GSWOneCircularMaskTransport

/-! # Selecting a reversible simulation after fixing the complementary masks -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport
open Restriction Prediction GSWSampling GSWSelfKey Tangent.Clique
  Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r N : ℕ → ℕ} [∀ k, NeZero (N k)]
  (D : ∀ k, ViewObserver k)
  (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))
  (C : ∀ k, Fin (N k) → Plan (native k) (publicSamples k) (r k) (dimension k))
  (i : ∀ k, Outside (native k) (publicSamples k) (r k) (dimension k) → Bits (r k) → Fin (N k))

def trial (k : ℕ) := pooled (native k) (publicSamples k) (D k) (E k) (C k)

noncomputable def cost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (r k) (count k + count k) (narrow k))
    (NoiseFlooding.reduction (fresh k) (trial D E C k))

noncomputable def remainder (k : ℕ) :=
  residual (native k) (publicSamples k) (fresh k) (D k) (E k) (C k) (i k)

theorem wide (hc : negligible (fun k ↦ ENNReal.ofReal (cost D E C k))) :
    negligible (fun k ↦ ENNReal.ofReal (LearningWithErrors.realAdvantage
      (binary (r k) (count k + count k) (fresh k)) (trial D E C k))) :=
  Menu.double_wide (r := r) (trial D E C) hc

theorem error_negligible (P : Polynomial ℕ) (hp : ∀ k, 16 * N k ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D E C k))) :
    negligible (fun k ↦ ENNReal.ofReal |Direct.curve (native k) (publicSamples k)
      (fresh k) (D k) ∅ - remainder D E C i k|) := by
  apply Tangent.Joint.decay
  refine negligible_of_le ?_ (negligible_polynomial_mul (wide D E C hc) P)
  intro k
  rw [sq_abs]
  refine (ENNReal.ofReal_le_ofReal (bound (native k) (publicSamples k)
    (fresh k) (D k) (E k) (C k) (i k))).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast hp k

theorem circular_iff (P : Polynomial ℕ) (hp : ∀ k, 16 * N k ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D E C k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder D E C i k|) := by
  simp_rw [← Direct.origin]
  exact Internal.Shuffle.transfer _ _ (error_negligible D E C i P hp hc)

theorem of_bracket (P : Polynomial ℕ) (hp : ∀ k, 16 * N k ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D E C k)))
    (j : ∀ k, Outside (native k) (publicSamples k) (r k) (dimension k) → Bits (r k) → Fin (N k))
    (hi : negligible (fun k ↦ ENNReal.ofReal (remainder D E C i k)))
    (hj : negligible (fun k ↦ ENNReal.ofReal (-remainder D E C j k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  simp_rw [← Direct.origin]
  have hu := negligible_ofReal_add hi (error_negligible D E C i P hp hc)
  have hl := negligible_ofReal_add hj (error_negligible D E C j P hp hc)
  refine negligible_of_le ?_ (negligible_add hu hl)
  intro k
  let x := Direct.curve (native k) (publicSamples k) (fresh k) (D k) ∅
  rcases le_total 0 x with h | h
  · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg h]
    linarith [le_abs_self (x - remainder D E C i k)]
  · refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonpos h]
    linarith [neg_le_abs (x - remainder D E C j k)]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport
