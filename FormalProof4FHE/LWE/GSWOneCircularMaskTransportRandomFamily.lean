import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRandom

/-! # A randomized comparison for the native stored-key game -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.RandomPlan
open Restriction Prediction GSWSampling GSWSelfKey Tangent.Clique
  Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r : ℕ → ℕ} {J : ℕ → Type} [∀ k, Fintype (J k)] [∀ k, SampleableType (J k)]
  (D : ∀ k, ViewObserver k)
  (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))
  (C : ∀ k, J k → Plan (native k) (publicSamples k) (r k) (dimension k))
  (w : ∀ k, Point (J k) (native k) (publicSamples k) (r k) (dimension k) → ℝ)

def trial (k : ℕ) := sample (native k) (publicSamples k) (D k) (E k) (C k)

noncomputable def cost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (r k) (count k + count k) (narrow k))
    (NoiseFlooding.reduction (fresh k) (trial D E C k))

noncomputable def remainder (k : ℕ) :=
  unexplained (native k) (publicSamples k) (fresh k) (D k) (E k) (C k) (w k)

omit [∀ k, Fintype (J k)] in
theorem wide (hc : negligible (fun k ↦ ENNReal.ofReal (cost D E C k))) :
    negligible (fun k ↦ ENNReal.ofReal (LearningWithErrors.realAdvantage
      (binary (r k) (count k + count k) (fresh k)) (trial D E C k))) :=
  Menu.double_wide (r := r) (trial D E C) hc

theorem error_negligible (P : Polynomial ℕ) (hp : ∀ k, 16 * (𝔼 x, (w k x)^2) ≤ ((P.eval k : ℕ) : ℝ))
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D E C k))) :
    negligible (fun k ↦ ENNReal.ofReal |Direct.curve (native k) (publicSamples k)
      (fresh k) (D k) ∅ - remainder D E C w k|) := by
  apply Tangent.Joint.decay
  refine negligible_of_le ?_ (negligible_polynomial_mul (wide D E C hc) P)
  intro k
  rw [sq_abs]
  refine (ENNReal.ofReal_le_ofReal (bound (native k) (publicSamples k)
    (fresh k) (D k) (E k) (C k) (w k) _ le_rfl)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  exact hp k

theorem circular_iff (P : Polynomial ℕ) (hp : ∀ k, 16 * (𝔼 x, (w k x)^2) ≤ ((P.eval k : ℕ) : ℝ))
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D E C k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder D E C w k|) := by
  simp_rw [← Direct.origin]
  exact Internal.Shuffle.transfer _ _ (error_negligible D E C w P hp hc)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.RandomPlan
