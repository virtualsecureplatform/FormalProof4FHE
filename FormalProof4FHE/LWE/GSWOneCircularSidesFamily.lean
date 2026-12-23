import FormalProof4FHE.LWE.GSWOneCircularSidesOrders

/-! # A linear endpoint cutoff at the fresh GSW parameters -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Sides
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (D : ∀ k, ViewObserver k)

def challenge (k : ℕ) :=
  reduction (cutoff k) (High.observer Slot.full D k) (sourceDimension k) (scale k)

noncomputable def binaryGap (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (sourceDimension k) ((dimension k).choose 2)
    (narrow k)) (challenge D k)

noncomputable def remaining (k : ℕ) :=
  residual (sourceDimension k) (scale k)
    (gap (cutoff k) (narrow k) (High.observer Slot.full D k))

theorem fits (k : ℕ) : sourceDimension k * scale k ^ 2 ≤ dimension k := by
  have := Interaction.size k
  omega

noncomputable def lossPolynomial : Polynomial ℕ :=
  (2 * (2 * (Polynomial.X + 1) + 1))^2

theorem loss (k : ℕ) : lossPolynomial.eval k = (factor (scale k))^2 := by
  simp [lossPolynomial, factor, scale]

theorem error (hc : negligible (fun k ↦ ENNReal.ofReal (binaryGap D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      |Core.tableGap Slot.full D k - abs (remaining D k)|) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul hc lossPolynomial)
  intro k
  rw [loss, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow]
  exact ENNReal.ofReal_le_ofReal (comparison (cutoff k) (narrow k)
    (High.observer Slot.full D k) (sourceDimension k) (scale k) (fits k))

theorem circular_iff_survivors
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (binaryGap D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining D k|) := by
  have he := error D hc
  rw [Core.circular_iff_block Slot.full D
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz]
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add'.mp (by rw [← neg_sub]; exact neg_le_abs _)
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

end FormalProof4FHE.LWE.GSWOneCircular.Sides
