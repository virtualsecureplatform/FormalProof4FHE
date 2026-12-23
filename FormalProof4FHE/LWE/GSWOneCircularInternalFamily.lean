import FormalProof4FHE.LWE.GSWOneCircularInternalCover

/-! # Simultaneous cancellation for all small vertex covers at the fresh GSW parameters -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def partition (k : ℕ) :
    (Fin 2 × Fin (scale k ^ 2)) × Fin (sourceDimension k) ≃ Fin (dimension k) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (by
      rw [← Interaction.size k]
      ring)))

variable (D : ∀ k, ViewObserver k)

def challenge (k : ℕ) :=
  reduction (side (partition k) 0) (side (partition k) 1)
    (cutoff k) (High.observer Slot.full D k) (scale k)

noncomputable def binaryGap (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (sourceDimension k) ((dimension k).choose 2)
    (narrow k)) (challenge D k)

noncomputable def remaining (k : ℕ) :=
  project (partition k) (scale k) (Interaction.coeff (Color.profile D k))

set_option maxHeartbeats 600000 in
theorem remaining_eq (k : ℕ) :
    remaining D k = Sides.residual 1 (scale k)
      (profile (side (partition k) 0) (side (partition k) 1)
        (cutoff k) (narrow k) (High.observer Slot.full D k)) :=
  (survivors (side (partition k) 0) (side (partition k) 1) (cutoff k) (narrow k)
    (High.observer Slot.full D k) (scale k) (by simp)).symm

theorem error (hc : negligible (fun k ↦ ENNReal.ofReal (binaryGap D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      |Core.tableGap Slot.full D k - abs (remaining D k)|) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul hc Sides.lossPolynomial)
  intro k
  rw [remaining_eq, Sides.loss, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow]
  exact ENNReal.ofReal_le_ofReal (comparison (side (partition k) 0)
    (side (partition k) 1) (cutoff k) (narrow k)
    (High.observer Slot.full D k) (scale k) (by simp))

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

end FormalProof4FHE.LWE.GSWOneCircular.Internal
