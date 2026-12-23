import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleBinary

/-! # Two independent binary guesses at the native parameters -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle
open Restriction Prediction GSWSampling GSWSelfKey Tangent.Clique
  Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r : ℕ → ℕ}
  (D : ∀ k, ViewObserver k)
  (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))
  (A H : ∀ k, Outside (native k) (publicSamples k) (r k) (dimension k) →
    Bits (r k) → Finset (Bits (r k)))

noncomputable def testCost := RandomPlan.cost D E
  (fun k ↦ binaryPlans (native k) (publicSamples k) (E k))

noncomputable def rest (k : ℕ) :=
  residualBox (native k) (publicSamples k) (fresh k) (D k) (E k) (A k) (H k)

theorem error_negligible (P : Polynomial ℕ)
    (ha : ∀ k z a, Parity.emptyBits ∈ A k z a) (hh : ∀ k z a, Parity.emptyBits ∈ H k z a)
    (hp : ∀ k z a, (A k z a).card * (H k z a).card ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (testCost D E k))) :
    negligible (fun k ↦ ENNReal.ofReal |Direct.curve (native k) (publicSamples k)
      (fresh k) (D k) ∅ - rest D E A H k|) := by
  have hw := RandomPlan.wide D E (fun k ↦ binaryPlans (native k) (publicSamples k) (E k)) hc
  apply Tangent.Joint.decay
  refine negligible_of_le ?_ (negligible_polynomial_mul hw (16 * P))
  intro k
  rw [sq_abs]
  refine (ENNReal.ofReal_le_ofReal (reduction (native k) (publicSamples k)
    (fresh k) (D k) (E k) (A k) (H k) (P.eval k) (ha k) (hh k) (hp k))).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  simp

theorem circular_iff (P : Polynomial ℕ)
    (ha : ∀ k z a, Parity.emptyBits ∈ A k z a) (hh : ∀ k z a, Parity.emptyBits ∈ H k z a)
    (hp : ∀ k z a, (A k z a).card * (H k z a).card ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (testCost D E k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |rest D E A H k|) := by
  simp_rw [← Direct.origin]
  exact Internal.Shuffle.transfer _ _ (error_negligible D E A H P ha hh hp hc)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle
