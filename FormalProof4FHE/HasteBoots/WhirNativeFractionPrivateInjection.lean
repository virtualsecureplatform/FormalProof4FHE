module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateOrder

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateInjection
open MeasureTheory WhirDynamicFiber
open WhirNativeFractionSaltOrder (complete permutation)
open scoped Classical
noncomputable section

variable {n : ℕ} {X : Type} (a : Fin n → X) (l : List (Fin n))

variable [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A B : Set X)

omit [IsProbabilityMeasure μ] in
theorem points : μ A = ∑' x : A, μ {(x : X)} :=
  (tsum_measure_preimage_singleton (μ := μ) (f := id) (Set.to_countable A)
    (fun x _ => measurableSet_singleton x)).symm

/-- Matching each good input to a distinct good output of equal
probability suffices. No route needs to be defined on failed runs. -/
theorem transfer (f : X → X) (one : Set.InjOn f Aᶜ)
    (mass : ∀ x ∈ Aᶜ, μ {f x} = μ {x}) (good : ∀ x ∈ Aᶜ, f x ∈ Bᶜ) :
    μ B ≤ μ A := by
  have same : μ (f '' Aᶜ) = μ Aᶜ := by
    rw [points,points μ Aᶜ,tsum_image (fun x => μ {x}) one]
    exact tsum_congr fun x => mass x x.property
  have le : μ Aᶜ ≤ μ Bᶜ := by
    rw [← same]
    apply measure_mono
    rintro _ ⟨x,hx,rfl⟩
    exact good x hx
  have rev := tsub_le_tsub_left le (1 : ENNReal)
  rwa [← prob_compl_eq_one_sub (Set.to_countable Bᶜ).measurableSet,
    ← prob_compl_eq_one_sub (Set.to_countable Aᶜ).measurableSet,compl_compl,compl_compl] at rev

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateInjection
