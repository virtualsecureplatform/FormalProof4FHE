module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateInjection

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateMix
open MeasureTheory WhirDynamicFiber
open WhirNativeFractionSaltOrder (complete permutation)
open scoped Classical
noncomputable section

variable {n : ℕ} {X : Type} (a : Fin n → X) (l : List (Fin n))

open WhirNativeFractionPrivateOrder (arrange equalMass undo)

variable {Ω Y : Type}
abbrev Sample (Ω X Y : Type) (n : ℕ) := (Ω × (Fin n → X)) × Y

variable (path : Sample Ω X Y n → List (Fin n))
    (A B : Set (Sample Ω X Y n))

def permute (x : Sample Ω X Y n) : Sample Ω X Y n := ((x.1.1,arrange x.1.2 (path x)),x.2)

variable [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) (ρ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
local notation "Dist" => Measure.prod (Measure.prod μ (iid ρ n)) ν

omit [IsProbabilityMeasure μ] in
theorem preservation (x : Sample Ω X Y n) (once : (path x).Nodup) :
    Dist {permute path x} = Dist {x} := by
  rcases x with ⟨⟨o,x⟩,y⟩
  simp only [permute,← Set.singleton_prod_singleton,Measure.prod_prod,equalMass x _ ρ once]

variable [Countable X] [Countable Ω] [Countable Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Ω] [MeasurableSingletonClass Y]

/-- A path may depend on answers, prior private jobs, salts and side
information. Its recoverability on successful prefixes implies an
injection even for nonuniform distributions on countable jobs. -/
theorem ordered (read : Sample Ω X Y n → List (Fin n))
    (once : ∀ x ∈ Aᶜ, (path x).Nodup)
    (recover : ∀ x ∈ Aᶜ, read (permute path x) = path x)
    (ok : ∀ x ∈ Aᶜ, permute path x ∈ Bᶜ) : Dist B ≤ Dist A := by
  refine WhirNativeFractionPrivateInjection.transfer _ A B (permute path)
    ?_ (fun x h => preservation path μ ρ ν x (once x h)) ok
  rintro ⟨⟨o,x⟩,y⟩ h ⟨⟨u,z⟩,v⟩ g eq
  have same := (recover _ h).symm.trans ((congrArg read eq).trans (recover _ g))
  simp only [permute,Prod.mk.injEq] at eq
  obtain ⟨⟨rfl,share⟩,rfl⟩ := eq
  rw [← same] at share
  rw [undo x _ (once _ h) z share]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateMix
