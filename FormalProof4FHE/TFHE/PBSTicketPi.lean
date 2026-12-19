module
public import FormalProof4FHE.TFHE.PBSTicketTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Ticket
open Triple.Dormant
open scoped ENNReal
theorem family {ι : Type} [Fintype ι] [DecidableEq ι] {S T : ι → Type}
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)]
    [∀ i, MeasurableSpace (T i)]
    (f : ∀ i, S i → T i) (ν : ∀ i, Measure (T i))
    (h : ∀ i, (uniform (S i)).map (f i) = ν i) :
    MeasurePreserving (fun x i => f i (x i)) (uniform (∀ i, S i)) (Measure.pi ν) := by
  have he : uniform (∀ i, S i) = Measure.pi (fun i => uniform (S i)) := by
    apply Measure.ext_of_singleton
    intro x
    rw [Measure.pi_singleton, uniform_singleton, Fintype.card_pi, Nat.cast_prod]
    simp only [uniform_singleton]
    exact ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (by finiteness))
  refine ⟨measurable_of_countable _,?_⟩
  rw [he]
  have hp := Measure.pi_map_pi (μ := fun i => uniform (S i)) (f := f)
    (fun i => (measurable_of_countable _).aemeasurable)
  simp only [h] at hp
  exact hp

variable {A B C D : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace C] [MeasurableSpace D]

theorem product {f : A → C} {g : B → D} {μ : Measure C} {ν : Measure D}
    (hf : MeasurePreserving f (uniform A) μ) (hg : MeasurePreserving g (uniform B) ν) :
    MeasurePreserving (Prod.map f g) (uniform (A × B)) (μ.prod ν) := by
  rw [uniform_prod]
  exact ⟨hf.measurable.prodMap hg.measurable,
    (Measure.map_prod_map _ _ hf.measurable hg.measurable).symm.trans (by rw [hf.map_eq,hg.map_eq])⟩
end Circuit.Ticket
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
