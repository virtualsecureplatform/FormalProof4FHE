module
public import FormalProof4FHE.TFHE.PBSGroupedBlock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable (s : Finset Op) (a : ℕ)
def high := s.filter fun p => p.1 = a
def low := s.filter fun p => p.1 < a

theorem pieces (h : lastAt s a) : high s a ∪ low s a = s := by
  ext p
  simp only [Finset.mem_union,high,low,Finset.mem_filter]
  exact ⟨Or.rec And.left And.left,fun hp =>
    (lt_or_eq_of_le (h p hp)).symm.imp (And.intro hp) (And.intro hp)⟩

theorem apart : Disjoint (high s a) (low s a) := by
  exact Finset.disjoint_left.mpr fun p h₁ h₂ =>
    (Finset.mem_filter.mp h₂).2.ne (Finset.mem_filter.mp h₁).2

theorem partition (h : lastAt s a) : (high s a).card + (low s a).card = s.card := by
  rw [← Finset.card_union_of_disjoint (apart s a),pieces s a h]

variable {ρ : Type} (v : Exposure.Trace ρ)

def event (s : Finset Op) (R : RingTape) (z : ρ) :=
  (∀ p ∈ s, v.ok R z p.1) ∧ ∃ u ⊆ s, u.Nonempty ∧ edgesum u (v.get R z) = 0

def uses (s w : Finset Op) (R : RingTape) (z : ρ) :=
  ∃ u ⊆ s, u.Nonempty ∧ v.ok R z a ∧ edgesum u (v.get R z) ∈ targets w (v.get R z)

theorem split (h : lastAt s a) (R : RingTape) (z : ρ) (he : event v s R z) :
    event v (low s a) R z ∨ uses a v (high s a) (low s a) R z := by
  obtain ⟨hg,u,hu,hn,hm⟩ := he
  have hl : lastAt u a := fun p hp => h p (hu hp)
  by_cases ht : (high u a).Nonempty
  · right
    obtain ⟨p,hp⟩ := ht
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_filter.mp hp
    refine ⟨high u a,Finset.filter_subset_filter _ hu,⟨p,hp⟩,hp₂ ▸ hg p (hu hp₁),?_⟩
    exact marked _ _ (low u a) (Finset.filter_subset_filter _ hu)
      (apart u a) _ (by rwa [pieces u a hl])
  left
  refine ⟨fun p hp => hg p (Finset.mem_filter.mp hp).1,u,?_,hn,hm⟩
  intro p hp
  have he : p.1 ≠ a := fun hi => ht ⟨p,Finset.mem_filter.mpr ⟨hp,hi⟩⟩
  exact Finset.mem_filter.mpr ⟨hu hp,lt_of_le_of_ne (hl p hp) he⟩
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
