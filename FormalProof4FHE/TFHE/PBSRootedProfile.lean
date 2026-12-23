module
public import FormalProof4FHE.TFHE.PBSRootedRanges
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rooted
open Double Triple.Dormant
open Chronology (graph number edge clean)
open Cone (Slice rename includeGate demand slice)
variable (n : ℕ) (os : List Op)

theorem split (s : Finset Op) (a : ℕ) :
    (s.filter fun p => p.1 ≤ a).card + (above s a).card = s.card ∧
    (Grouped.high s a).card + (above s a).card = (s.filter fun p => a ≤ p.1).card := by
  constructor
  · simpa only [above,not_le] using
      Finset.card_filter_add_card_filter_not (s := s) (p := fun p => p.1 ≤ a)
  have he : (s.filter fun p => a ≤ p.1).filter (fun p => p.1 = a) = Grouped.high s a := by
    ext p
    simp [Grouped.high]
    omega
  have hh : (s.filter fun p => a ≤ p.1).filter (fun p => ¬p.1 = a) = above s a := by
    ext p
    simp only [above,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp,hl⟩,hn⟩
      exact ⟨hp,lt_of_le_of_ne hl (Ne.symm hn)⟩
    exact fun ⟨hp,hl⟩ => ⟨⟨hp,hl.le⟩,hl.ne'⟩
  rw [← he,← hh,Finset.card_filter_add_card_filter_not]

/-- If a program was sliced for m outputs, at every vertex
at most m more gates start at this vertex than start at a later one. -/
theorem regular (r : Slice) (js : List ℕ) (h : covers n r js) :
    FanIn.regular (graph n r.code).toFinset (r.code.length+js.length) := by
  intro a _
  have ht := produced n r.code a
  have hu := used n a r js h
  obtain ⟨hl,hg⟩ := split (graph n r.code).toFinset a
  have hn := List.toFinset_card_le (graph n r.code)
  rw [Chronology.graph_length] at hn
  omega

end Circuit.Rooted
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
