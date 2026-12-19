module
public import FormalProof4FHE.TFHE.PBSGroupedUnseen
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
/-- After i moves, the next move needs at least
199 − 22i incident edges. At most i of those lead back to a
previously moved vertex. -/
def room (i : ℕ) := 960 + 23*i*(i-1)/2 - 199*i

def admit (s : Finset Op) (i : ℕ) :=
  i ≤ 8 ∧ s.card ≤ 960 ∧ (live s i).card ≤ room i

theorem next_room (i : ℕ) (hi : i < 8) :
    room i + i + 22*i ≤ room (i+1) + 199 := by
  interval_cases i <;> decide

variable (s : Finset Op) (a i : ℕ)

theorem proceed (h : admit s i) (hd : 198 < (high s a).card + 22*i) :
    admit (s.image (turn a)) (i+1) := by
  obtain ⟨hi,hg,hr⟩ := h
  have he := leaving s a i
  have ht : i < 8 := by
    by_contra! hn
    obtain rfl : i = 8 := by omega
    rw [show room 8 = 12 by decide] at hr
    omega
  have hc := next_room i ht
  exact ⟨ht,Finset.card_image_le.trans hg,by omega⟩

theorem stay (h : admit s i) : admit (low s a) i := by
  have hl : low s a ⊆ s := Finset.filter_subset _ _
  exact ⟨h.1,(Finset.card_le_card hl).trans h.2.1,
    (Finset.card_le_card (Finset.filter_subset_filter _ hl)).trans h.2.2⟩
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
