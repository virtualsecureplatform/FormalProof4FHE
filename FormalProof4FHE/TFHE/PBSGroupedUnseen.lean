module
public import FormalProof4FHE.TFHE.PBSGroupedPromote
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable (s : Finset Op) (a i : ℕ)

/-- Both endpoints are still in their original order. The first
i vertices are comparison values already moved to the front. -/
def live := s.filter fun p => i ≤ p.2

theorem old (a i : ℕ) : ((high s a).filter fun p => ¬ i ≤ p.2).card ≤ i := by
  let t := (high s a).filter fun p => ¬ i ≤ p.2
  have hinj : Set.InjOn Prod.snd (↑t : Set Op) := by
    intro p hp q hq h
    have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    exact Prod.ext (hp'.trans hq'.symm) h
  have hs : t.image Prod.snd ⊆ Finset.range i := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (not_le.mp (Finset.mem_filter.mp hp).2)
  exact (Finset.card_image_of_injOn hinj).symm.le.trans
    ((Finset.card_le_card hs).trans_eq (Finset.card_range _))

theorem leaving :
    (live (s.image (turn a)) (i+1)).card + (high s a).card ≤ (live s i).card + i := by
  let t := live s i
  let z := t.filter fun p => p.1 ≠ a
  let y := (high s a).filter fun p => i ≤ p.2
  have hz : live (s.image (turn a)) (i+1) ⊆ z.image (turn a) := by
    intro q hq
    obtain ⟨he,hi⟩ := Finset.mem_filter.mp hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    unfold turn at hi
    split at hi
    · simp at hi
    next h =>
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hp,Nat.le_of_succ_le_succ hi⟩,h⟩,rfl⟩
  have he : y = t.filter fun p => p.1 = a := by
    ext; simp [t,y,high,live,and_comm,and_left_comm]
  have hp : y.card + z.card = t.card := by
    rw [he]
    exact Finset.card_filter_add_card_filter_not (s := t) (p := fun p => p.1 = a)
  have ht := Finset.card_filter_add_card_filter_not (s := high s a) (p := fun p => i ≤ p.2)
  have hv : (live (s.image (turn a)) (i+1)).card ≤ z.card :=
    (Finset.card_le_card hz).trans Finset.card_image_le
  have hu := old s a i
  unfold y at hp
  unfold t at hp
  omega
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
