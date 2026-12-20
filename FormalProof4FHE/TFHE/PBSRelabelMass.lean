module
public import FormalProof4FHE.TFHE.PBSRelabelDegree
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Relabel
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (high)
variable {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (s u : Finset Op) (a : ℕ)

theorem degree (hu : u ⊆ image σ s) :
    (high u a).card ≤ score s (index σ.symm a) := by
  let i := index σ.symm a
  let t := s.filter fun p => p.1 = i
  let w := s.filter fun p => p.2 = i
  have hs : high u a ⊆ image σ (t ∪ w) := by
    intro p hp
    obtain ⟨h,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (hu h)
    refine Finset.mem_image.mpr ⟨q,Finset.mem_union.mpr ?_,rfl⟩
    rw [top] at he
    rcases le_total (index σ q.1) (index σ q.2) with h|h
    · exact .inr (Finset.mem_filter.mpr ⟨hq,by
        rw [max_eq_right h] at he
        exact (inverse σ _).symm.trans (congrArg (index σ.symm) he)⟩)
    exact .inl (Finset.mem_filter.mpr ⟨hq,by
      rw [max_eq_left h] at he
      exact (inverse σ _).symm.trans (congrArg (index σ.symm) he)⟩)
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (Finset.card_union_le t w))

theorem distinct :
    ((high u a).image (fun p => index σ.symm p.2)).card = (high u a).card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq h
  exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
    (injective σ.symm h)

theorem square (ha : a < n+1) (hu : u ⊆ image (order s n) s) :
    (high u a).card * (high u a).card ≤ 2*s.card := by
  let B := (high u a).image (fun p => index (order s n).symm p.2)
  have hb : B.card = (high u a).card := distinct _ _ _
  refine le_trans ?_ (total s B)
  have h (i : ℕ) (hi : i ∈ B) : (high u a).card ≤ score s i := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hp
    exact (degree _ _ _ _ hu).trans (earlier s ha ((sorted _ _ p (hu h)).trans_eq h'))
  exact le_trans (by simp [hb]) (Finset.sum_le_sum h)
end Circuit.Relabel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
