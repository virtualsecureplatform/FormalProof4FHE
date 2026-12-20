module
public import FormalProof4FHE.TFHE.PBSPanelProbe
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Panel
open Triple.Dormant Nibble
open scoped Classical
variable (x c : Cipher)
def used (i : Suffix) := ∃ r, Direct.digit i r c ≠ 0
def places := Finset.univ.filter (used c)
def pivot : Suffix := ⟨0,by decide⟩

theorem many (h : ¬Four.sparse c) : 263 ≤ (places c).card := by
  let s := Finset.univ.filter fun i => ¬used c i
  have he : (places c).card + s.card = 394 :=
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := used c) |>.trans
      (Finset.card_univ.trans (Fintype.card_fin _))
  have hz (i : Suffix) (hi : i ∈ s) :
      ∑ r : Four.RowNo, Four.zeroDigit c i r = 7 := by
    have ht (r : Four.RowNo) : Direct.digit i r c = 0 :=
      not_ne_iff.mp fun hn => (Finset.mem_filter.mp hi).2 ⟨r,hn⟩
    simp only [Four.zeroDigit,ht,ite_true,Finset.sum_const,Finset.card_univ,
      Four.RowNo,Fintype.card_fin,smul_eq_mul,mul_one]
  have hh : s.card * 7 ≤ Four.zeroCount c := by
    calc
      _ = ∑ _ ∈ s, 7 := by rw [Finset.sum_const,smul_eq_mul]
      _ = ∑ i ∈ s, ∑ r : Four.RowNo, Four.zeroDigit c i r :=
        Finset.sum_congr rfl fun i hi => (hz i hi).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  unfold Four.sparse at h
  omega

def alone := ∀ i, i ≠ pivot → ∀ r, Direct.digit i r x = 0

theorem color (h : ¬Four.sparse c) (hx : alone x) : ∃ g, supply x c g := by
  let s := (places c).erase pivot
  have he : Fintype.card Col ≤ Fintype.card ↥s := by
    rw [Fintype.card_fin,Fintype.card_coe]
    have hh := many c h
    unfold s
    by_cases ha : pivot ∈ places c
    · rw [Finset.card_erase_of_mem ha]
      omega
    rw [Finset.erase_eq_of_notMem ha]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  let v : Col → Suffix := fun j => (e j).val
  have hi : Function.Injective v := fun _ _ ht => e.injective (Subtype.ext ht)
  refine ⟨Function.extend v id (fun _ => 0),fun j => ?_⟩
  have hj : v j ∈ s := (e j).property
  obtain ⟨ht,hu⟩ := Finset.mem_erase.mp hj
  obtain ⟨r,hr⟩ := (Finset.mem_filter.mp hu).2
  exact ⟨v j,r,hi.extend_apply _ _ _,hx _ ht _,hr⟩
end Circuit.Panel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
