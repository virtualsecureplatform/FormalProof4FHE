module
public import FormalProof4FHE.TFHE.PBSFiveDominate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant
variable (t : Twiddles) (bits : Fin 1 → Bool) (rows : RowLaws stock)
theorem blocked5_average (k : Secret) (e : Fin 1 → Word) (r : RowWords) :
    (𝔼 a, 𝔼 U, 𝔼 W, flag (blocked5 t bits (k,(a,e),U,W,r))) ≤ 1/2^43 := by
  refine le_trans (Finset.expect_le_expect fun a _ =>
    Finset.expect_le_expect fun U _ => domination5 t bits k e r a U) ?_
  rw [swap_six]
  exact reference_five k bits e t r

theorem blocked5_bound :
    (stockLaw rows 1).real (Set.ofPred (blocked5 t bits)) ≤ 1/2^43 := by
  apply Gates.average _ _ (by norm_num)
  intro q
  rw [← (reordered rows).measureReal_eq (p := fun z => blocked5 t bits (q,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by norm_num)
  rintro ⟨u,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  refine le_trans ?_ (blocked5_average t bits q u x)
  apply Finset.expect_le_expect
  intro a _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact le_rfl


theorem fifth_block (v : Batch 1) (h : Stride.outstanding t bits 1 v) : blocked5 t bits v := by
  obtain ⟨hn,j,hj,hu⟩ := h
  obtain rfl : j = 0 := by omega
  have hh := (not_or.mp (not_or.mp hn).2).2
  refine ⟨hh,fun hf => hu.2.2.1 ⟨hf,.inr ?_⟩⟩
  obtain ⟨hb,hs,hd⟩ := (show ¬ blocked t bits v ∧ ¬ stuck t bits v ∧
      ¬ blocked4 t bits v from ⟨(not_or.mp hh).1,not_or.mp (not_or.mp hh).2⟩)
  let d := tree (inputs bits v.1 v.2.1) (chain 3) 0
  have hw : Free (record (withRing (secret v.1) v.2.2.1) t v.2.2.2.2 d d v.2.2.2.1) :=
    not_not.mp fun h => hd ⟨hb,hs,h⟩
  exact Stride.of_free _ hw

theorem fifth_paid :
    (stockLaw rows 1).real (Set.ofPred (Stride.outstanding t bits 1)) ≤ 1/2^43 :=
  (measureReal_mono (fun v h => fifth_block t bits v h)).trans (blocked5_bound t bits rows)

/-- One joint budget for the input and all five outputs at a strict
radius of 1/48 turn, with a single draw of both evaluation keys. -/
theorem five :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t bits (chain 5))) ≤ 11651/2^54 := by
  refine (Stride.extension t bits rows 1).trans
    ((add_le_add le_rfl (fifth_paid t bits rows)).trans ?_)
  norm_num

theorem five40 :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t bits (chain 5))) ≤ 1/2^40 :=
  (five t bits rows).trans (by norm_num)

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
