module
public import FormalProof4FHE.TFHE.PBSSlideMotion
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slide
open Double Triple.Dormant Fiber

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
  (os : List Op) (o : Op) (h : firstRead n os o) (hn : os.length ≤ 846)

include h hn in
theorem input_loss (k : Secret) (e : Fin (n+1) → Word) (w : Sample) :
    (𝔼 m, flag (loss bits t os o (k,(m,e),w))) ≤ 1/2^134 := by
  obtain ⟨a,ha,hx⟩ := h
  obtain ⟨d,hd⟩ := amount a os o hx
  apply perm_bound _ (fun u => Equiv.addRight (shiftBy a d u))
  intro m
  refine le_trans ?_ (no_pivot _ (motion bits k t w e a d m os o ha hd)
    (prior (secret k) t (Circuit.inputs bits k (m,e)) w os) (by rw [prior_length];exact hn))
  apply Finset.expect_le_expect
  intro u _
  apply monoFlag
  rintro ⟨hg,hb⟩ hf
  apply hb
  rw [prior,History.independent]
  refine ⟨?_,not_not.mp hg⟩
  change Free ⟨prior (secret k) t (Circuit.inputs bits k (m+shiftBy a d u,e)) w os,_⟩
  rwa [prior_eq bits k t w e a d u m os ha]

include h hn in
theorem first_bound :
    (stockLaw rows (n+1)).real (Set.ofPred (loss bits t os o)) ≤ 1/2^134 := by
  apply Gates.average _ _ (by norm_num)
  intro k
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => loss bits t os o (k,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by norm_num)
  rintro ⟨e,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  rintro ⟨R,W⟩ _
  exact input_loss bits t os o h hn k e (R,W,x)

end Circuit.Slide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
