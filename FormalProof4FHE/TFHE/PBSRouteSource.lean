module
public import FormalProof4FHE.TFHE.PBSRadiusShare
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Route
open Double Triple.Dormant Fiber Slide Coupled

set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def stuck (os : List Op) (o : Op) (v : Batch (n+1)) :=
  ¬ pivot (secret v.1) t (Circuit.inputs bits v.1 v.2.1) v.2.2 os o

variable
  (os : List Op) (o : Op) (h : firstRead n os o) (hn : os.length ≤ 846)

include h hn in
theorem source_mean (k : Secret) (e : Fin (n+1) → Word) (w : Sample) :
    (𝔼 m, flag (stuck bits t os o (k,(m,e),w))) ≤ 1/2^134 := by
  obtain ⟨a,ha,hx⟩ := h
  obtain ⟨d,hd⟩ := amount a os o hx
  apply perm_bound _ (fun u => Equiv.addRight (shiftBy a d u))
  intro m
  refine le_trans ?_ (no_pivot _ (motion bits k t w e a d m os o ha hd)
    (prior (secret k) t (Circuit.inputs bits k (m,e)) w os) (by rw [prior_length];exact hn))
  apply Finset.expect_le_expect
  intro u _
  apply monoFlag
  intro hb hf
  apply hb
  change Free ⟨prior (secret k) t (Circuit.inputs bits k (m+shiftBy a d u,e)) w os,_⟩
  rwa [prior_eq bits k t w e a d u m os ha]

include h hn in
theorem source_bound :
    (stockLaw rows (n+1)).real (Set.ofPred (stuck bits t os o)) ≤ 1/2^134 := by
  apply Gates.average _ _ (by norm_num)
  intro k
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => stuck bits t os o (k,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by norm_num)
  rintro ⟨e,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  rintro ⟨R,W⟩ _
  exact source_mean bits t os o h hn k e (R,W,x)


end Circuit.Route
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
