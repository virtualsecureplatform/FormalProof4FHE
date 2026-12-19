module
public import FormalProof4FHE.TFHE.PBSPivotWord
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber
open Slide
open Branch (locked)
set_option exponentiation.threshold 8192

theorem no_shift (f : Field → Cipher) (h : travels f) (cs : List Cipher) (hc : cs.length ≤ 4210) :
    (𝔼 u, flag (¬ Stride.Shiftable ⟨cs,f u⟩)) ≤ 1/2^147 := by
  refine le_trans ?_ ((Four.sum_bound (fun i : Signed.Codes 2487 =>
    fun u => Signed.marks (f u) = menu cs i)
      (fun _ => Branch.uniform_marks _ h _)).trans ?_)
  · exact Finset.expect_le_expect fun u _ => monoFlag (listed cs hc _)
  rw [Signed.card_codes]
  norm_num


set_option exponentiation.threshold 8192
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

variable
  (os : List Op) (o : Op) (h : firstRead n os o) (hn : os.length ≤ 4210)

include h hn in
theorem source_mean (k : Secret) (e : Fin (n+1) → Word) (w : Sample) :
    (𝔼 m, flag (locked bits t os o (k,(m,e),w))) ≤ 1/2^147 := by
  obtain ⟨a,ha,hx⟩ := h
  obtain ⟨d,hd⟩ := amount a os o hx
  apply perm_bound _ (fun u => Equiv.addRight (shiftBy a d u))
  intro m
  refine le_trans ?_ (no_shift _ (motion bits k t w e a d m os o ha hd)
    (prior (secret k) t (Circuit.inputs bits k (m,e)) w os) (by rw [prior_length];exact hn))
  apply Finset.expect_le_expect
  intro u _
  apply monoFlag
  intro hb hf
  apply hb
  change Stride.Shiftable ⟨prior (secret k) t (Circuit.inputs bits k (m+shiftBy a d u,e)) w os,_⟩
  rwa [prior_eq bits k t w e a d u m os ha]

include h hn in
theorem source_bound :
    (stockLaw rows (n+1)).real (Set.ofPred (locked bits t os o)) ≤ 1/2^147 := by
  apply Gates.average _ _ (by norm_num)
  intro k
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => locked bits t os o (k,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by norm_num)
  rintro ⟨e,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  rintro ⟨R,W⟩ _
  exact source_mean bits t os o h hn k e (R,W,x)


end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
