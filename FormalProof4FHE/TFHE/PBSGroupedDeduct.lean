module
public import FormalProof4FHE.TFHE.PBSGroupedPay
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 4096
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ)
  (s : Finset Op) (a i : ℕ)

theorem deduct (hs : orderedEdges s) (hl : lastAt s a) (hv : ready v s)
    (ht : admit s i) (hp : 0 < (high s a).card) (hd : (high s a).card + 22*i ≤ 198)
    (hlow : cost v (low s a) ≤ amount (low s a).card i) :
    cost v s ≤ amount s.card i := by
  have hg := ht.2.1
  have hi := ht.1
  have he := partition s a hl
  rw [show (low s a).card = s.card - (high s a).card by omega] at hlow
  let k := 569-11*i+(extra s.card (high s a).card i+1)/2
  have hu : s.card + (high s a).card ≤ 2*k := by unfold k extra;omega
  exact (peel v s a hs hl hv hu (by unfold k; omega)).trans
    ((add_le_add hlow le_rfl).trans (pay hg hd hp (by omega)))

theorem empty (i : ℕ) : cost v ∅ ≤ amount 0 i := by
  have h (R z) : ¬event v ∅ R z := by
    rintro ⟨_,u,hu,hn,_⟩
    obtain ⟨p,hp⟩ := hn
    exact Finset.notMem_empty p (hu hp)
  simp only [cost,flag_false (h _ _),Fintype.expect_const]
  unfold amount
  positivity
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
