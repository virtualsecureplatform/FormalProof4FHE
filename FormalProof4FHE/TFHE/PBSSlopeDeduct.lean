module
public import FormalProof4FHE.TFHE.PBSSlopeBill
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 4096
open Grouped (high)
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ)
  (s : Finset Op) (a i : ℕ)

theorem deduct (hs : orderedEdges s) (hl : lastAt s a) (hv : Grouped.ready v s)
    (ht : admit s i) (hp : 0 < (high s a).card) (hd : (high s a).card + 33*i ≤ 286)
    (hlow : Grouped.cost v (Grouped.low s a) ≤ reserve (Grouped.low s a).card i) :
    Grouped.cost v s ≤ reserve s.card i := by
  have hg := ht.2.1
  have hi := ht.1
  have he := Grouped.partition s a hl
  refine (peel v s a i (k := 821-11*i) hs hl hv (by omega)).trans ?_
  refine (add_le_add hlow (payment _ _ hp hi)).trans_eq ?_
  rw [reserve,reserve,reserve,←add_mul,←Nat.cast_add,Nat.add_comm,he]

theorem empty : Grouped.cost v ∅ ≤ reserve 0 i := by
  refine (Grouped.empty v i).trans ?_
  rw [Grouped.amount,show Grouped.units 0 = 0 by decide,reserve,Nat.cast_zero,zero_mul,zero_mul]
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
