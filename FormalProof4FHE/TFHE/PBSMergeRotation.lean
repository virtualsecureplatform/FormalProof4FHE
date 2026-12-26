module
public import FormalProof4FHE.TFHE.PBSMergeNext
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
variable (rows : RowLaws stock) (t : Twiddles) (z : Frame)
    (i : Bool) (d : ℕ)

def rotated (k : Key) :=
  let c := Tree.leaf (result t k z)
  ¬exceptional k.1 ∧ Coupled.event (secret k.1) t k.2.1 k.2.2.2 c c i i k.2.2.1 d

theorem selected (k : Secret) (R : RingTape) :
    (dist rows).real {p | rotated t z i d (k,R,p)} ≤
      𝔼 u, (rowDist rows).real {r | Coupled.possible (secret k) t R r i i u d} := by
  rw [← Coupled.mean_left (rowDist rows) (fun u r => Coupled.possible (secret k) t R r i i u d)]
  refine compare_draw (rowDist rows) _ _ fun r => ?_
  let c := Tree.leaf (result t (k,R,0,r) z)
  refine le_trans ?_ (Coupled.shift (secret k) t R r c c i i d)
  exact Finset.expect_le_expect fun _ _ => monoFlag fun h => h.2

theorem rotation :
    (keys rows).real (Set.ofPred (rotated t z i d)) ≤ Dense.bill d := by
  rw [keys,Coupled.mean_left (History.law rows) (fun k w => rotated t z i d (k,w))]
  refine le_trans ?_ (Dense.average d)
  refine Finset.expect_le_expect fun k _ => ?_
  by_cases h : exceptional k
  · simpa only [rotated,h,not_true,false_and,Set.ofPred_false,measureReal_empty] using
      Dense.positive_cost d k
  rw [History.law,Coupled.mean_left (dist rows) (fun R p => rotated t z i d (k,R,p))]
  refine (Finset.expect_le_expect fun R _ => selected rows t z i d k R).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun u _ =>
    Dense.possible_bound d (secret k) t i i rows (not_not.mp (not_or.mp h).2) u
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
