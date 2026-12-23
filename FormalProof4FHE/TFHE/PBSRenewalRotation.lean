module
public import FormalProof4FHE.TFHE.PBSDyadicTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Renewal
open Triple.Dormant Energy
open Merge (Frame Key)
variable (rows : RowLaws stock) (t : Twiddles) (z w : Frame)
    (i j : Bool) (d : ℕ)

def rotated (k : Key) :=
  let a := Tree.leaf (Merge.result t k z)
  let b := Tree.leaf (Merge.result t k w)
  ActiveKey (secret k.1) ∧ Precise.event (secret k.1) t k.2.1 k.2.2.2 a b i j k.2.2.1 d

theorem selected (k : Secret) (R : RingTape) :
    (dist rows).real {p | rotated t z w i j d (k,R,p)} ≤
      𝔼 u, (rowDist rows).real {r | Precise.possible (secret k) t R r i j u d} := by
  rw [← Coupled.mean_left (rowDist rows) (fun u r => Precise.possible (secret k) t R r i j u d)]
  refine compare_draw (rowDist rows) _ _ fun r => ?_
  let a := Tree.leaf (Merge.result t (k,R,0,r) z)
  let b := Tree.leaf (Merge.result t (k,R,0,r) w)
  refine le_trans ?_ (Precise.transfer (secret k) t R r a b i j d)
  exact Finset.expect_le_expect fun _ _ => monoFlag fun h => h.2

theorem rotation (q : Dyadic.Rate) (n : ℕ) (hn : n ≤ 1003) :
    (Merge.keys rows).real (Set.ofPred (rotated t z w i j d)) ≤ Dyadic.bill q n d := by
  rw [Merge.keys,Coupled.mean_left (History.law rows) (fun k u => rotated t z w i j d (k,u))]
  refine le_trans ?_ (Dyadic.rate q n d)
  refine Finset.expect_le_expect fun k _ => ?_
  by_cases h : ActiveKey (secret k)
  · rw [History.law,Coupled.mean_left (dist rows) (fun R p => rotated t z w i j d (k,R,p))]
    refine (Finset.expect_le_expect fun R _ => selected rows t z w i j d k R).trans ?_
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun u _ =>
      Dyadic.possible_bound q n d (secret k) t i j rows hn h u
  simp only [rotated,h,false_and,Set.ofPred_false,measureReal_empty]
  unfold Dyadic.cost
  positivity
end Circuit.Renewal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
