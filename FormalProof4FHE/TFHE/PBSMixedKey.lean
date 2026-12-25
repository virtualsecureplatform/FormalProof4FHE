module
public import FormalProof4FHE.TFHE.PBSMixedPrice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
open Merge (Frame Key)
variable (q : Dyadic.Rate) (n : ℕ) (rows : RowLaws stock) (t : Twiddles)
    (z w y : Frame) (i : Bool) (d l : ℕ)

def light (a : Key) := ¬Spectral.heavy (secret a.1) a.2.1

def event (a : Key) := light a ∧ Interior.joint t z w y i d l a

theorem for_key (hn : n ≤ 222) (hd : 42 ≤ d) (hl : 42 ≤ l) (k : Secret) :
    (History.law rows).real {v | event t z w y i d l (k,v)} ≤
      Address.price d k * (cost q n l k + 1/2^n) := by
  by_cases ha : ActiveKey (secret k)
  · rw [History.law,Coupled.mean_left (dist rows) (fun R p => event t z w y i d l (k,R,p))]
    have he := mul_le_mul_of_nonneg_left
      (RMS.cell_bound q n l (secret k) t (Merge.representative y.2) y.1 rows hn ha)
      (Address.price_nonneg d k)
    rw [Finset.mul_expect] at he
    refine le_trans (Finset.expect_le_expect ?_) he
    intro R _
    by_cases hr : Spectral.heavy (secret k) R
    · have hz : {p | event t z w y i d l (k,R,p)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h => h.1 hr
      rw [hz,measureReal_empty]
      exact mul_nonneg (Address.price_nonneg _ _) measureReal_nonneg
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
      ((Interior.conditional rows t z w y i d l k R).trans ?_)
    · exact fun _ h => h.2
    apply mul_le_mul_of_nonneg_left _ (Address.price_nonneg _ _)
    exact measureReal_mono (fun r h => previous t y (k,R,0,r) i d l hd hl hr h.2) (measure_ne_top _ _)
  simp only [event,Interior.joint,Interior.selected,ha,false_and,and_false,
    Set.ofPred_false,measureReal_empty]
  exact mul_nonneg (Address.price_nonneg _ _) (by unfold cost;positivity)

theorem bound (hn : n ≤ 222) (hd : 42 ≤ d) (hl : 42 ≤ l) :
    (Merge.keys rows).real (Set.ofPred (event t z w y i d l)) ≤ penalty q n d l := by
  rw [Merge.keys,Coupled.mean_left (History.law rows) (fun k v => event t z w y i d l (k,v))]
  exact (Finset.expect_le_expect fun k _ => for_key q n rows t z w y i d l hn hd hl k).trans
    (average q n d l)
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
