module
public import FormalProof4FHE.TFHE.PBSInteriorPrice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Interior
open Triple.Dormant Energy
open Merge (Frame)
variable (rows : RowLaws stock) (t : Twiddles) (z w y : Frame) (i : Bool) (d l : ℕ)

def cost (l : ℕ) (k : Secret) :=
  2 * Real.exp (Precise.weighted (secret k) Precise.γ - Precise.threshold l)
def mean (l : ℕ) :=
  2 * Real.exp (Precise.premium Precise.γ - Precise.threshold l)

theorem average (l : ℕ) : (𝔼 k, cost l k) ≤ mean l := by
  simp only [cost,mean,Real.exp_sub,← Finset.mul_expect,← Finset.expect_div]
  gcongr
  exact Precise.joint_mean _

theorem for_key (hd : 42 ≤ d) (hl : 42 ≤ l) (k : Secret) :
    (History.law rows).real {v | joint t z w y i d l (k,v)} ≤
      Address.price d k * (cost l k + 1/2^73) := by
  by_cases ha : ActiveKey (secret k)
  · rw [History.law,Coupled.mean_left (dist rows) (fun R p => joint t z w y i d l (k,R,p))]
    refine (Finset.expect_le_expect fun R _ => conditional rows t z w y i d l k R).trans ?_
    rw [← Finset.mul_expect]
    apply mul_le_mul_of_nonneg_left _ (Address.price_nonneg _ _)
    refine le_trans ?_ (Precise.cell_bound l (secret k) t (Merge.representative y.2) y.1 rows ha)
    apply Finset.expect_le_expect
    intro R _
    refine measureReal_mono ?_ (measure_ne_top _ _)
    exact fun r h => previous t y (k,R,0,r) i d l hd hl h.2
  simp only [joint,selected,ha,false_and,Set.ofPred_false,measureReal_empty]
  exact mul_nonneg (Address.price_nonneg _ _) (by unfold cost;positivity)

def penalty (d l : ℕ) := (2^33 * Address.bill d)*mean l + Address.bill d*(1/2^73)

theorem bound (hd : 42 ≤ d) (hl : 42 ≤ l) :
    (Merge.keys rows).real (Set.ofPred (joint t z w y i d l)) ≤ penalty d l := by
  rw [Merge.keys,Coupled.mean_left (History.law rows) (fun k v => joint t z w y i d l (k,v))]
  refine (Finset.expect_le_expect fun k _ => for_key rows t z w y i d l hd hl k).trans ?_
  simp only [mul_add,Finset.expect_add_distrib,← Finset.expect_mul]
  unfold penalty
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (Address.average d) (by positivity))
  refine (Finset.expect_le_expect fun k _ => mul_le_mul_of_nonneg_right (paid k d)
    (show 0 ≤ cost l k by unfold cost;positivity)).trans ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (average l) (by unfold Address.bill;positivity)
end Circuit.Interior
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
