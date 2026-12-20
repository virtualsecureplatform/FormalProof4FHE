module
public import FormalProof4FHE.TFHE.PBSBundleRecovery
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bundle
open Double Triple.Dormant Fiber
open Pivot (Site col)

/-- Interval lengths after spreading by a word in [0, 22136).
A selected lowest row has two disjoint digit blocks before spreading.
An unselected one has a single block once its tag is recovered. -/
def cost (r : Fin stock.ksRows) (p : Prop) [Decidable p] (l : ℕ) : ℕ :=
  if r = bottom then (if p ∧ l = 0 then 284280 else 808568) else 1

theorem cost_sum (r : Fin stock.ksRows) (p : Prop) [Decidable p] :
    (∑ v : Fin (radix r p), (cost r p v.val : ℝ)) ≤
      (Priority.labels p : ℝ) * (if r = bottom then 273212 else 1) := by
  by_cases hr : r = bottom <;> by_cases hp : p <;>
    norm_num [radix,cost,Priority.labels,Fin.sum_univ_two,hr,hp]
  rw [show radix r p = 2 by simp [radix,hr,hp]]
  norm_num [Fin.sum_univ_two]

def breadth {s : Finset Site} (c : Choice s) (i : Suffix) : ℕ :=
  cost bottom ((i,bottom) ∈ s) (c (i,bottom)).val

theorem factor {s : Finset Site} (c : Choice s) :
    (∏ j : Site, (cost j.2 (j ∈ s) (c j).val : ℝ)) = ∏ i, (breadth c i : ℝ) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_eq_single_of_mem bottom (Finset.mem_univ _)]
  · rfl
  intro r _ hr
  simp [cost,hr]

set_option exponentiation.threshold 18000 in
theorem total (s : Finset Site) :
    (∑ c : Choice s, ∏ i, (breadth c i : ℝ)) ≤
      (Fintype.card (Priority.Record s):ℝ) * 273212^394 := by
  let f (j : Site) (l : Fin (radix j.2 (j ∈ s))) := (cost j.2 (j ∈ s) l.val:ℝ)
  have hu : (∑ c : Choice s, ∏ i, (breadth c i : ℝ)) = ∏ j, ∑ l, f j l := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun c _ => (factor c).symm
  rw [hu]
  refine le_trans (Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg
    fun l _ => Nat.cast_nonneg _) (fun j _ => cost_sum j.2 (j ∈ s))) ?_
  rw [Finset.prod_mul_distrib,Fintype.card_pi,Nat.cast_prod]
  simp only [Fintype.card_fin]
  have hm : (∏ j : Site, if j.2 = bottom then (273212:ℝ) else 1) = 273212^394 := by
    rw [Fintype.prod_prod_type]
    simp [Finset.prod_const,Finset.card_univ,show switched stock = 394 by rfl]
  rw [hm]
end Circuit.Bundle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
