module
public import FormalProof4FHE.TFHE.PBSRelabelMass
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Balanced
open Double Triple.Dormant Fiber Exposure Expansion Expansion.Term
open Grouped (high)
variable {n : ℕ} (t z : Term n)
local notation "G" => List.toFinset (Chronology.graph n (code t))
local notation "D" => address (schedule t)

/-- Charge extra occurrences of any one internal expression. -/
theorem extra (hz : z ∈ pool t) :
    (pool t).card + (shared t).card + (count t z - 2) ≤ (nodes t).length := by
  rw [←List.sum_toFinset_count_eq_length]
  have h : (shared t).card = ∑ x ∈ pool t, if 2 ≤ count t x then 1 else 0 := by
    rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,Expansion.shared]
  rw [h]
  calc
    _ = ∑ x ∈ pool t, ((1 + if 2 ≤ count t x then 1 else 0) +
        if x = z then count t z-2 else 0) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,
        Finset.sum_ite_eq',ite_eq_left hz]
    _ ≤ _ := Finset.sum_le_sum fun x hx => by
      have hp := List.count_pos_iff.mpr (List.mem_toFinset.mp hx)
      unfold count
      split
      · split <;> subst_vars <;> omega
      split <;> subst_vars <;> omega

theorem reserve (hz : z ∈ schedule t) :
    2*(front t).card + count t z ≤ (nodes t).length + 3 := by
  have he := extra t z (List.mem_toFinset.mpr ((listed t z).mp hz))
  have hs := Expansion.small t
  omega
end Circuit.Balanced
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
