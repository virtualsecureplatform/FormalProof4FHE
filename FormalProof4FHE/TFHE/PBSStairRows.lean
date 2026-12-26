module
public import FormalProof4FHE.TFHE.PBSStairRow
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stair
open Triple.Dormant Nibble
variable (s : Setup stock) (b : Bool) (e : Word)
variable (a : Suffix → Sign) (d : Direction)

/-- Row j reads coordinate j minus the sum of its predecessors. -/
def row (j : ℕ) (i : Suffix) : Sign :=
  if i.val = j then some true else if i.val < j then some false else none

def total (n : ℕ) (i : Suffix) : Sign := if i.val < n then some true else none

def partialSum (n : ℕ) := ∑ i : Suffix, if i.val < n then cell d i else 0

theorem total_coeff (n : ℕ) :
    coeff (request s b e (total n)) d = partialSum d n := by
  rw [response,partialSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold total
  split <;> simp [value]

theorem row_value (j : ℕ) (i : Suffix) :
    (value (row j i) : Z) * cell d i =
      (if i.val = j then cell d i else 0) - (if i.val < j then cell d i else 0) := by
  by_cases he : i.val = j
  · simp [row,he,value]
  by_cases hl : i.val < j <;> simp [row,he,hl,value]

theorem term (i : Suffix) :
    (∑ l : Suffix, if l.val = i.val then cell d l else 0) = cell d i := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [ite_eq_left rfl]
  intro j _ hj
  exact ite_eq_right (fun he => hj (Fin.ext he))

theorem row_coeff (i : Suffix) :
    coeff (request s b e (row i.val)) d = cell d i - partialSum d i.val := by
  rw [response]
  simp only [row_value,Finset.sum_sub_distrib,term,partialSum]

theorem start : partialSum d 0 = 0 := by simp [partialSum]

theorem more (i : Suffix) :
    partialSum d (i.val+1) = partialSum d i.val + cell d i := by
  rw [←term d i]
  unfold partialSum
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : l.val < i.val
  · rw [ite_eq_left (Nat.lt_succ_of_lt h),ite_eq_left h,ite_eq_right h.ne,add_zero]
  rw [ite_eq_right h]
  by_cases he : l.val = i.val
  · simp only [he,Nat.lt_succ_self,ite_true,zero_add]
  rw [ite_eq_right (show ¬l.val < i.val+1 by omega),ite_eq_right he,add_zero]
end Circuit.Stair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
