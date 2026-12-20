module
public import FormalProof4FHE.TFHE.PBSPeakConv
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Peak
open Triple.Dormant
/-- Extract one multiplicity by evaluating a polynomial at a base
larger than the total number of objects. Carries from lower degrees
are excluded before using integer division. -/
theorem packed {α : Type} [Fintype α] (f : α → ℕ) {b : ℕ}
    (hb : Fintype.card α < b) (k : ℕ) :
    (∑ x, if f x = k then 1 else 0 : ℕ) = ((∑ x, b^f x) / b^k) % b := by
  have hp : 0 < b := by omega
  let l (x : α) := if f x < k then b^f x else 0
  let m (x : α) := if f x = k then 1 else 0
  let u (x : α) := if k < f x then b^(f x-(k+1)) else 0
  have hm : ∑ x, m x < b := by
    refine lt_of_le_of_lt ?_ hb
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using
      (Finset.sum_le_sum (s := Finset.univ) (fun x _ => show m x ≤ 1 by unfold m;split <;> decide))
  have hl : ∑ x, l x < b^k := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le b)
    rw [Finset.mul_sum]
    have hc (x : α) : b*l x ≤ b^k := by
      unfold l
      split
      · rw [←pow_succ']
        exact Nat.pow_le_pow_right hp (by omega)
      rw [mul_zero]
      exact Nat.zero_le _
    refine (Finset.sum_le_sum fun x _ => hc x).trans_lt ?_
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    exact Nat.mul_lt_mul_of_pos_right hb (by positivity)
  have he : (∑ x, b^f x) = ∑ x, (l x + b^k * (m x + b*u x)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases lt_trichotomy (f x) k with h|h|h
    · simp [l,m,u,h,h.ne,not_lt.mpr h.le]
    · simp [l,m,u,h]
    simp only [l,m,u,h,not_lt.mpr h.le,h.ne',ite_true,ite_false,zero_add,←mul_assoc,
      ←pow_succ,←pow_add,Nat.add_sub_of_le h]
  rw [he,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,
    ←Finset.mul_sum,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hl,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]
end Circuit.Peak
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
