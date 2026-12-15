module
public import FormalProof4FHE.HasteBoots.WhirRoundRecovery

@[expose] public section
/-! Minimum total draw count for the exact, no-grinding-credit union
bound with the four fixed recovery certificates at 2^46 commands. -/
namespace FormalProof4FHE.HasteBoots.WhirRoundAllocation
open WhirRoundRecovery (budget tuned price raw cutoff)
open WhirRoundGuarantee (Limits)
open WhirRoundFold (bits queries)
noncomputable section

theorem convex (r s : ℚ) (k : ℕ) (lo : 0 ≤ r) (hi : r ≤ 1)
    (left : s ≤ r^k * (1 - r)) (right : r^(k+1) * (1 - r) ≤ s) (n : ℕ) :
    r^(k+1) + s * (k+1 : ℕ) ≤ r^n + s * n := by
  have dec (m : ℕ) (hm : m ≤ k) :
      r^(m+1) + s * (m+1 : ℕ) ≤ r^m + s * m := by
    have h := left.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one lo hi hm) (sub_nonneg.mpr hi))
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    linarith
  have inc (m : ℕ) (hm : k+1 ≤ m) :
      r^m + s * m ≤ r^(m+1) + s * (m+1 : ℕ) := by
    have h := (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one lo hi hm) (sub_nonneg.mpr hi)).trans right
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    linarith
  rcases le_total (k+1) n with h | h
  · induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact ih.trans (inc m hm)
  induction h using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ m hm ih => exact ih.trans (dec m (by omega))

def slope : ℚ := 1 / (5 * 2^174)
def ratio (i : Fin 4) : ℚ := (cutoff i : ℚ) / 2^bits i

theorem marginal (i : Fin 4) :
    0 < tuned i ∧ 0 ≤ ratio i ∧ ratio i ≤ 1 ∧
    slope ≤ ratio i ^ (tuned i - 1) * (1 - ratio i) ∧
    ratio i ^ tuned i * (1 - ratio i) ≤ slope := by
  fin_cases i <;> decide +kernel

theorem per_round (t : Limits) (i : Fin 4) :
    raw tuned i + slope * tuned i ≤ raw t i + slope * t i := by
  obtain ⟨h,lo,hi,l,r⟩ := marginal i
  have eq := Nat.sub_add_cancel h
  have v := convex _ _ _ lo hi l (by rwa [eq]) (t i)
  rw [eq] at v
  exact v

def count (t : Limits) := t 0 + t 1 + t 2 + t 3
def penalty : ℚ := (2^46 + 1) * slope

set_option exponentiation.threshold 600 in
theorem weighted (t : Limits) :
    budget tuned + penalty * count tuned ≤ budget t + penalty * count t := by
  have h := add_le_add (add_le_add (add_le_add (per_round t 0) (per_round t 1))
    (per_round t 2)) (per_round t 3)
  unfold budget price penalty count
  push_cast
  linear_combination (2^46 + 1 : ℚ) * h

theorem gap :
    0 < penalty ∧ 1 / 2^128 < budget tuned + penalty ∧
    1 / 2^68 < budget queries := by
  decide +kernel

theorem optimal (t : Limits) (fit : budget t ≤ 1 / 2^128) :
    count tuned ≤ count t := by
  by_contra! h
  have le : (count t : ℚ) + 1 ≤ count tuned := by exact_mod_cast h
  have less := mul_le_mul_of_nonneg_left le gap.1.le
  linarith only [weighted t,less,fit,gap.2.1]

theorem counts : count queries = 265 ∧ count tuned = 394 := by decide +kernel

end
end FormalProof4FHE.HasteBoots.WhirRoundAllocation
