module
public import FormalProof4FHE.HasteBoots.NativeFields
public import FormalProof4FHE.HasteBoots.NativeUsizeMessage
@[expose] public section

/-! Gold canonical decomposition's literal characteristic division loop.
The native radix/length/repetition guards determine the digit count. The
bound is proved for the loop; no analysis fuel caps its result. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPbsDigits
open NativeUsizeMessage (Usize)
open NativeFields (goldilocksModulus)

abbrev Bits := Fin (2^32)

def radix (bits : Bits) : ℕ := 2^bits.val

def Conditions (bits : Bits) (length repetitions : Usize) : Prop :=
  bits.val ≠ 0 ∧ bits.val < 64 ∧ length.val ≠ 0 ∧ repetitions.val ≠ 0 ∧
    radix bits < goldilocksModulus ∧ length.val+2*radix bits-1 < goldilocksModulus ∧ 2*radix bits < 2^64

instance (bits : Bits) (length repetitions : Usize) : Decidable (Conditions bits length repetitions) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def loop (base : ℕ) (large : 2 ≤ base) : ℕ → ℕ
  | 0 => 0
  | x+1 => loop base large ((x+1)/base)+1
termination_by x => x
decreasing_by exact Nat.div_lt_self (Nat.succ_pos _) (by omega)

theorem loop_positive (base : ℕ) (large : 2 ≤ base) (x : ℕ) (positive : x ≠ 0) : 0 < loop base large x := by
  cases x with
  | zero => contradiction
  | succ x => rw [loop]; omega

theorem loop_bound (base : ℕ) (large : 2 ≤ base) (fuel x : ℕ) (small : x < base^fuel) :
    loop base large x ≤ fuel := by
  induction fuel generalizing x with
  | zero =>
      have zero : x = 0 := by simpa only [pow_zero,Nat.lt_one_iff] using small
      subst x
      rw [loop]
  | succ fuel ih =>
      cases x with
      | zero => rw [loop]; omega
      | succ x =>
          have positive : 0 < base := by omega
          have reduced : (x+1)/base < base^fuel :=
            (Nat.div_lt_iff_lt_mul positive).mpr (by simpa only [pow_succ] using small)
          rw [loop]
          exact Nat.add_le_add_right (ih _ reduced) 1

theorem radix_large (bits : Bits) (positive : bits.val ≠ 0) : 2 ≤ radix bits := by
  change 2^1 ≤ 2^bits.val
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem gold_bound (bits : Bits) (positive : bits.val ≠ 0) :
    loop (radix bits) (radix_large bits positive) (goldilocksModulus-1) ≤ 64 := by
  apply loop_bound
  exact (by decide : goldilocksModulus-1 < 2^64).trans_le
    (Nat.pow_le_pow_left (radix_large bits positive) 64)

def count (bits : Bits) (length repetitions : Usize) : Option Usize :=
  if valid : Conditions bits length repetitions then
    some ⟨loop (radix bits) (radix_large bits valid.1) (goldilocksModulus-1),
      (gold_bound bits valid.1).trans_lt (by decide : 64 < 2^64)⟩
  else none

theorem count_spec (bits : Bits) (length repetitions digits : Usize) (computed : count bits length repetitions = some digits) :
    ∃ valid : Conditions bits length repetitions,
      digits.val = loop (radix bits) (radix_large bits valid.1) (goldilocksModulus-1) ∧ 0 < digits.val ∧ digits.val ≤ 64 := by
  unfold count at computed
  split at computed
  · rename_i valid
    have same := Option.some.inj computed
    subst digits
    exact ⟨valid,rfl,loop_positive _ _ _ (by decide),gold_bound bits valid.1⟩
  · contradiction

end FormalProof4FHE.HasteBoots.NativeGoldPbsDigits
