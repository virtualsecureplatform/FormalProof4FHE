module
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialWire
@[expose] public section

/-! The literal native repeated-squaring monomial power. Raw lazy products
are retained, including the final base square. Its field meaning follows
from the actual loop, without a supplied exponentiation certificate. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldMonomialPower
open NativeFieldRepresentation (GoldWord goldValue)
open NativeGoldArithmetic (mul)

def run (base : GoldWord) (exponent : ℕ) (result : GoldWord) : GoldWord :=
  match exponent with
  | 0 => result
  | exponent+1 => run (mul base base) ((exponent+1)/2)
      (if (exponent+1)%2 ≠ 0 then mul result base else result)
termination_by exponent
decreasing_by exact Nat.div_lt_self (by omega) (by decide)
def power (base : GoldWord) (exponent : ℕ) : GoldWord := run base exponent 1

theorem run_value (base : GoldWord) (exponent : ℕ) (result : GoldWord) :
    goldValue (run base exponent result) = goldValue result*goldValue base^exponent := by
  induction exponent using Nat.strong_induction_on generalizing base result with
  | ind exponent ih =>
      cases exponent with
      | zero => simp only [run,pow_zero,mul_one]
      | succ exponent =>
          rw [run,ih _ (Nat.div_lt_self (by omega) (by decide)),NativeGoldArithmetic.mul_value]
          have divide : goldValue base^(exponent+1) =
              goldValue base^((exponent+1)%2)*(goldValue base*goldValue base)^((exponent+1)/2) := by
            conv_lhs => rw [← Nat.mod_add_div (exponent+1) 2]
            rw [pow_add,pow_mul,pow_two]
          by_cases odd : (exponent+1)%2 ≠ 0
          · have bit : (exponent+1)%2 = 1 := by omega
            rw [ite_eq_left odd,NativeGoldArithmetic.mul_value,divide,bit,pow_one,mul_assoc]
          · have bit : (exponent+1)%2 = 0 := not_not.mp odd
            rw [ite_eq_right odd,divide,bit,pow_zero,one_mul]
theorem power_value (base : GoldWord) (exponent : ℕ) : goldValue (power base exponent) = goldValue base^exponent := by
  rw [power,run_value]
  simp only [NativeFieldRepresentation.goldValue,Fin.val_one,Nat.cast_one,one_mul]

end FormalProof4FHE.HasteBoots.NativeGoldMonomialPower
