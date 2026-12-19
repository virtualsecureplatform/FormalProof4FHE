module
public import FormalProof4FHE.TFHE.PBSAddressMoment
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
/-- After subtracting the half-unit bias, the centered numerator is
odd and ranges from -31 to 31. The multiplier incorporates the tilt. -/
def scaled (b : Bool) (j : Fin 32) : ℤ :=
  5 * (2*z b j - 1 + 2*(selector b).natAbs)

def upper (b : Bool) (j : Fin 32) : ℤ :=
  let a := scaled b j
  18*512^4 + 18*512^3*a + 9*512^2*a^2 + 3*512*a^3 + a^4

theorem exp4 {x : ℝ} (h : |x| ≤ 1/2) :
    Real.exp x ≤ 1 + x + x^2/2 + x^3/6 + x^4/18 := by
  have ht := (abs_le.mp (Real.exp_bound (h.trans (by norm_num))
    (show (0:ℕ) < 4 by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at ht
  rw [show |x|^4 = x^4 by exact Even.pow_abs (by decide : Even 4) x] at ht
  linarith [sq_nonneg (x^2)]

theorem single_exp (b : Bool) (j : Fin 32) :
    Real.exp ((scaled b j:ℝ)/512) ≤ (upper b j:ℝ)/1236950581248 := by
  have ht := small b j
  have hs : |scaled b j| ≤ 165 := by
    unfold scaled
    rw [abs_le] at ht ⊢
    cases b <;> norm_num [selector] at * <;> omega
  have hr : |(scaled b j:ℝ)| ≤ 165 := by exact_mod_cast hs
  refine (exp4 (x := (scaled b j:ℝ)/512) (by rw [abs_div];norm_num;linarith)).trans_eq ?_
  unfold upper
  push_cast
  ring

def charge : ℝ := 1624 / 100000

theorem single (b : Bool) :
    (𝔼 j, Real.exp ((scaled b j:ℝ)/512)) ≤ Real.exp charge := by
  have h : (∑ j, upper b j) = 40230215208736 := by
    rw [← List.sum_ofFn]
    cases b <;> decide +kernel
  refine (Finset.expect_le_expect fun j _ => single_exp b j).trans ?_
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_div,← Int.cast_sum,
    Fintype.card_fin,h]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ charge by
    unfold charge;norm_num) 3)
  norm_num [charge,Finset.sum_range_succ,Nat.factorial]
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
