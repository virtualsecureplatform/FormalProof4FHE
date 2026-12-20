module
public import FormalProof4FHE.TFHE.PBSCascadeMoment
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cascade
open Double Triple.Dormant Fiber Priority
variable (a k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (r : RowWords)
    (R : RingTape)
local notation "C" => fun W => prior s t input (R,W,r)

/-- A geometric upper bound on the relative price of request m+1. -/
def portion (k m : ℕ) : ℝ := (7/8)^(k-m)
def duration (k m : ℕ) : ℝ := (m-k:ℕ) + 7 * portion k m

theorem duration_pos (m : ℕ) : 0 ≤ duration k m := by
  unfold duration portion
  positivity

theorem advance (m : ℕ) : duration k m + portion k m = duration k (m+1) := by
  unfold duration portion
  by_cases h : k ≤ m
  · rw [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (show k ≤ m+1 by omega),
      show m+1-k = m-k+1 by omega,Nat.cast_add,Nat.cast_one]
    ring
  rw [Nat.sub_eq_zero_of_le (show m ≤ k by omega),Nat.sub_eq_zero_of_le
    (show m+1 ≤ k by omega),show k-m = k-(m+1)+1 by omega,pow_succ]
  ring

set_option exponentiation.threshold 8192 in
theorem price (hk : k ≤ 2758) (m : ℕ) :
    expense (Bundle.price (min k m)) ≤ (portion k m)^2 * expense (Bundle.price k) := by
  have hw : (3/4:ℝ)^(2758-min k m) ≤ (portion k m)^2 * (3/4:ℝ)^(2758-k) := by
    rw [show 2758-min k m = k-m+(2758-k) by omega,pow_add,portion,
      ← pow_mul,mul_comm (k-m),pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
  unfold expense Bundle.price Priority.width
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
      (by positivity : (0:ℝ) ≤ 2^5516)) (by unfold Bundle.discount; positivity :
      0 ≤ Bundle.discount)) (by positivity : (0:ℝ) ≤ 867/1000/2^5453)
  exact h.trans_eq (by ring)

theorem total (hk : k ≤ 2758) (os : List Op) :
    (𝔼 R, spent k s t r R os ^ 2) ≤ duration k os.length ^ 2 * expense (Bundle.price k) := by
  induction os with
  | nil =>
    simp only [spent,zero_pow two_ne_zero,Fintype.expect_const]
    exact mul_nonneg (sq_nonneg _) (expense_nonneg (Bundle.price_pos _).le)
  | cons o os ih =>
    simp only [spent,List.length_cons,←advance]
    exact add_moment (duration_pos _ _) (by unfold portion;positivity)
      (expense_nonneg (Bundle.price_pos _).le) ih
      ((mean_rate _ _ _ _ (Bundle.price_pos _).le).trans (price _ hk _))

theorem second (hk : k ≤ 2758) (os : List Op) (hl : route a os) :
    (𝔼 R, 𝔼 W, doubleCount a k (prior s t input (R,W,r) os)) ≤
      duration k os.length ^ 2 * expense (Bundle.price k) :=
  (Finset.expect_le_expect (fun R _ => (moment a k s t input r R os hl).2)).trans (total k s t r hk os)
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
