module
public import FormalProof4FHE.TFHE.PBSCascadeRatio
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

/-- The multiplicative reduction in the list size when the
realized height exceeds k, stopped at a deterministic ceiling. -/
def shrink (k h : ℕ) : ℝ := (2/3)^(min h 2662-k)

def factor (os : List Op) (w : Sample) :=
  flag (Signed.clear t s input w os) * shrink k (height (prior s t input w os))

theorem factor_nn (os : List Op) (w : Sample) : 0 ≤ factor k s t input os w :=
  mul_nonneg (flag_nonneg _) (by unfold shrink;positivity)

theorem split (hk : k < 2662) (h : ℕ) :
    shrink k h = (1/3) * flag (h ≤ k) + (2/3) * shrink (k+1) h := by
  unfold shrink
  by_cases hh : h ≤ k
  · rw [flag_true hh,Nat.sub_eq_zero_of_le (by omega),Nat.sub_eq_zero_of_le (by omega)]
    norm_num
  rw [flag_false hh,show min h 2662-k = min h 2662-(k+1)+1 by omega,pow_succ]
  ring

theorem step (hk : k < 2662) (os : List Op) (w : Sample) :
    factor k s t input os w = (1/3)*flag (low k s t input os w) +
      (2/3)*factor (k+1) s t input os w := by
  unfold factor low
  rw [split k hk]
  by_cases h : Signed.clear t s input w os
  · rw [flag_true h,and_iff_right h,one_mul,one_mul]
  rw [flag_false h,flag_false (show ¬(Signed.clear t s input w os ∧ height (prior s t input w os) ≤ k) from fun hu => h hu.1)]
  ring

set_option exponentiation.threshold 8192

theorem start : 1 ≤ expense (Bundle.price 2662) := by
  norm_num [expense,Bundle.price,Bundle.discount,Priority.width]

theorem increase (hk : k < 2662) :
    expense (Bundle.price (k+1)) = (4/3)*expense (Bundle.price k) := by
  unfold expense Bundle.price Priority.width
  rw [show 2758-k = 2758-(k+1)+1 by omega,pow_succ]
  ring

theorem span (h m : ℕ) (hk : k ≤ 2662) (hh : k ≤ h) :
    spanSize (min h 2662) m = shrink k h * spanSize k m := by
  have hc : (2/3:ℝ)^(min h 2662-k) * (3/2)^(min h 2662-k) = 1 := by
    rw [←mul_pow,show (2:ℝ)/3*(3/2)=1 by norm_num,one_pow]
  unfold spanSize shrink
  rw [show 2758-k = (min h 2662-k)+(2758-min h 2662) by omega,pow_add]
  calc
    _ = 1 * ((2:ℝ)^m * (3/2)^(2758-min h 2662)) := (one_mul _).symm
    _ = _ := by rw [←hc];ring
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
