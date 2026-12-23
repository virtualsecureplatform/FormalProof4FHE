module
public import FormalProof4FHE.TFHE.PBSTaperStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Taper
open Double Triple.Dormant Fiber Priority
open Margin (Quote usage)
open AngleCount (discount)
set_option exponentiation.threshold 10000
variable {n d k l m g a z : ℕ} {b c : ℚ} (Q : Quote d)
variable (bits : Fin (n+1) → Bool) (laws : RowLaws stock) (t : Twiddles)

def beginFee (a k l : ℕ) : ℚ :=
  (((l-k:ℕ)+7:ℚ)^2 * Cascade.small k 1 /
    ((l-2662-a:ℕ) * ((l-2662-a:ℕ) - 1:ℚ))) +
  3/4 * (2/3)^(2662-(k+1))

def lastFee (k m : ℕ) : ℚ :=
  (1189/306) * Priority.stretch (2^(m-1) * (3/2)^(2758-(k+1)))

def constantFee (a k l m : ℕ) (c : ℚ) : ℚ :=
  1/2^896 + (1/2^630 + m * (1/2^79) +
    (c + (1/2^80 + discount * (209/28 * (2^40 * (181/209)^(5516-(l-1))))) +
      (beginFee a k l + lastFee k m)))

def enough (a k l m : ℕ) (c b : ℚ) :=
  decide (1 ≤ a ∧ k < 2662 ∧ 2662+a+2 ≤ l ∧ l ≤ 5517 ∧ constantFee a k l m c ≤ b)

theorem begin_cast (hk : k ≤ l) : (beginFee a k l : ℝ) = bill a k l := by
  rw [beginFee]
  push_cast
  rw [Cascade.small_cast,bill,setupCost,amount,Cascade.reserve,Cascade.duration,Cascade.portion,
    Nat.sub_eq_zero_of_le hk,pow_zero,rest,Cascade.shrink,min_self]
  norm_num

theorem last_cast : (lastFee k m : ℝ) = tailCost k m 1 := by
  unfold lastFee Priority.stretch tailCost expense spanSize
  push_cast
  rw [mul_one]

theorem growth (hg : g ≤ m) : tailCost k g 1 ≤ tailCost k m 1 := by
  unfold tailCost expense spanSize
  gcongr
  norm_num
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
