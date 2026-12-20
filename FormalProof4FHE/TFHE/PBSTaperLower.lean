module
public import FormalProof4FHE.TFHE.PBSTaperMoment
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Taper
open Double Triple.Dormant Fiber Priority
variable (a k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (r : RowWords)
    (R : RingTape)
open Cascade (route stall)
local notation "C" => fun W => prior s t input (R,W,r)
open Cascade (count_nn double_nn doubleCount)
local notation "L" => Cascade.count a 2662
local notation "B" => Cascade.doubleCount a 2662

theorem floor_sum (cs : List Cipher) :
    Real.sqrt (weight k (height cs)) * L cs ≤ score a k cs := by
  induction cs with
  | nil => simp [score,Cascade.count]
  | cons x cs ih =>
    rw [score,Cascade.count]
    refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (decreases k (grow x cs)))
      (add_nonneg (count_nn _ _ cs) (flag_nonneg _))).trans ?_
    rw [mul_add]
    exact add_le_add ih le_rfl

theorem floor_pair (cs : List Cipher) :
    weight k (height cs) * B cs ≤ pairs a k cs := by
  induction cs with
  | nil => simp [pairs,doubleCount,Cascade.count]
  | cons x cs ih =>
    let p := a ≤ cs.length ∧ Priority.ready cs ∧ stall 2662 cs x
    have he : B (x::cs) = B cs + 2*(L cs * flag p) := by
      unfold doubleCount p
      simp only [Cascade.count,flag]
      split <;> ring
    refine (mul_le_mul_of_nonneg_right (decreases k (grow x cs))
      (double_nn _ _ _)).trans ?_
    rw [he,pairs,mul_add]
    refine add_le_add ih (le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (floor_sum a k cs) (add_nn a k cs x))
      (by norm_num : (0:ℝ) ≤ 2)))
    rw [add]
    change weight k (height cs) * (2 * (L cs * flag p)) ≤
      2 * ((Real.sqrt (weight k (height cs)) * L cs) *
        (Real.sqrt (weight k (height cs)) * flag p))
    rw [mul_mul_mul_comm,←sq,Real.sq_sqrt (pos _ _),mul_left_comm]
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
