module
public import FormalProof4FHE.TFHE.PBSTwoStepFrozen
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.TwoStep
open Double Triple.Dormant Fiber Minor
set_option exponentiation.threshold 20000
open Merge (Key Frame follow advanceState)
open Stride (floor4 coarse)
variable (t : Twiddles) (k : Secret) (r : RowWords)
variable (R : RingTape) (x y : Cipher) (W : SwitchMasks)
local notation "S" => secret k

def equalAngles (V : SwitchMasks) := meet S r R (children t k r R x y V) V

theorem distinct_bill :
    (𝔼 V, flag (rankTwo x y ∧ equalAngles t k r R x y V)) ≤
      1/2^6930 + 1/2^6300 * (𝔼 V, flag (rankTwo x y ∧ stuck t k r R x y V)) +
        (𝔼 V, flag (rankTwo x y ∧ rigid t k r R x y V)) := by
  by_cases h : rankTwo x y
  · simp only [h,true_and]
    exact Minor.bill S r R x y (fixed_pair t k r R x y)
  simp only [h,false_and,flag_false not_false,Fintype.expect_const]
  norm_num

variable (X Y : RingTape → Cipher)

/-- A two-step angle collision bound for *all* pairs of earlier nonproportional
active requests. Their choice can depend on the entire common ring tape.
This bounds a joint event, with no division by the probability of rank two. -/
theorem distinct :
    (𝔼 A, 𝔼 V, flag (rankTwo (X A) (Y A) ∧ equalAngles t k r A (X A) (Y A) V)) ≤
      1/2^6897 := by
  refine le_trans (Finset.expect_le_expect fun A _ => distinct_bill t k r A (X A) (Y A)) ?_
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Fintype.expect_const,←Finset.mul_expect]
  exact (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (stuck_bound t k r X Y) (by positivity)))
    (rank_two t k r X Y)).trans (by norm_num)

theorem collision (a b : Frame)
    (h : advanceState t (k,R,W,r) (advanceState t (k,R,W,r) a) =
      advanceState t (k,R,W,r) (advanceState t (k,R,W,r) b)) :
    equalAngles t k r R (follow t a k R r) (follow t b k R r) W :=
  congrArg Prod.snd h
end Circuit.TwoStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
