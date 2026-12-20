module
public import FormalProof4FHE.TFHE.PBSParallelLoss
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parallel
open Double Triple.Dormant Fiber Minor TwoStep
set_option exponentiation.threshold 20000
open Merge (Key Frame follow advanceState representative)
open Stride (floor4 coarse)
variable (t : Twiddles) (k : Secret) (r : RowWords)
variable (R : RingTape) (x y : Cipher) (W : SwitchMasks)
local notation "S" => secret k
open Basin (Bins price)
variable (a b : Frame)

local notation "X" => follow t a k R r
local notation "Y" => follow t b k R r

def tied (a b : Frame) (V : SwitchMasks) :=
  retained t k r R a ∧ retained t k r R b ∧
    multiple (follow t a k R r) (follow t b k R r) ∧
    equalAngles t k r R (follow t a k R r) (follow t b k R r) V

theorem tie :
    (𝔼 V, flag (tied t k r R a b V)) ≤
      1/2^6930 + 1/2^6300 * flag (multiple X Y) +
        ((𝔼 V, flag (occurs t k r a b R V)) + 𝔼 V, flag (occurs t k r b a R V)) := by
  by_cases h : retained t k r R a ∧ retained t k r R b ∧ multiple X Y
  · obtain ⟨ha,hb,hp⟩ := h
    simp only [tied,ha,hb,hp,true_and,flag_true trivial,mul_one]
    refine le_trans (Minor.bill S r R X Y (fixed_pair t k r R X Y)) ?_
    apply add_le_add
    · apply add_le_add le_rfl
      refine mul_le_of_le_one_right (by positivity) (Finset.expect_le Finset.univ_nonempty ?_)
      intro V _
      unfold flag
      split <;> norm_num
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun V _ =>
      flag_union fun hr => either t k r R V a b ha hb hp hr
  have hn (V) : ¬tied t k r R a b V := fun he => h ⟨he.1,he.2.1,he.2.2.1⟩
  rw [show (𝔼 V, flag (tied t k r R a b V)) = 0 by simp only [hn,flag_false not_false,
    Fintype.expect_const]]
  exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (flag_nonneg _)))
    (add_nonneg (Finset.expect_nonneg fun _ _ => flag_nonneg _)
      (Finset.expect_nonneg fun _ _ => flag_nonneg _))

theorem across :
    (𝔼 a, 𝔼 b, 𝔼 A, 𝔼 V, flag (tied t k r A a b V)) ≤ 1/2^6900 := by
  refine le_trans (Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun j _ =>
    Finset.expect_le_expect fun A _ => tie t k r A i j) ?_
  simp only [Finset.expect_add_distrib,Fintype.expect_const,←Finset.mul_expect]
  have ho := order_mean t k r
  have hr := order_mean t k r
  rw [Finset.expect_comm] at hr
  have hp := Finset.expect_le Finset.univ_nonempty fun b _ => parity t k r b
  rw [Finset.expect_comm] at hp
  exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity)))
    (add_le_add ho hr)).trans (by norm_num)
end Circuit.Parallel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
