module
public import FormalProof4FHE.TFHE.PBSTaperContinue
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
open Cascade (shrink)
variable {b : ℝ} (hb : 0 < b) (hu : b ≤ 1)
open scoped Classical
open Signed (nudge shiftPerm)
variable (os : List Op) (p o : Op) (w : Sample)
local notation "N" => (p::os)
local notation "M" => (os.length+1)
variable (us ys : List Op)

def later (us ys : List Op) (w : Sample) :=
  Signed.clear t s input w us ∧ ¬Signed.clear t s input w (ys++us)

theorem suffix (h : Signed.clear t s input w (ys++us)) : Signed.clear t s input w us := by
  induction ys with
  | nil => exact h
  | cons o ys ih => exact ih h.2

theorem indicator : flag (later s t input us ys w) =
    flag (¬ Signed.clear t s input w (ys++us)) - flag (¬ Signed.clear t s input w us) := by
  by_cases h : Signed.clear t s input w us
  · rw [later,and_iff_right h,flag_false (not_not.mpr h),sub_zero]
  have he : ¬Signed.clear t s input w (ys++us) := fun hc => h (suffix _ _ _ _ _ _ hc)
  rw [later,flag_true h,flag_true he,flag_false (fun hx => h hx.1),sub_self]

def price (a k l m : ℕ) := bill a k l + tailCost k m 1

theorem price_nn {l m : ℕ} (hl : 2662+a+2 ≤ l) : 0 ≤ price a k l m :=
  add_nonneg (add_nonneg (div_nonneg (mul_nonneg (sq_nonneg _)
    (expense_nonneg (Bundle.price_pos _).le)) (amount_pos a hl).le) (rest_nn _))
      (tail_nn _ zero_lt_one _)

theorem fixed (ha : 1 ≤ a) (hk : k < 2662) (hl : 2662+a+2 ≤ us.length)
    (hs : route a (ys++us)) :
    (𝔼 R, 𝔼 W, flag (later s t input us ys (R,W,r))) ≤ price a k us.length (ys++us).length := by
  simp only [indicator,Finset.expect_sub_distrib]
  rw [sub_le_iff_le_add,price,add_comm (bill _ _ _ + _),←add_assoc]
  refine le_trans ?_ (follow a k s t input r zero_lt_one le_rfl us ys ha hk hl hs)
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
    lower _ _ _ _ le_rfl _ _
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
