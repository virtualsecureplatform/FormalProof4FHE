module
public import FormalProof4FHE.TFHE.PBSTaperCurrent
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
local notation "F" => Priority.rate s t r (Priority.reuse o) (spanSize (k+1) M)
local notation "P" => potential k s t input

def estimate (os : List Op) (b : ℝ) :=
  𝔼 R, 𝔼 W, (P os) b (R,W,r)

def delay (k m : ℕ) (b : ℝ) := 41/(36*b) * expense (spanSize (k+1) m)

include hb hu in
theorem step (hk : k < 2662) (h : readsLast o) :
    estimate k s t input r (o::N) b ≤
      estimate k s t input r N (nextShare b) + delay k M b := by
  have he (R : RingTape) :
      (𝔼 W, (P (o::N)) b (R,W,r)) ≤
        (𝔼 W, (P N) (nextShare b) (R,W,r)) + perStep b (F R) := by
    rw [average_shift (fun u => shiftPerm s t input os p R r (Stride.coarse u)),
      ←Fintype.expect_const (ι:=SwitchMasks) (perStep b (F R)),←Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun W _ => current k s t input r R hb hu os p o hk h W
  refine (Finset.expect_le_expect fun R _ => he R).trans ?_
  simp only [Finset.expect_add_distrib,perStep,← Finset.mul_expect]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Priority.mean_rate _ _ _ _ (by unfold spanSize;positivity)) (by positivity))

def tailCost (k m : ℕ) (b : ℝ) := (1189/(306*b)) * expense (spanSize (k+1) (m-1))

include hb in
theorem tail_nn (m : ℕ) : 0 ≤ tailCost k m b :=
  mul_nonneg (by positivity) (expense_nonneg (by unfold spanSize;positivity))

include hb in
theorem combine (m : ℕ) (hm : 1 ≤ m) :
    tailCost k m (nextShare b) + delay k m b = tailCost k (m+1) b := by
  unfold tailCost delay nextShare expense spanSize
  rw [Nat.add_sub_cancel,show 2^m = (2:ℝ)^(m-1)*2 by
    rw [←pow_succ,Nat.sub_add_cancel hm]]
  field_simp
  ring
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
