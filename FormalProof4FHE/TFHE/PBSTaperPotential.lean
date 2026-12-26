module
public import FormalProof4FHE.TFHE.PBSTaperCapital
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

def potential (b : ℝ) (w : Sample) :=
  if Signed.clear t s input w os then cap k b (height (prior s t input w os)) else 1

include hb hu in
theorem upper :
    potential k s t input os b w ≤ 1 := by
  unfold potential
  split
  · exact cap_le _ hb hu _
  exact le_rfl

include hu in
theorem lower :
    flag (¬ Signed.clear t s input w os) ≤ potential k s t input os b w := by
  by_cases h : Signed.clear t s input w os
  · rw [potential,ite_eq_left h,flag_false (not_not.mpr h)]
    exact cap_nn _ hu _
  rw [potential,ite_eq_right h,flag_true h]

include hb in
theorem initial (hk : k < 2662) :
    potential k s t input os b w ≤
      flag (¬ Signed.clear t s input w os) + startCost k s t input os w + rest k := by
  have hr : 0 ≤ startCost k s t input os w := mul_nonneg (flag_nonneg _) (pos _ _)
  by_cases h : Signed.clear t s input w os
  · rw [potential,ite_eq_left h,flag_false (not_not.mpr h),zero_add]
    by_cases he : height (prior s t input w os) ≤ 2662
    · rw [startCost,flag_true (show Cascade.low 2662 s t input os w from ⟨h,he⟩),one_mul]
      exact (early k hb he).trans (le_add_of_nonneg_right (rest_nn _))
    refine le_trans ?_ (le_add_of_nonneg_left hr)
    rw [cap,ite_eq_right (by omega),rest,shrink,shrink,min_self,min_eq_right (by omega)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hb]) (by positivity)
  rw [potential,ite_eq_right h,flag_true h]
  exact (le_add_of_nonneg_right hr).trans (le_add_of_nonneg_right (rest_nn _))
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
