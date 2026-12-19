module
public import FormalProof4FHE.TFHE.PBSCompensatedEnergy
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
variable (a : AddressData stock) (j : RoundIdx) (lut : LUT)

theorem start_diff (b : Bool) (l : Index) :
    (difference a j (firstAcc lut a) b l) % 67108864 = 0 := by
  have h (i : Index) : firstAcc lut a b i % 67108864 = 0 := by
    cases b <;> simp only [firstAcc,store,Words.shift,Words.extend,sign,table,
      Bool.false_eq_true,ite_false,ite_true,encodeWord] <;> split_ifs <;> norm_num
  rw [diff_eq,shiftDiff_apply,Pi.sub_apply,rot_apply,value]
  have hl := h (position ((l.val:ℤ) - angle a j))
  have hr := h l
  norm_num [sign]
  split <;> omega

theorem start_digit (b : Bool) (l : Index) (r : Fin 3) (hr : r ≠ 2) :
    signedDigit 6 3 (difference a j (firstAcc lut a) b l) r = 0 := by
  have h := start_diff a j lut b l
  generalize difference a j (firstAcc lut a) b l = z at *
  have he : r.val = 0 ∨ r.val = 1 := by omega
  unfold signedDigit
  rcases he with h₀|h₀ <;>
    norm_num [h₀,Tail.digit,Tail.offset,halfStep] <;> omega

theorem start_row (b : Bool) :
    (∑ r : Fin 3, row r (difference a j (firstAcc lut a) b)) ≤ 1048576 := by
  rw [Finset.sum_eq_single 2]
  · linarith only [Aggregate.row_max 2 (difference a j (firstAcc lut a) b)]
  · exact fun r _ hr => by simp [row,start_digit _ _ _ _ _ r hr]
  simp

theorem start : surplus a j (firstAcc lut a) ≤ 0 := by
  unfold surplus digitSize size centerEnergy
  rw [Fintype.sum_prod_type]
  refine sub_nonpos.mpr ?_
  change (∑ b : Bool, ∑ r : Fin 3, row r (difference a j (firstAcc lut a) b)) ≤ _
  refine (Finset.sum_le_sum (s := Finset.univ) (fun b _ => start_row a j lut b)).trans ?_
  norm_num
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
