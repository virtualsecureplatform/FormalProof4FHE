module
public import FormalProof4FHE.TFHE.PBSCellShiftSplit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.CellShift
open Double Triple.Dormant Fiber
open Stride (coarse floor4)
abbrev Index := Fin 2048

def origin (x t : ℤ) : Index := ((-((x-t/2+15)/32):ℤ) : Index)
def choose (j : Index) (b a : ℤ) : Index := j - (((b-a/2)/32:ℤ) : Index)

theorem extract_div (a t : ℤ) (ha : 2 ∣ a) :
    (a+t).tdiv 2 = a/2+t/2 ∨ (a+t).tdiv 2 = a/2+t/2+1 := by
  have hh := Int.tmod_add_tdiv_mul (a+t) 2
  rcases Int.tmod_two_eq (a+t) with h|h|h <;> omega

/-- The real correction uses division toward zero. Even at a negative
half-integer, both the scalar remainder and the carry fit in one bin. -/
theorem two (x b a t w : ℤ) (ha : 2 ∣ a) (h : w ≡ x+b [ZMOD 65536]) :
    ((-nearest (w-(a+t).tdiv 2) 5:ℤ) : Index) = choose (origin x t) b a ∨
      ((-nearest (w-(a+t).tdiv 2) 5:ℤ) : Index) = choose (origin x t-1) b a := by
  have he := extract_div a t ha
  have hc :
      -nearest (w-(a+t).tdiv 2) 5 ≡ -((x-t/2+15)/32)-((b-a/2)/32) [ZMOD 2048] ∨
      -nearest (w-(a+t).tdiv 2) 5 ≡ -((x-t/2+15)/32)-1-((b-a/2)/32) [ZMOD 2048] := by
    norm_num [Int.ModEq,nearest,halfStep] at h ⊢
    omega
  have hm {z y : ℤ} (h : z ≡ y [ZMOD 2048]) : (z : Index) = (y : Index) := by
    apply Fin.ext
    rw [Fin.val_intCast,Fin.val_intCast]
    exact congrArg Int.toNat h
  unfold choose origin
  rcases hc with h|h
  · left
    rw [hm h,Int.cast_sub]
  right
  rw [hm h,Int.cast_sub,Int.cast_sub,Int.cast_one]

variable (s : Setup stock)

def bias (body : ℤ) (v : Vector) : ℤ :=
  body - (changeAt s (floor4 v) none).val

def initial (body : ℤ) (v : Vector) := origin (bias s body v) (tail v)
def index (j : Index) (v : Vector) : Index :=
  choose j (changeAt s (floor4 v) none).val (adjustment v)

theorem dot (v u : Vector) :
    changeAt s (floor4 (floor4 v+u)) none =
      changeAt s (floor4 v) none + 4*changeAt s (coarse u) none := by
  rw [split_mask]
  simp only [changeAt,Pi.add_apply,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  apply congrArg (_ + ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_left_comm _ _ _
end Circuit.CellShift
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
