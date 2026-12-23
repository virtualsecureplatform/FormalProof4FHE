module
public import FormalProof4FHE.TFHE.PBSTranscriptBox
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ColumnLaw
open Double Triple.Dormant Transcript
open Response (column)
variable (s : Setup stock) (x : Errors stock) (c : Cipher) (i : RoundIdx)

/-- The full switch tape is exactly a product of columns. -/
def columns : SwitchMasks ≃ (RoundIdx → Direction) where
  toFun := column
  invFun w := fun j r l k => w k j r l
  left_inv _ := rfl
  right_inv _ := rfl

theorem affine (W : SwitchMasks) :
    mask s x c W i = mask s x c 0 i + coeff c (column W i) := by
  let f := fun U => mask s x c U i - coeff c (column U i)
  have hf (U d v) : f (U + move d v) = f U := by
    have hc : column (U + move d v) i = adjust (column U i) d (v i) := by
      funext j r l
      change column U i j r l + d j r l * v i = column U i j r l + v i * d j r l
      rw [mul_comm]
    have he : mask s x c (U+move d v) i = mask s x c U i + coeff c d * v i :=
      delta s x c U d v (some i)
    unfold f
    rw [he,hc,linear,mul_comm (v i),add_sub_add_right_eq_sub]
  have h0 : coeff c (column 0 i) = 0 := by
    unfold coeff
    refine neg_eq_zero.mpr (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_)
    dsimp only
    split <;> exact mul_zero (M₀ := Z) _
  have h := Response.invariant f hf W
  unfold f at h
  rwa [h0,sub_zero,sub_eq_iff_eq_add] at h
end Circuit.ColumnLaw
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
