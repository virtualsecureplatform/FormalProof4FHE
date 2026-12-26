module
public import FormalProof4FHE.TFHE.PBSTiltProcess
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy
namespace BodyGrid

def cell (d x : ℤ) : Equiv.Perm (Fin 64) :=
  Equiv.addLeft (((x - (d+1) + 8192) / 256 : ℤ) : Fin 64)

def tilt (k : Fin 64) : ℝ := 837 * ((k.val:ℝ) - 32) / 65536

def upper (d w x : ℤ) (y : Fin 64) : ℝ :=
  if w = 0 then 0 else 214272*((256+2*(d:ℝ))/2^32) + tilt (cell d (w*x) y)

theorem cell_mod (d x : ℤ) (y : Fin 64) :
    ((cell d x y).val:ℤ) = ((x - (d+1) + 8192) / 256 + y.val) % 64 := by
  change ((((((x - (d+1) + 8192) / 256 : ℤ) : Fin 64) + y).val : ℕ) : ℤ) = _
  rw [Fin.val_add, Fin.val_intCast, Int.natCast_emod, Int.natCast_add,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  norm_num [Int.add_emod]

theorem sawtooth (d w x v δ : ℤ) (hw : |w| ≤ 1) (hn : w ≠ 0) (hδ : |δ| ≤ d)
    (y : Fin 64) (hv : v ≡ x + 256 * (w * y.val) + δ [ZMOD 2^32]) :
    w * roundingError v 14 ≤ 256 * (cell d (w*x) y).val - 8192 + (256+2*d:ℤ) := by
  rw [cell_mod]
  rw [abs_le] at hw hδ
  rcases (show w = 1 ∨ w = -1 by omega) with rfl|rfl <;>
    norm_num [roundingError, halfStep, Int.ModEq] at hv ⊢ <;> omega

theorem upper_le (d w x v δ : ℤ) (hw : |w| ≤ 1) (hδ : |δ| ≤ d)
    (y : Fin 64) (hv : v ≡ x + 256 * (w * y.val) + δ [ZMOD 2^32]) :
    214272*((w:ℝ) * roundingError v 14 / 2^32) ≤ upper d w x y := by
  unfold upper
  split
  · subst w; norm_num
  next hn =>
    have h := (Int.cast_le (R := ℝ)).mpr (sawtooth d w x v δ hw hn hδ y hv)
    push_cast at h
    unfold tilt
    linarith


end BodyGrid

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
