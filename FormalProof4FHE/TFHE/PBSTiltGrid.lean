module
public import FormalProof4FHE.TFHE.PBSFineStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

def cell (d x : ℤ) : Equiv.Perm Cell :=
  Equiv.addLeft (((x - (d+1) + 8192) / 8 : ℤ) : Cell)

def tilt (k : Cell) : ℝ := 27 * ((k.val:ℝ) - 1024) / 2097152

def upper (d w x : ℤ) (y : Cell) : ℝ :=
  if w = 0 then 0 else (27/64)*((8+2*(d:ℝ))/262144) + tilt (cell d (w*x) y)

theorem cell_mod (d x : ℤ) (y : Cell) :
    ((cell d x y).val:ℤ) = ((x - (d+1) + 8192) / 8 + y.val) % 2048 := by
  change ((((((x - (d+1) + 8192) / 8 : ℤ) : Cell) + y).val : ℕ) : ℤ) = _
  rw [Fin.val_add, Fin.val_intCast, Int.natCast_emod, Int.natCast_add,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  norm_num [Int.add_emod]

theorem sawtooth (d w x v δ : ℤ) (hw : |w| ≤ 1) (hn : w ≠ 0) (hδ : |δ| ≤ d)
    (y : Cell) (hv : v ≡ x + 8 * (w * y.val) + δ [ZMOD 2^32]) :
    w * roundingError v 14 ≤ 8 * (cell d (w*x) y).val - 8192 + (8+2*d:ℤ) := by
  rw [cell_mod]
  rw [abs_le] at hw hδ
  rcases (show w = 1 ∨ w = -1 by omega) with rfl|rfl <;>
    norm_num [roundingError, halfStep, Int.ModEq] at hv ⊢ <;> omega

theorem upper_le (d w x v δ : ℤ) (hw : |w| ≤ 1) (hδ : |δ| ≤ d)
    (y : Cell) (hv : v ≡ x + 8 * (w * y.val) + δ [ZMOD 2^32]) :
    (27/64)*((w:ℝ) * roundingError v 14 / 262144) ≤ upper d w x y := by
  unfold upper
  split
  · subst w; norm_num
  next hn =>
    have h := (Int.cast_le (R := ℝ)).mpr (sawtooth d w x v δ hw hn hδ y hv)
    push_cast at h
    unfold tilt
    linarith


end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
