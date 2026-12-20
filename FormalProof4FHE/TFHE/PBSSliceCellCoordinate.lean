module
public import FormalProof4FHE.TFHE.PBSSliceCellMove
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.SliceCell
open Double Triple.Dormant
variable (s : Setup stock) (p : Z) (u : Vector) (i : RoundIdx)
  (b : Bin) (r : Low)

/-- Vary only one entry of the mask. All ring rows and other words
can be fixed arbitrarily. -/
def replace (u : Vector) (i : RoundIdx) (w : Z) := Function.update u i w

def base :=
  (p.val : ℤ) + (∑ j ∈ Finset.univ.erase i, selector (s.key j) * Seam.center u j) +
    selector (s.key i) * (32*(b.val:ℤ)-16)

def rest :=
  (∑ j ∈ Finset.univ.erase i, roundingError (u j).val 5) - 16

theorem body :
    ((p + changeAt s (replace u i (word b r)) none).val : ℤ) ≡
    base s p u i b + selector (s.key i) * r.val [ZMOD 65536] := by
  let v := replace u i (word b r)
  have hw : ((p + changeAt s v none).val : ℤ) ≡
      (p.val:ℤ) + Seam.phase s v [ZMOD 65536] := by
    refine Int.ModEq.trans ?_ ((Seam.congruent s v).symm.add_left (p.val:ℤ))
    apply CellShift.cast
    rw [Int.cast_add,Polar.dot_cast]
    simp only [Int.cast_natCast,Fin.cast_val_eq_self]
  have he (j) (hj : j ∈ Finset.univ.erase i) : Seam.center v j = Seam.center u j := by
    simp only [Seam.center,v,replace,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [Seam.phase,← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hw
  rw [Finset.sum_congr rfl fun j hj => congrArg (selector (s.key j) * ·) (he j hj),
    show Seam.center v i = 32*b.val-16+(r.val:ℤ) from by
      simp only [Seam.center,v,replace,Function.update_self]
      exact centered b r] at hw
  unfold base
  convert hw using 1
  ring

theorem correction :
    Polar.residue (replace u i (word b r)) = rest u i + (r.val:ℤ) := by
  rw [Polar.residue,←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have he (j) (hj : j ∈ Finset.univ.erase i) :
      lift (replace u i (word b r)) j = ((u j).val:ℤ) := by
    simp only [lift,replace,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [Finset.sum_congr rfl fun j hj => congrArg (fun x => roundingError x 5) (he j hj)]
  simp only [lift,replace,Function.update_self,residual,rest]
  ring
end Circuit.SliceCell
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
