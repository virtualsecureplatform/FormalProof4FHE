module
public import FormalProof4FHE.TFHE.PBSPriorityMenu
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

/-- The two bits dropped by a stride-four translation stay fixed. -/
def remainder (v : Vector) (i : RoundIdx) : ℤ := (v i).val % 4

def adjustment (v : Vector) : ℤ := ∑ i, roundingError (lift (floor4 v) i) 5
def tail (v : Vector) : ℤ := ∑ i, remainder v i

theorem split_mask (v u : Vector) :
    floor4 (floor4 v + u) = floor4 v + floor4 u := by
  funext i
  apply Fin.ext
  have hv : (v i).val < 65536 := (v i).isLt
  have hu : (u i).val < 65536 := (u i).isLt
  simp only [Pi.add_apply,floor4,coarse,Fin.val_add,Fin.val_mul,Fin.val_natCast,
    show (4:Z).val = 4 from rfl]
  omega

theorem split_residue (v u : Vector) (i : RoundIdx) :
    roundingError (lift (v+floor4 u) i) 5 =
      roundingError (lift (floor4 (floor4 v+u)) i) 5 + remainder v i := by
  rw [split_mask]
  have hv : (v i).val < 65536 := (v i).isLt
  have hu : (u i).val < 65536 := (u i).isLt
  simp only [roundingError,lift,Pi.add_apply,floor4,coarse,Fin.val_add,Fin.val_mul,
    Fin.val_natCast,show (4:Z).val = 4 from rfl,remainder]
  norm_num [halfStep]
  omega

theorem correction (a : AddressData stock) (v u : Vector)
    (h : a.mask = lift (v+floor4 u)) :
    a.correction = adjustment (floor4 v+u) + tail v := by
  unfold AddressData.correction adjustment tail
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [AddressData.res,h]
  exact split_residue v u i

theorem even (v : Vector) : 2 ∣ adjustment v := by
  refine Finset.dvd_sum fun i _ => ?_
  have hv : (v i).val < 65536 := (v i).isLt
  simp only [roundingError,lift,floor4,coarse,Fin.val_mul,Fin.val_natCast,
    show (4:Z).val = 4 from rfl]
  norm_num [halfStep]
  omega
end Circuit.CellShift
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
