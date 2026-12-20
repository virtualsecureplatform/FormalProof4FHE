module
public import FormalProof4FHE.TFHE.PBSMosaicLift
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mosaic
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 20000

open Coincide (entry twice)
theorem copied (x y : Stored) (z : Vector) (i : Index) (hi : i.val < 630)
    (h : near 4351 (2 * ((nearest (twice x (some i)).toNat 16:Z) -
      (nearest (twice y (some i)).toNat 16:Z)) - z ⟨i.val,hi⟩)) :
    small (radius i) (scale i * (x false - y false) (-i) + center z i) := by
  have hh := (narrow _ _ _ h).of_eq
    ((((entry x i).sub (entry y i)).mul_left 2).sub_right _).symm le_rfl
  rw [radius,scale,center,ite_eq_left hi,ite_eq_left hi,dite_eq_left hi,Pi.sub_apply]
  by_cases hz : i.val = 0
  · have hi0 : i = 0 := Fin.ext hz
    subst i
    simp only [neg_zero,extractMask,Fin.val_zero,dite_true,ite_true] at hh ⊢
    refine hh.neg.of_eq ?_ le_rfl
    apply congrArg (fun w : ℤ => w % 2^32)
    ring
  rw [extractMask,dite_eq_right hz,extractMask,dite_eq_right hz] at hh
  rw [reversed i hz,ite_eq_right hz]
  refine hh.of_eq ?_ le_rfl
  apply congrArg (fun w : ℤ => w % 2^32)
  ring

theorem switched_word (x y : Stored) (z : Vector) (i : Index) (hi : ¬i.val < 630)
    (h : Signed.marks (twice x) = Signed.marks (twice y)) :
    small (radius i) (scale i * (x false - y false) (-i) + center z i) := by
  let l : Suffix := ⟨i.val-630,by change _ < 394;omega⟩
  have he : rear l = i := by
    apply Fin.ext
    change 630 + (i.val-630) = i.val
    omega
  have hh := Signed.same_word _ _ h l
  unfold Five.word at hh
  rw [he] at hh
  have ht := hh.of_eq ((entry x i).sub (entry y i)).symm le_rfl
  have hz : i.val ≠ 0 := by omega
  rw [extractMask,dite_eq_right hz,extractMask,dite_eq_right hz] at ht
  rw [radius,scale,center,ite_eq_right hi,ite_eq_right hi,dite_eq_right hi,
    Pi.sub_apply,reversed i hz]
  refine ht.of_eq ?_ le_rfl
  apply congrArg (fun w : ℤ => w % 2^32)
  ring
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
