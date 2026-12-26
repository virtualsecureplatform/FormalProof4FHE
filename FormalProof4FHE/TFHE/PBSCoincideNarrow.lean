module
public import FormalProof4FHE.TFHE.PBSCoincideRewind
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Coincide
open Triple.Dormant Double Fiber
theorem narrow (x y : ℤ) (a b : Z)
    (h : a-b = (nearest x 16:Z) - (nearest y 16:Z))
    (ha : (a.val+16)/32 = (b.val+16)/32) : small 2097152 (x-y) := by
  have he : (((a.val:ℤ)-b.val:ℤ):Z) = ((nearest x 16 - nearest y 16:ℤ):Z) := by
    simp only [Int.cast_sub,Int.cast_natCast,Fin.cast_val_eq_self,h]
  have hm := congrArg Fin.val he
  rw [Fin.val_intCast,Fin.val_intCast] at hm
  let z := (a.val:ℤ)-b.val - (nearest x 16 - nearest y 16)
  have hv : z % 65536 = 0 := by unfold z;omega
  refine ⟨x-y+65536*z,?_,?_⟩
  · unfold z
    norm_num [nearest,halfStep,abs_le]
    omega
  unfold Int.ModEq
  omega

theorem linear (s : Setup stock) (r : RowWords) (W : SwitchMasks) (x y : Cipher)
    (h : Signed.marks x = Signed.marks y) (i : RoundIdx) :
    mask s (keyErrors r) x W i - mask s (keyErrors r) y W i =
      (nearest (x (some (front admissible i))).toNat 16:Z) -
      (nearest (y (some (front admissible i))).toNat 16:Z) := by
  change (addressWords (addr s (keyErrors r) x W) (some i):Z) -
    (addressWords (addr s (keyErrors r) y W) (some i):Z) = _
  rw [unfolded,unfolded]
  have he (l : Suffix) (j : Fin stock.ksRows) :
      ksDigit stock (x (some (rear l))).toNat j = ksDigit stock (y (some (rear l))).toNat j :=
    Signed.same_digit _ _ h l j
  simp only [he,sub_sub_sub_cancel_right,lowInput,
    dite_eq_left (show i.val < copied stock from i.isLt),Setup.input]
  rfl

theorem word (s : Setup stock) (r : RowWords) (W : SwitchMasks) (x y : Cipher)
    (h : Signed.marks x = Signed.marks y)
    (ha : Transport.angles (mask s (keyErrors r) x W) =
      Transport.angles (mask s (keyErrors r) y W)) (i : Index) :
    small 2097152 (((x (some i)).toNat:ℤ) - (y (some i)).toNat) := by
  by_cases hi : i.val < 630
  · let l : RoundIdx := ⟨i.val,hi⟩
    have he : i = front admissible l := Fin.ext rfl
    rw [he]
    exact narrow _ _ _ _ (linear s r W x y h l) (congrArg Fin.val (congrFun ha l))
  let l : Suffix := ⟨i.val-630,by change _ < 394;omega⟩
  have he : i = rear l := by
    apply Fin.ext
    change i.val = 630 + (i.val-630)
    omega
  rw [he]
  exact (Signed.same_word x y h l).of_eq (Int.ModEq.refl _) (by decide)
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
