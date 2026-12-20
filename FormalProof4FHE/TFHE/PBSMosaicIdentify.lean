module
public import FormalProof4FHE.TFHE.PBSMosaicExtract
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

abbrev Query := Direction → Z

theorem residue (a b : Z) (h : 2*a = 2*b) : Signed.residue a = Signed.residue b := by
  have ha := congrArg Fin.val h
  simp only [Fin.val_mul] at ha
  have hb : (a.val:Signed.Residue) = (b.val:Signed.Residue) := by
    rw [ZMod.natCast_eq_natCast_iff]
    change a.val % 4 = b.val % 4
    omega
  simpa only [← map_natCast Signed.residue,Fin.cast_val_eq_self] using hb

theorem marks (x y : Cipher) (h : 2*coeff x = 2*coeff y) :
    Signed.marks x = Signed.marks y := funext fun d => residue _ _ (congrFun h d)

def base (s : Setup stock) (r : RowWords) (R : RingTape) (x : Cipher) :=
  mask (withRing s R) (keyErrors r) x 0

theorem infer_region (s : Setup stock) (r : RowWords) (R : RingTape)
    (x y : Stored) (z : Vector) (h : 2*coeff (twice x) = 2*coeff (twice y))
    (ha : around 4351 (2 * (base s r R (twice x) - base s r R (twice y)) - z)) :
    region (center z) (x false - y false) := by
  intro i
  have hm := marks _ _ h
  by_cases hi : i.val < 630
  · let l : RoundIdx := ⟨i.val,hi⟩
    have hl := ha l
    simp only [base,Pi.sub_apply,Pi.mul_apply,Pi.ofNat_apply] at hl
    rw [Coincide.linear _ _ _ _ _ hm] at hl
    exact copied _ _ _ _ hi hl
  exact switched_word _ _ _ _ hi hm
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
