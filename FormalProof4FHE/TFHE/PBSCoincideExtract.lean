module
public import FormalProof4FHE.TFHE.PBSCoincideNarrow
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Coincide
open Triple.Dormant Double Fiber
def same (s : Setup stock) (r : RowWords) (x y : Cipher) (W : SwitchMasks) :=
  Transport.angles (mask s (keyErrors r) x W) = Transport.angles (mask s (keyErrors r) y W)

def twice (x : Stored) := Native.combine .nand (extractCipher x) (extractCipher x)

theorem entry (x : Stored) (i : Index) :
    ((twice x (some i)).toNat:ℤ) ≡ -2 * extractMask x i [ZMOD 2^32] := by
  have he := combine_eq .nand (extractCipher x) (extractCipher x) (some i)
  refine he.trans ?_
  simp only [extractCipher,extract_eq,Native.unsigned]
  norm_num [Gate.form,Int.ModEq]
  omega

theorem full (s : Setup stock) (r : RowWords) (W : SwitchMasks) (x y : Stored)
    (h : Signed.marks (twice x) = Signed.marks (twice y))
    (ha : same s r (twice x) (twice y) W) : box (x false - y false) := by
  have he (i : Index) :
      small 2097152 (-2 * extractMask x i - -2 * extractMask y i) :=
    (word s r W _ _ h ha i).of_eq ((entry x i).sub (entry y i)).symm le_rfl
  intro j
  rw [Pi.sub_apply]
  by_cases hj : j.val = 0
  · have hh := (he 0).neg
    rw [show j = 0 from Fin.ext hj]
    simp only [extractMask,Fin.val_zero,dite_true] at hh
    refine hh.of_eq ?_ (by decide)
    apply congrArg (fun z : ℤ => z % 2^32)
    ring
  let i : Index := ⟨1024-j.val,by omega⟩
  have hi : i.val ≠ 0 := by simp only [i];omega
  have hk : (⟨1024-i.val,by omega⟩ : Index) = j := by
    apply Fin.ext
    simp only [i]
    omega
  have hh := he i
  rw [extractMask,dite_eq_right hi,extractMask,dite_eq_right hi,hk] at hh
  refine hh.of_eq ?_ (by decide)
  apply congrArg (fun z : ℤ => z % 2^32)
  ring
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
