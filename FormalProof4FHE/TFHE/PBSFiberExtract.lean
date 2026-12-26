module
public import FormalProof4FHE.TFHE.PBSFiberDigit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant

def ix (i : Suffix) : Index := ⟨i.val+1,by have h : i.val < 394 := i.isLt;omega⟩
def rearAt (i : Suffix) : Suffix :=
  ⟨393-i.val,by change _ < 394;omega⟩

def factor (reuse : Bool) : ℤ := if reuse then 2 else 1
def response (reuse : Bool) (a : Cipher) (x : Stored) :=
  History.combine reuse (extractCipher x) a

theorem extract_at (x : Stored) (i : Suffix) :
    Layer.rearWord (extractCipher x) (rearAt i) ≡ -x false (ix i) [ZMOD 2^32] := by
  have h : (rear (rearAt i)).val = 630 + (393-i.val) := rfl
  have hi : i.val < 394 := i.isLt
  have hr : extractCipher x (some (rear (rearAt i))) = BitVec.ofInt 32 (-x false (ix i)) := by
    rw [extractCipher,extract_eq,extractMask,dite_eq_right (show (rear (rearAt i)).val ≠ 0 by omega)]
    congr 3
    apply Fin.ext
    simp only [ix,Fin.val_mk,h]
    omega
  rw [Layer.rearWord,hr,Native.unsigned]
  norm_num [Int.ModEq]

theorem output_difference (reuse : Bool) (a : Cipher) (x y : Stored) (i : Suffix) :
    Five.word (rearAt i) (response reuse a x) - Five.word (rearAt i) (response reuse a y) ≡
    factor reuse * (x false - y false) (ix i) [ZMOD 2^32] := by
  let f := fun z => if reuse then extractCipher z else a
  have hh := (Layer.entry_nand (extractCipher x) (f x) (rearAt i)).sub
    (Layer.entry_nand (extractCipher y) (f y) (rearAt i))
  refine hh.trans ?_
  cases reuse
  · refine (((extract_at x i).neg.sub_right _).sub ((extract_at y i).neg.sub_right _)).trans ?_
    simp only [f,Bool.false_eq_true,ite_false,factor,Pi.sub_apply]
    apply congrArg (fun z : ℤ => z % 2^32)
    ring
  · refine (((extract_at x i).neg.sub (extract_at x i)).sub
      ((extract_at y i).neg.sub (extract_at y i))).trans ?_
    simp only [factor,ite_true,Pi.sub_apply]
    apply congrArg (fun z : ℤ => z % 2^32)
    ring

def fitsAll (reuse : Bool) (d : ℤ) (x : Poly) :=
  ∀ i, closeTo d (factor reuse * x (ix i))

theorem extracted (reuse : Bool) (a : Cipher) (x y : Stored)
    (h : pattern (response reuse a x) = pattern (response reuse a y)) :
    fitsAll reuse 262144 (x false - y false) := by
  intro i
  obtain ⟨q,hq⟩ := close_words _ _ h (rearAt i)
  exact ⟨q,hq.of_eq ((output_difference reuse a x y i).symm.sub_right _) le_rfl⟩

theorem close_rewind (reuse : Bool) {x y b d : ℤ} (h : closeTo b (factor reuse * y))
    (hs : small 34 (y-x)) (hd : b+68 ≤ d) : closeTo d (factor reuse * x) := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨e,he,hu⟩ := hs.neg
  have ht : small 68 (factor reuse * -(y-x)) := by
    refine ⟨factor reuse * e,?_,hu.mul_left _⟩
    rw [abs_le] at he ⊢
    unfold factor
    split <;> omega
  refine ⟨q,(hq.add ht).of_eq ?_ hd⟩
  apply congrArg (fun z : ℤ => z % 2^32)
  ring

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
