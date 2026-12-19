module
public import FormalProof4FHE.TFHE.PBSThirdSpan
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Double
open Triple.Dormant

/-- A gap around a half period of the two lowest parity tests, in
the original (undoubled) extracted mask coordinates. -/
def avoids (radius x : ℤ) := ∀ d : ℤ, |d| ≤ radius →
  ¬ x ≡ 524288 + d [ZMOD 1048576]

abbrev Place := Fin 300
def index (i : Place) : Index := ⟨i.val+1,by omega⟩
def rearSlot (i : Place) : Suffix := ⟨393-i.val,by change _ < 394;omega⟩
def avoidsAll (radius : ℤ) (x : Poly) := ∀ i, avoids radius (x (index i))

def doubled (x : Stored) : Cipher := Native.combine .nand (extractCipher x) (extractCipher x)

theorem rear_value (x : Stored) (i : Place) :
    ((doubled x (some (rear (rearSlot i)))).toNat:ℤ) ≡ 2*x false (index i) [ZMOD 2^32] := by
  have hr : extractCipher x (some (rear (rearSlot i))) = BitVec.ofInt 32 (-x false (index i)) := by
    rw [extractCipher,extract_eq,extractMask]
    have h : (rear (rearSlot i)).val = 630 + (393-i.val) := rfl
    rw [dite_eq_right (show (rear (rearSlot i)).val ≠ 0 by omega)]
    congr 3
    apply Fin.ext
    simp only [index,Fin.val_mk,h]
    omega
  have hm := combine_eq .nand (extractCipher x) (extractCipher x) (some (rear (rearSlot i)))
  change ((doubled x (some (rear (rearSlot i)))).toNat:ℤ) ≡ _ [ZMOD 2^32] at hm
  rw [hr,Native.unsigned] at hm
  norm_num [Gate.form,Int.ModEq] at hm ⊢
  omega

def upper (c : Cipher) (i : Suffix) := Direct.digit i ⟨1,by decide⟩ c
theorem upper_eq (c : Cipher) (i : Suffix) :
    upper c i = ((((c (some (rear i))).toNat:ℤ) + 262144 * Tail.offset 2 7 + 131072)
      % 4294967296 / 262144 / 4) % 4 - 2 := by
  simp only [upper,Direct.digit,ksDigit,signedDigit,Tail.digit,
    show stock.ksBits = 2 by rfl,show stock.ksRows = 7 by rfl,pow_one]
  rfl

theorem digit_gap (x y a b s : ℤ)
    (hx : a ≡ 2*x [ZMOD 2^32]) (hy : b ≡ 2*y [ZMOD 2^32])
    (hl : ((a+s) % 4294967296 / 262144 % 4 - 2) % 2 =
      ((b+s) % 4294967296 / 262144 % 4 - 2) % 2)
    (hu : ((a+s) % 4294967296 / 262144 / 4 % 4 - 2) % 2 =
      ((b+s) % 4294967296 / 262144 / 4 % 4 - 2) % 2) :
    avoids 131072 (x-y) := by
  intro d hd he
  rw [abs_le] at hd
  norm_num [Int.ModEq] at he hx hy
  omega

theorem extracted_gap (x y : Stored) (h : sameBits (doubled x) (doubled y)) :
    avoidsAll 131072 (x false - y false) := by
  intro i
  have hl : low (doubled x) (rearSlot i) % 2 = low (doubled y) (rearSlot i) % 2 :=
    h (rearSlot i) ⟨0,by decide⟩
  have hu : upper (doubled x) (rearSlot i) % 2 = upper (doubled y) (rearSlot i) % 2 :=
    h (rearSlot i) ⟨1,by decide⟩
  rw [low_eq,low_eq,add_assoc,add_assoc] at hl
  rw [upper_eq,upper_eq,add_assoc,add_assoc] at hu
  exact digit_gap _ _ _ _ _ (rear_value x i) (rear_value y i) hl hu

end Circuit.Double
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
