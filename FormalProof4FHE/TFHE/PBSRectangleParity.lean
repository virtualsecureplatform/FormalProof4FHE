module
public import FormalProof4FHE.TFHE.PBSProgramWord
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rectangle
open Double Triple.Dormant Fiber Smooth
/-- The two bit responses of one signed switching digit. Slot zero
records oddness, and slot one distinguishes -2 from zero. -/
def high (z : ℤ) : ℤ := if z = -2 then 1 else 0
def bit (z : ℤ) (b : Bool) : ZMod 2 := if b then high z else z

abbrev Tag := Fin 7 → Bool → ZMod 2
def tag (x : ℤ) : Tag := fun r => bit (signedDigit 2 7 x r)

theorem digit_interval (x : ℤ) (r : Fin 7) :
    -2 ≤ signedDigit 2 7 x r ∧ signedDigit 2 7 x r < 2 := by
  unfold signedDigit Tail.digit
  simp only [show halfStep 2 = 2 by decide]
  omega

theorem tag_congr {x y : ℤ} (h : x ≡ y [ZMOD 2^32]) : tag x = tag y := by
  funext r
  unfold tag signedDigit
  simp only [show (32:ℕ) - 7 * 2 = 18 by decide]
  rw [show (x + 2^18 * Tail.offset 2 7 + halfStep 18) % 2^32 =
      (y + 2^18 * Tail.offset 2 7 + halfStep 18) % 2^32 from (h.add_right _).add_right _]

def slotAt (b : Bool) : Fin (halfStep stock.ksBits) := if b then ⟨1,by decide⟩ else ⟨0,by decide⟩

theorem encode (z : ℤ) (h : -2 ≤ z ∧ z < 2) (b : Bool) :
    (Five.valueAt z (slotAt b).val : ZMod 2) = bit z b := by
  obtain ⟨hl,hu⟩ := h
  interval_cases z <;> cases b <;> decide +kernel

theorem slot_response (c : Cipher) (i : Suffix) (r : Fin stock.ksRows) (b : Bool) :
    bitRow c (singleRow i r (slotAt b) 1) = tag (Five.word i c) r b := by
  refine Eq.trans ?_ (encode _ (Five.digit_range i r c) b)
  rw [bitRow,single_eq,Five.valueAt]
  split <;> simp

def alternating (a b c d : ℤ) := a-b-c+d

theorem even_of_tag (a b c d : ℤ) (h : tag a - tag b - tag c + tag d = 0)
    (r : Fin 7) :
    alternating (signedDigit 2 7 a r) (signedDigit 2 7 b r)
      (signedDigit 2 7 c r) (signedDigit 2 7 d r) % 2 = 0 ∧
    alternating (high (signedDigit 2 7 a r)) (high (signedDigit 2 7 b r))
      (high (signedDigit 2 7 c r)) (high (signedDigit 2 7 d r)) % 2 = 0 := by
  constructor
  · have he := congrFun (congrFun h r) false
    simp only [tag,bit,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,Bool.false_eq_true,
      ↓reduceIte] at he
    rw [←Int.cast_sub,←Int.cast_sub,←Int.cast_add,←Int.cast_zero (R := ZMod 2),
      ZMod.intCast_eq_intCast_iff] at he
    simpa only [Int.ModEq,alternating,Nat.cast_ofNat,Int.zero_emod] using he
  · have he := congrFun (congrFun h r) true
    simp only [tag,bit,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,↓reduceIte] at he
    rw [←Int.cast_sub,←Int.cast_sub,←Int.cast_add,←Int.cast_zero (R := ZMod 2),
      ZMod.intCast_eq_intCast_iff] at he
    simpa only [Int.ModEq,alternating,Nat.cast_ofNat,Int.zero_emod] using he
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
