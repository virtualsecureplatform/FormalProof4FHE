module
public import FormalProof4FHE.TFHE.PBSSeamTraceSource
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Trit
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Diagonal (signs coarse approx slot agree)
local notation "D" => signedDigit 2 7

/-- A sign bit and parity, with the positive case always odd. -/
def symbol (x : ℤ) : Fin 3 := if 0 < x then 2 else if x % 2 = 0 then 0 else 1

theorem symbol_eq {x y : ℤ} (hx : x < 2) (hy : y < 2) (h : symbol x = symbol y) :
    x % 2 = y % 2 ∧ (0 < x ↔ 0 < y) := by
  unfold symbol at h
  split_ifs at h <;> omega

theorem tag_parity {a b c d : ℤ}
    (ht : Rectangle.tag a + Rectangle.tag b = Rectangle.tag c + Rectangle.tag d) (i : Fin 7) :
    (D a i + D b i) % 2 = (D c i + D d i) % 2 := by
  have he := congrFun (congrFun ht i) false
  simp only [Rectangle.tag,Rectangle.bit,Pi.add_apply,Bool.false_eq_true,↓reduceIte] at he
  rw [←Int.cast_add,←Int.cast_add,ZMod.intCast_eq_intCast_iff] at he
  simpa only [Int.ModEq,Nat.cast_ofNat] using he

theorem bottom (x : ℤ) : coarse x % 8 = (D x 0 + 4 * D x 1) % 8 := by
  norm_num [coarse,Fin.sum_univ_succ]
  omega

theorem solve {x y z w a b c d : ℤ} (hx : -2 ≤ x ∧ x < 2)
    (hy : -2 ≤ y ∧ y < 2) (hz : -2 ≤ z ∧ z < 2) (hw : -2 ≤ w ∧ w < 2)
    (hh : a % 2 = c % 2) (h₀ : (x+y)%2 = (z+w)%2) (h₁ : (a+b)%2 = (c+d)%2)
    (he : (y+4*b)-2*(x+4*a) ≡ (w+4*d)-2*(z+4*c) [ZMOD 8]) : x = z := by
  unfold Int.ModEq at he
  omega

/-- With the joint carry fixed, the second digit's parity recovers
the first sign. Equality modulo eight suffices. -/
theorem lower {a b c d : ℤ}
    (ht : Rectangle.tag a + Rectangle.tag b = Rectangle.tag c + Rectangle.tag d)
    (he : approx b - 2*approx a ≡ approx d - 2*approx c [ZMOD 2^32])
    (hh : D a 1 % 2 = D c 1 % 2) : D a 0 = D c 0 := by
  simp only [Diagonal.scaled,Int.ModEq] at he
  have hu : coarse b - 2 * coarse a ≡ coarse d - 2 * coarse c [ZMOD 8] := by
    unfold Int.ModEq
    omega
  have h (x : ℤ) : coarse x ≡ D x 0 + 4 * D x 1 [ZMOD 8] := bottom x
  exact solve (digit_interval _ 0) (digit_interval _ 0) (digit_interval _ 0)
    (digit_interval _ 0) hh (tag_parity ht 0) (tag_parity ht 1)
    (((h b).sub ((h a).mul_left 2)).symm.trans (hu.trans ((h d).sub ((h c).mul_left 2))))
end Circuit.Trit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
