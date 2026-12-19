module
public import FormalProof4FHE.TFHE.PBSLayerDecode
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant

abbrev Pattern := Suffix → Fin stock.ksRows → ZMod 2
def pattern (x : Cipher) : Pattern := fun i r => bitRow x (lowSlot i r)

theorem parity_eq (x y : Cipher) (h : pattern x = pattern y) : sameBits x y := by
  intro i r
  have ht := congrFun (congrFun h i) r
  change bitRow x (lowSlot i r) = bitRow y (lowSlot i r) at ht
  rw [← slot_bit,← slot_bit,ht]

/-- In a pair with equal parities the lower six differences lie in
{-2,0,2}. The highest two nonzero choices coincide modulo the word. -/
abbrev Shape := Fin 2 × (Fin 6 → Fin 3)

def center (q : Shape) : ℤ :=
  (∑ j : Fin 6, (2*(q.2 j).val - 2:ℤ) * Words.gadget 2 7 j.castSucc) +
    2*(q.1.val:ℤ) * Words.gadget 2 7 (Fin.last 6)

theorem possible_digit {x y : ℤ} (hx : -2 ≤ x ∧ x < 2) (hy : -2 ≤ y ∧ y < 2)
    (hp : x%2 = y%2) : ∃ a : Fin 3, x-y = (2*a.val-2:ℤ) :=
  ⟨⟨((x-y+2)/2).toNat,by omega⟩,by simp only;omega⟩

theorem possible_top (a : Fin 3) : ∃ b : Fin 2,
    (2*a.val-2:ℤ) * Words.gadget 2 7 (Fin.last 6) ≡
    (2*b.val:ℤ) * Words.gadget 2 7 (Fin.last 6) [ZMOD 2^32] := by
  refine ⟨⟨(a.val+1)%2,by omega⟩,?_⟩
  norm_num [Words.gadget,Int.ModEq]
  omega

theorem digits_shape (x y : Cipher) (h : sameBits x y) (i : Suffix) :
    ∃ q, expandedWord (Five.word i x) 2 7 - expandedWord (Five.word i y) 2 7 ≡
      center q [ZMOD 2^32] := by
  have hd (r : Fin 7) : ∃ a : Fin 3, signedDigit 2 7 (Five.word i x) r -
      signedDigit 2 7 (Five.word i y) r = (2*a.val-2:ℤ) :=
    possible_digit (Five.digit_range i r x) (Five.digit_range i r y) (h i r)
  choose a ha using hd
  obtain ⟨b,hb⟩ := possible_top (a (Fin.last 6))
  refine ⟨(b,fun j => a j.castSucc),?_⟩
  rw [← signedDigit_sum,← signedDigit_sum,← Finset.sum_sub_distrib]
  simp only [← sub_mul,ha]
  rw [Fin.sum_univ_castSucc,center]
  exact hb.add_left _

def closeTo (d u : ℤ) := ∃ q, small d (u - center q)

theorem close_words (x y : Cipher) (h : pattern x = pattern y) (i : Suffix) :
    closeTo 262144 (Five.word i x - Five.word i y) := by
  obtain ⟨q,hq⟩ := digits_shape x y (parity_eq _ _ h) i
  have hh := (Five.residual (Five.word i x)).add (Five.residual (Five.word i y)).neg
  refine ⟨q,hh.of_eq ?_ (by decide)⟩
  refine ((hq.symm).neg.add_left _).trans ?_
  apply congrArg (fun z : ℤ => z % 2^32)
  ring

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
