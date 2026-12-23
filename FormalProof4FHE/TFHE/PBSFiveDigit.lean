module
public import FormalProof4FHE.TFHE.PBSFiveLift
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant

def valueAt (x : ℤ) (s : ℕ) : ℤ := if slot x = s then -(digitSign x) else 0

theorem sign_bound (x : ℤ) (s : ℕ) : |valueAt x s| ≤ 1 := by
  unfold valueAt digitSign
  split_ifs <;> decide

theorem digit_range (i : Suffix) (r : Fin stock.ksRows) (c : Cipher) :
    -2 ≤ Direct.digit i r c ∧ Direct.digit i r c < 2 := by
  unfold Direct.digit ksDigit signedDigit Tail.digit
  simp only [show stock.ksBits = 2 by rfl,show halfStep 2 = 2 by decide]
  omega

theorem slot_code (i : Suffix) (r : Fin stock.ksRows) (j : Fin (halfStep stock.ksBits))
    (c : Cipher) :
    row c (singleRow i r j 1) = (valueAt (Direct.digit i r c) j.val:Oct) := by
  rw [row,single_eq,valueAt]
  split <;> simp

theorem decode (c : Cipher) (i : Suffix) (r : Fin stock.ksRows) :
    Direct.digit i r c =
      -(valueAt (Direct.digit i r c) 0 + 2*valueAt (Direct.digit i r c) 1) := by
  have h := digit_range i r c
  generalize Direct.digit i r c = z at *
  obtain ⟨hl,hr⟩ := h
  interval_cases z <;> decide +kernel

def oddRelation (q : Choice) (x y z w : Cipher) :=
  ∀ d, row w d = (oddRep q.1:Oct) * row x d +
    (oddRep q.2.1:Oct) * row y d + (oddRep q.2.2:Oct) * row z d

variable (q : Choice) (x y z w : Cipher)
theorem digits_zero (h : oddRelation q x y z w) (i : Suffix) (r : Fin stock.ksRows) :
    combo q (Direct.digit i r x) (Direct.digit i r y) (Direct.digit i r z)
      (Direct.digit i r w) = 0 := by
  let a := fun (s : ℕ) c => valueAt (Direct.digit i r c) s
  have hz (j : Fin (halfStep stock.ksBits)) :
      combo q (a j.val x) (a j.val y) (a j.val z) (a j.val w) = 0 := by
    have he := h (singleRow i r j 1)
    simp only [slot_code] at he
    exact slot_lift _ _ _ _ _ (sign_bound _ _) (sign_bound _ _) (sign_bound _ _) (sign_bound _ _) he
  have h₀ : combo q (a 0 x) (a 0 y) (a 0 z) (a 0 w) = 0 := hz ⟨0,by decide⟩
  have h₁ : combo q (a 1 x) (a 1 y) (a 1 z) (a 1 w) = 0 := hz ⟨1,by decide⟩
  rw [decode x i r,decode y i r,decode z i r,decode w i r]
  unfold combo at *
  dsimp only [a] at h₀ h₁
  linear_combination -h₀ - 2*h₁

def word (i : Suffix) (c : Cipher) : ℤ := (c (some (rear i))).toNat

theorem expansion (h : oddRelation q x y z w) (i : Suffix) :
    combo q (expandedWord (word i x) 2 7) (expandedWord (word i y) 2 7)
      (expandedWord (word i z) 2 7) (expandedWord (word i w) 2 7) = 0 := by
  simp only [← signedDigit_sum,combo,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro r _
  have hr : combo q (signedDigit 2 7 (word i x) r) (signedDigit 2 7 (word i y) r)
      (signedDigit 2 7 (word i z) r) (signedDigit 2 7 (word i w) r) = 0 :=
    digits_zero q x y z w h i r
  unfold combo at hr
  linear_combination Words.gadget 2 7 r * hr

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
