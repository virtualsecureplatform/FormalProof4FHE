import FormalProof4FHE.LWE.GSWOneCircularParityGame

/-! # Walsh characters computed from pair parities -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Parity
open Prediction GSWSelfKey

variable {n d : ℕ}

def combine (s w : Bits n) : Bits n := fun i ↦ xor (s i) (w i)

def flipBy (s : Bits n) : Equiv.Perm (Bits n) where
  toFun := combine s
  invFun := combine s
  left_inv w := by funext i; simp [combine]
  right_inv w := by funext i; simp [combine]

def bitSign (b : Bool) : ℤ := if b then -1 else 1
def walsh (z w : Bits n) : ℤ := ∏ i, bitSign (z i && w i)

theorem unit (z w : Bits n) : walsh z w = 1 ∨ walsh z w = -1 := by
  apply sq_eq_one_iff.mp
  unfold walsh
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one (fun i _ ↦ by unfold bitSign; split <;> norm_num)

variable (e : Fin d ⊕ Fin d ≃ Fin n) (z : Bits n)
def first : Bits d := fun i ↦ z (e (.inl i))
def second : Bits d := fun i ↦ z (e (.inr i))

def score (b : Bits d) (r : Bits n) : ℤ :=
  ∏ i, bitSign (xor (b i) (sketch e (first e z) (second e z) r i))

theorem score_eq (s w : Bits n) :
    score e z (sketch e (first e z) (second e z) s) (combine s w) = walsh z w := by
  unfold score walsh
  rw [← e.prod_comp (fun i ↦ bitSign (z i && w i)), Fintype.prod_sum_type,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [sketch, first, second, combine, parity]
  cases z (e (.inl i)) <;> cases z (e (.inr i)) <;>
    cases s (e (.inl i)) <;> cases s (e (.inr i)) <;>
    cases w (e (.inl i)) <;> cases w (e (.inr i)) <;> rfl

def emptyBits : Bits n := fun _ ↦ false

theorem orthogonal (w : Bits n) :
    ∑ a : Bits n, (walsh a w : ℝ) =
      if w = emptyBits then (Fintype.card (Bits n) : ℝ) else 0 := by
  split
  · subst w
    simp [walsh, bitSign, emptyBits]
  next h =>
    obtain ⟨i, hi⟩ : ∃ i, w i = true := by
      by_contra! hw
      exact h (funext fun i ↦ by simp [emptyBits, hw i])
    have neg (a : Bits n) : walsh (toggle i a) w = -walsh a w := by
      unfold walsh
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j ↦ bitSign (a j && w j)) (Finset.mem_univ i)]
      have he : (∏ j ∈ Finset.univ.erase i, bitSign (toggle i a j && w j)) =
          ∏ j ∈ Finset.univ.erase i, bitSign (a j && w j) := by
        exact Finset.prod_congr rfl fun j hj ↦ by simp [toggle, (Finset.mem_erase.mp hj).1]
      rw [he]
      cases ha : a i <;> simp [toggle, hi, ha, bitSign]
    have he := Equiv.sum_comp (toggle i) (fun a ↦ (walsh a w : ℝ))
    simp only [neg, Int.cast_neg, Finset.sum_neg_distrib] at he
    linarith

end FormalProof4FHE.LWE.GSWOneCircular.Parity
