module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Fin
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

/-! Finite averages for fresh word masks. Changing a uniformly drawn word
by any fixed translation preserves its law, including after wraparound. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open scoped Fin.CommRing BigOperators

noncomputable section

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]

def flag (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

@[simp] theorem flag_true {p : Prop} (h : p) : flag p = 1 := ite_eq_left h
@[simp] theorem flag_false {p : Prop} (h : ¬p) : flag p = 0 := ite_eq_right h
theorem flag_nonneg (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num

theorem flag_union {p q r : Prop} (h : p → q ∨ r) : flag p ≤ flag q + flag r := by
  by_cases hp : p
  · rw [flag_true hp]
    rcases h hp with hq|hr
    · rw [flag_true hq]; exact le_add_of_nonneg_right (flag_nonneg _)
    · rw [flag_true hr]; exact le_add_of_nonneg_left (flag_nonneg _)
  rw [flag_false hp]
  exact add_nonneg (flag_nonneg _) (flag_nonneg _)

/-- Average a family of permutations before applying a pointwise estimate. -/
theorem perm_bound [Nonempty α] [Nonempty β] (f : α → ℝ) (e : β → Equiv.Perm α)
    {b : ℝ} (h : ∀ x, (𝔼 y, f (e y x)) ≤ b) : (𝔼 x, f x) ≤ b := by
  have he (y : β) : (𝔼 x, f (e y x)) = 𝔼 x, f x := Fintype.expect_equiv (e y) _ f (fun _ => rfl)
  have ha := Finset.expect_le (s := Finset.univ) Finset.univ_nonempty (fun x _ => h x)
  simpa only [Finset.expect_comm Finset.univ (Finset.univ : Finset β)
    (fun x y => f (e y x)), he, Fintype.expect_const] using ha

theorem exp_product_le [DecidableEq ι] (f : ι → α → ℝ) {b : ι → ℝ}
    (h : ∀ i, (𝔼 y, Real.exp (f i y)) ≤ Real.exp (b i)) :
    (𝔼 y : ι → α, Real.exp (∑ i, f i (y i))) ≤ Real.exp (∑ i, b i) := by
  have he : (𝔼 y : ι → α, Real.exp (∑ i, f i (y i))) =
      ∏ i, 𝔼 x, Real.exp (f i x) := by
    simp only [Real.exp_sum, Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib,
      Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow]
  rw [he, Real.exp_sum]
  apply Finset.prod_le_prod₀ _ (fun i _ => h i)
  intro i _
  rw [Fintype.expect_eq_sum_div_card]
  positivity

theorem exp_product [DecidableEq ι] (f : ι → α → ℝ) {b : ℝ}
    (h : ∀ i, (𝔼 y, Real.exp (f i y)) ≤ Real.exp b) :
    (𝔼 y : ι → α, Real.exp (∑ i, f i (y i))) ≤ Real.exp (Fintype.card ι * b) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    exp_product_le f (b := fun _ => b) h

theorem exp_tail [Nonempty α] (f : α → ℝ) {p : α → Prop} {a b : ℝ} {bits : ℕ}
    (h : (𝔼 x, Real.exp (f x)) ≤ Real.exp a) (ht : ∀ x, p x → b ≤ f x)
    (hb : a + bits * Real.log 2 ≤ b) :
    (𝔼 x, flag (p x)) ≤ 1 / 2^bits := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos b)
  rw [Finset.mul_expect]
  refine (Finset.expect_le_expect (g := fun x => Real.exp (f x)) ?_).trans (h.trans ?_)
  · intro x _
    by_cases hx : p x
    · rw [flag_true hx, mul_one]
      exact Real.exp_le_exp.mpr (ht x hx)
    · rw [flag_false hx, mul_zero]
      exact (Real.exp_pos _).le
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  simpa only [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    using Real.exp_le_exp.mpr hb

abbrev Word := Fin (2^32)

/-- Lift an arbitrary integer mask translation to a permutation of words. -/
def addWord (x : ℤ) : Equiv.Perm Word := Equiv.addRight (x : Word)

theorem addWord_mod (x : ℤ) (a : Word) :
    ((addWord x a).val : ℤ) ≡ (a.val:ℤ) + x [ZMOD 2^32] := by
  change (((a + (x:Word)).val : ℕ) : ℤ) % 2^32 = ((a.val:ℤ) + x) % 2^32
  rw [Fin.val_add, Fin.val_intCast, Int.natCast_emod, Int.natCast_add,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  norm_num [Int.add_emod]

/-- Replace one whole block of fresh random words. -/
def swapAt [DecidableEq ι] (i : ι) : Equiv.Perm ((ι → α) × α) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem refresh [DecidableEq ι] [Nonempty α] (f : (ι → α) → ℝ) (i : ι) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 y, f (Function.update x i y) := by
  have h := Fintype.expect_equiv (swapAt (α := α) i) (fun p => f (Function.update p.1 i p.2))
    (fun p => f p.1) (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at h
  simpa only [Fintype.expect_const] using h.symm

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
