import FormalProof4FHE.LWE.GSWOneCircularNativeLevelMark

/-! # Concentration of independent bits with arbitrary biases -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLevel
open Prediction
open NativeMoment (ones ones_le level_card central_bound)

section

variable {I : Type} [Fintype I]
local notation "L" => I → Bool
local notation "Weights" => I → Bool → ℝ

noncomputable def mode (q : Weights) : L :=
  fun i ↦ decide (q i false ≤ q i true)

noncomputable def amount (q : Weights) (i : I) : ℝ := 2*min (q i true) (q i false)

omit [Fintype I] in
theorem amount_bound {q : Weights} (h : Normal q) (i : I) :
    amount q i ∈ Set.Icc (0:ℝ) 1 := by
  unfold amount
  constructor
  · exact mul_nonneg (by norm_num) (le_min (h.1 _ _) (h.1 _ _))
  · linarith [h.2 i,min_le_left (q i true) (q i false),min_le_right (q i true) (q i false)]

def pin (d w b x : Bool) : ℝ := if (if w then x else d) = b then 1 else 0

omit [Fintype I] in
theorem mixture_bit {q : Weights} (h : Normal q) (i : I) (b : Bool) :
    q i b = ∑ w, mark (amount q) i w * ((1/2) * ∑ x, pin (mode q i) w b x) := by
  simp only [Fintype.sum_bool]
  by_cases hb : q i false ≤ q i true
  · cases b <;> simp [mode,mark,pin,amount,hb] <;>
      linarith [h.2 i]
  cases b <;> simp [mode,mark,pin,amount,hb,min_eq_left (le_of_not_ge hb)] <;>
    linarith [h.2 i]

theorem pins (d w y x : L) :
    (∏ i, pin (d i) (w i) (y i) (x i)) =
      if paint d w x = y then (1:ℝ) else 0 := by
  split
  · next h => subst y; simp [pin,paint]
  next h =>
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

theorem mixture_law {q : Weights} (h : Normal q) (y : L) :
    law q y = ∑ w, law (mark (amount q)) w *
      (𝔼 x : L, if paint (mode q) w x = y then (1:ℝ) else 0) := by
  let V := fun i w ↦ mark (amount q) i w * ((1:ℝ)/2 * ∑ x, pin (mode q i) w (y i) x)
  have he : law q y = ∏ i, ∑ w, V i w := Finset.prod_congr rfl fun i _ ↦ mixture_bit h i (y i)
  rw [he,Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp only [V,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,law]
  congr 1
  let G := fun (i : I) x ↦ pin (mode q i) (w i) (y i) x
  rw [Fintype.prod_sum G]
  simp only [G,pins,Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
  ring

theorem mixture {q : Weights} (h : Normal q) (F : (L) → ℝ) :
    (∑ y, law q y * F y) = ∑ w, law (mark (amount q)) w * 𝔼 x, F (paint (mode q) w x) := by
  simp_rw [mixture_law h,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [mul_assoc,Finset.expect_mul,← Finset.mul_sum]
  rw [← Finset.expect_sum_comm]
  simp

theorem square_mean {J : Type} [Fintype J] (p f : J → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) :
    (∑ j, p j*f j)^2 ≤ ∑ j, p j*(f j)^2 := by
  let z := ∑ j, p j * f j
  have h : 0 ≤ ∑ j, (p j * f j^2 - (2*z)*(p j*f j) + z^2*p j) := by
    apply Finset.sum_nonneg
    intro j _
    convert mul_nonneg (hp j) (sq_nonneg (f j-z)) using 1
    ring
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hs] at h
  change z^2 ≤ _
  change 0 ≤ (∑ j, p j*f j^2) - 2*z*z + z^2*1 at h
  linarith

theorem concentration {q : Weights} (h : Normal q) (c : ℕ) :
    (∑ i, amount q i) * (∑ y, law q y * hit c y)^2 ≤ 4 := by
  let t := amount q
  let F := fun w ↦ fraction (mode q) w c
  have ht := amount_bound h
  have hw := mark_normal ht
  have hn : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ ↦ (ht i).1
  rw [mixture h]
  refine (mul_le_mul_of_nonneg_left
    (square_mean _ F (law_nonneg hw) (total hw)) hn).trans ?_
  calc
    _ ≤ (∑ i, t i) * (∑ w, law (mark t) w * (4 / ((ones w:ℝ)+1))) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦
        mul_le_mul_of_nonneg_left (fraction_bound _ _ _) (law_nonneg hw w)) hn
    _ = 4 * ((∑ i, t i) * (∑ w, law (mark t) w / ((ones w:ℝ)+1))) := by
      rw [mul_left_comm (4:ℝ)]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 4 := mul_le_of_le_one_right (by norm_num) (inverse_mean _ ht)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLevel
