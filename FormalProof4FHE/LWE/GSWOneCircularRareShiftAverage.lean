import FormalProof4FHE.LWE.GSWOneCircularPairPathsSecurity

/-! # Averaging over changes that rarely affect a given function -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.RareShift
open Filter

/-! ## Averaging a signed function over random additive changes -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X)

noncomputable def step (f : X → ℝ) (x : X) := 𝔼 j, f (x+d j)

noncomputable def diff (f : X → ℝ) := f - step d f

theorem step_sub (f g : X → ℝ) : step d (f-g) = step d f - step d g := by
  funext x
  simp only [step,Pi.sub_apply,Finset.expect_sub_distrib]

theorem step_sum {I : Type} [Fintype I] (f : I → X → ℝ) :
    step d (∑ i, f i) = ∑ i, step d (f i) := by
  funext x
  simp only [step,Finset.sum_apply,Finset.expect_sum_comm]

theorem diff_sum {I : Type} [Fintype I] (f : I → X → ℝ) :
    diff d (∑ i, f i) = ∑ i, diff d (f i) := by
  simp only [diff,step_sum,Finset.sum_sub_distrib]

theorem step_le [Nonempty J] {f : X → ℝ} {B : ℝ} (hf : ∀ x, f x ≤ B) (x : X) : step d f x ≤ B :=
  Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ hf _)

theorem contract [Nonempty J] {f g : X → ℝ} {δ : ℝ} (he : ∀ x, |f x - g x| ≤ δ) (x : X) :
    |diff d f x - diff d g x| ≤ 2*δ := by
  simp only [diff,Pi.sub_apply,step]
  rw [sub_sub_sub_comm,two_mul,← Finset.expect_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add (he _) ((Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ he _)))

def Fixed (S : Set J) (f : X → ℝ) := ∀ j, j ∉ S → ∀ x, f (x+d j) = f x

theorem step_fixed {S : Set J} {f : X → ℝ} (hf : Fixed d S f) :
    Fixed d S (step d f) := by
  intro j hj x
  apply Finset.expect_congr rfl
  intro i _
  rw [add_right_comm,hf j hj]

theorem diff_fixed {S : Set J} {f : X → ℝ} (hf : Fixed d S f) :
    Fixed d S (diff d f) := by
  intro j hj x
  simp only [diff,Pi.sub_apply,hf j hj,step_fixed d hf j hj]

end

/-! ## Separating the coins that can affect one summand -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X)

noncomputable def chance (S : Set J) := 𝔼 j : J, if j ∈ S then (1:ℝ) else 0

noncomputable def touch (S : Set J) (f : X → ℝ) (x : X) :=
  𝔼 j, if j ∈ S then f (x+d j) else 0

theorem chance_nonneg (S : Set J) : 0 ≤ chance S :=
  Finset.expect_nonneg fun _ _ ↦ by split <;> norm_num

theorem chance_le [Nonempty J] (S : Set J) : chance S ≤ 1 :=
  Finset.expect_le Finset.univ_nonempty fun _ _ ↦ by split <;> norm_num

theorem touch_nonneg (S : Set J) {f : X → ℝ} (hp : ∀ x, 0 ≤ f x) (x : X) :
    0 ≤ touch d S f x :=
  Finset.expect_nonneg fun _ _ ↦ by split <;> [exact hp _;exact le_rfl]

theorem touch_abs (S : Set J) (f : X → ℝ) (x : X) :
    |touch d S f x| ≤ touch d S (fun z ↦ |f z|) x := by
  unfold touch
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun j _ ↦ ?_)
  split <;> simp

theorem touch_lower {f g : X → ℝ} {b : ℝ} (he : ∀ x, b*g x ≤ f x) (S : Set J) (x : X) :
    b * touch d S g x ≤ touch d S f x := by
  unfold touch
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun j _ ↦ ?_
  split <;> [exact he _;simp]

variable [Nonempty J]

theorem split {S : Set J} {f : X → ℝ} (hf : Fixed d S f) (x : X) :
    step d f x = (1-chance S)*f x + touch d S f x := by
  rw [sub_mul,one_mul]
  unfold step chance touch
  rw [Finset.expect_mul]
  conv_rhs => lhs; lhs; rw [← Finset.expect_const (ι := J) Finset.univ_nonempty (f x)]
  rw [← Finset.expect_sub_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ S
  · simp [hj]
  simp [hj,hf j hj]

theorem cost {S : Set J} {f : X → ℝ} (hf : Fixed d S f) (x : X) :
    |diff d f x| ≤ chance S * |f x| + touch d S (fun z ↦ |f z|) x := by
  rw [diff,Pi.sub_apply,split d hf,sub_mul,one_mul,← sub_sub,sub_sub_cancel]
  refine (abs_sub _ _).trans (add_le_add ?_ (touch_abs d S f x))
  rw [abs_mul,abs_of_nonneg (chance_nonneg S)]

end

/-! ## Lower bound from zero or one effective change -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X)

theorem iter_fixed {S : Set J} {f : X → ℝ} (hf : Fixed d S f) (l : ℕ) :
    Fixed d S ((step d)^[l] f) := by
  induction l with
  | zero => exact hf
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact step_fixed d ih

variable [Nonempty J]

theorem lower {S : Set J} {f : X → ℝ} (hf : Fixed d S f)
    (hp : ∀ x, 0 ≤ f x) (l : ℕ) (x : X) :
    (1-chance S)^l * (f x + l * touch d S f x) ≤ (step d)^[l] f x := by
  have hn := sub_nonneg.mpr (chance_le S)
  have ht := touch_nonneg d S hp
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    have h₀ (z : X) : (1-chance S)^l * f z ≤ (step d)^[l] f z :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg l) (ht z))) (pow_nonneg hn l)).trans (ih z)
    have h₁ := touch_lower d h₀ S x
    rw [Function.iterate_succ_apply',split d (iter_fixed d hf l),Nat.cast_succ,pow_succ']
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (ih x) hn) h₁)
    have ha := mul_nonneg (chance_nonneg S)
      (mul_nonneg (pow_nonneg hn l) (ht x))
    linarith

theorem count {S : Set J} {f : X → ℝ} (hf : Fixed d S f)
    {l : ℕ} (hl : (l:ℝ)*chance S ≤ 1/2) (x : X) :
    (l:ℝ) * |diff d f x| ≤ 2 * (step d)^[l] (fun z ↦ |f z|) x := by
  let g (z : X) := |f z|
  have hg : Fixed d S g := fun j hj u ↦ congrArg abs (hf j hj u)
  have hu : ∀ z, 0 ≤ g z := fun _ ↦ abs_nonneg _
  have hh : 1/2 ≤ (1-chance S)^l :=
    le_trans (by linarith) (SweepComparison.bernoulli (chance_le S) l)
  have h₀ : (l:ℝ)*|diff d f x| ≤ g x + l*touch d S g x := by
    refine (mul_le_mul_of_nonneg_left (cost d hf x) (Nat.cast_nonneg l)).trans ?_
    rw [mul_add,← mul_assoc]
    exact add_le_add (mul_le_of_le_one_left (hu x) (by linarith)) le_rfl
  have h₁ := mul_le_mul_of_nonneg_left h₀ (pow_nonneg (sub_nonneg.mpr (chance_le S)) l)
  have h₂ := mul_le_mul_of_nonneg_right hh (mul_nonneg (Nat.cast_nonneg (α := ℝ) l)
    (abs_nonneg (diff d f x)))
  have h₃ := h₂.trans (h₁.trans (lower d hg hu l x))
  change _ ≤ 2 * (step d)^[l] g x
  linarith

end

end FormalProof4FHE.LWE.GSWOneCircular.RareShift
