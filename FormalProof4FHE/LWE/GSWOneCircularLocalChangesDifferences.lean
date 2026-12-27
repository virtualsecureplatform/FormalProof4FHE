import FormalProof4FHE.LWE.GSWOneCircularBlockChanceSecurity

/-! # Mixed differences paid for by weights on translations -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.LocalChanges
open Filter
open RareShift (step diff)

/-! ## Absolute mixed differences along independent translations -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X)

omit [Fintype J] in
noncomputable def cut (j : J) (f : X → ℝ) (x : X) := f x - f (x+d j)

omit [Fintype J] in
theorem commute (i j : J) (f : X → ℝ) :
    cut d i (cut d j f) = cut d j (cut d i f) := by
  funext x
  simp only [cut,add_right_comm x (d i) (d j)]
  ring

noncomputable def mass : ℕ → (X → ℝ) → X → ℝ
  | 0, f, x => |f x|
  | t+1, f, x => 𝔼 j, mass t (cut d j f) x

theorem mass_nonneg (t : ℕ) (f : X → ℝ) (x : X) : 0 ≤ mass d t f x := by
  induction t generalizing f with
  | zero => exact abs_nonneg _
  | succ t ih => exact Finset.expect_nonneg fun _ _ ↦ ih _

theorem cut_le (j : J) (t : ℕ) (f : X → ℝ) (x : X) :
    mass d t (cut d j f) x ≤ mass d t f x + mass d t f (x+d j) := by
  induction t generalizing f with
  | zero => exact abs_sub _ _
  | succ t ih =>
    simp only [mass,← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun i _ ↦ ?_
    rw [commute]
    exact ih _

omit [Fintype J] in
theorem cut_const (j : J) (f : X → ℝ) (c : ℝ) :
    cut d j (fun x ↦ f x - c) = cut d j f := by
  funext x
  simp [cut]

theorem cut_diff (j : J) (f : X → ℝ) : cut d j (diff d f) = diff d (cut d j f) := by
  funext x
  simp only [cut,diff,Pi.sub_apply,step,Finset.expect_sub_distrib,add_right_comm x (d j)]
  ring

theorem cut_pow (j : J) (f : X → ℝ) (t : ℕ) :
    cut d j ((diff d)^[t] f) = (diff d)^[t] (cut d j f) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',cut_diff,ih,Function.iterate_succ_apply']

theorem power [Nonempty J] (t : ℕ) (f : X → ℝ) (x : X) :
    |(diff d)^[t] f x| ≤ mass d t f x := by
  induction t generalizing f with
  | zero => exact le_rfl
  | succ t ih =>
    have e (g : X → ℝ) : diff d g x = 𝔼 j, cut d j g x := by
      simp [diff,step,cut,Finset.expect_sub_distrib]
    rw [Function.iterate_succ_apply',e,mass]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun i _ ↦ ?_)
    rw [cut_pow]
    exact ih _

theorem alternate (w : J → ℝ) (t : ℕ) (f : X → ℝ) (x : X) :
    (𝔼 i, 𝔼 j, w j * mass d t (cut d j (cut d i f)) x) =
      𝔼 j, w j * mass d (t+1) (cut d j f) x := by
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun j _ ↦ ?_
  rw [mass,Finset.mul_expect]
  exact Finset.expect_congr rfl fun i _ ↦ by rw [commute]

end

/-! ## Paying for a change across a cube of translations -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X)

def Pays (w : J → ℝ) (p : X → ℝ) (f : X → ℝ) :=
  (∀ j, 0 ≤ w j) ∧ (∀ y j, p (y + d j) ≤ p y + w j) ∧ ∀ y, f y ≠ 0 → 1 ≤ p y

variable {f p : X → ℝ} {w : J → ℝ}

omit [Fintype J] in
theorem cut_pays (h : Pays d w p f) (i : J) :
    Pays d w (fun y ↦ p y + w i) (cut d i f) := by
  refine ⟨h.1,?_,?_⟩
  · intro y j
    rw [add_right_comm (p y)]
    exact add_le_add (h.2.1 y j) le_rfl
  intro y hy
  by_cases hv : f y = 0
  · have he : f (y+d i) ≠ 0 := fun e ↦ hy (by simp [cut,hv,e])
    exact (h.2.2 _ he).trans (h.2.1 y i)
  exact (h.2.2 y hv).trans (le_add_of_nonneg_right (h.1 i))

theorem charge (h : Pays d w p f) (x : X) (t : ℕ) :
    mass d (t+1) f x ≤ p x * mass d (t+1) f x +
      (t+1:ℝ) * 𝔼 j, w j * mass d t (cut d j f) x := by
  induction t generalizing f p with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,mass,Finset.mul_expect,← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun i _ ↦ ?_
    rw [← add_mul]
    by_cases hi : cut d i f x = 0
    · simp [hi]
    exact le_mul_of_one_le_left (abs_nonneg _) ((cut_pays d h i).2.2 x hi)
  | succ t ih =>
    have ha := Finset.expect_le_expect (s := Finset.univ)
      (fun i _ ↦ ih (cut_pays d h i))
    simp only [add_mul,Finset.expect_add_distrib,← Finset.mul_expect,alternate] at ha
    refine ha.trans_eq ?_
    rw [Nat.cast_succ,add_mul (_+1 : ℝ),one_mul]
    conv_rhs => lhs; rhs; rw [mass]
    ring

end

end FormalProof4FHE.LWE.GSWOneCircular.LocalChanges
