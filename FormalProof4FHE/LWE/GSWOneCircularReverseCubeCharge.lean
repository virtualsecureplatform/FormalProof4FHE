import FormalProof4FHE.LWE.GSWOneCircularResponseQuantileSecurity

/-! # Mixed differences charged at a translated endpoint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ReverseCube
open LocalChanges (cut Pays commute cut_const cut_pays)
open RareShift (diff step)

/-! ## Weighing mixed differences at the common translated endpoint -/

section
variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X)

/-- Draw independent increments. Evaluate K at the sum of those increments
plus x. Use this same endpoint to select the function whose mixed
difference is evaluated. Absolute value precedes averaging. -/
noncomputable def cube : ℕ → (X → X → ℝ) → (X → ℝ) → X → ℝ
  | 0, F, K, x => K x * |F x x|
  | t+1, F, K, x =>
    𝔼 i, cube t (fun y ↦ cut (-d) i (F y)) K (x + d i)

noncomputable def mass (t : ℕ) (f K : X → ℝ) (x : X) :=
  cube d t (fun _ ↦ f) K x

theorem mass_zero (f K : X → ℝ) (x : X) : mass d 0 f K x = K x * |f x| := by
  rw [mass,cube]

theorem mass_succ (t : ℕ) (f K : X → ℝ) (x : X) :
    mass d (t+1) f K x = 𝔼 j, mass d t (cut (-d) j f) K (x+d j) := by
  simp only [mass,cube]

theorem nonneg (t : ℕ) (F : X → X → ℝ) {K : X → ℝ} (h : ∀ x, 0 ≤ K x) (x : X) :
    0 ≤ cube d t F K x := by
  induction t generalizing x F with
  | zero => rw [cube]; exact mul_nonneg (h x) (abs_nonneg _)
  | succ t ih => rw [cube]; exact Finset.expect_nonneg fun _ _ ↦ ih _ _

theorem zero (t : ℕ) (F : X → X → ℝ) (x : X) :
    cube d t F (fun _ ↦ 0) x = 0 := by
  induction t generalizing x F with
  | zero => simp [cube]
  | succ t ih => simp [cube,ih]

theorem add (t : ℕ) (F : X → X → ℝ) (K H : X → ℝ) (x : X) :
    cube d t F (fun y ↦ K y + H y) x = cube d t F K x + cube d t F H x := by
  induction t generalizing x F with
  | zero => simp [cube,add_mul]
  | succ t ih => simp only [cube,ih,Finset.expect_add_distrib]

theorem split {I : Type} (s : Finset I) (t : ℕ) (f : X → ℝ)
    (K : I → X → ℝ) (x : X) :
    mass d t f (fun y ↦ ∑ i ∈ s, K i y) x = ∑ i ∈ s, mass d t f (K i) x := by
  induction t generalizing x f with
  | zero => simp only [mass_zero,Finset.sum_mul]
  | succ t ih => simp only [mass_succ,ih,Finset.expect_sum_comm]

theorem cut_le (i : J) (t : ℕ) (f : X → ℝ) {K : X → ℝ} (hk : ∀ x, 0 ≤ K x) (x : X) :
    mass d t (cut (-d) i f) K (x+d i) ≤
      mass d t f K (x+d i) + mass d t f (fun y ↦ K (y+d i)) x := by
  induction t generalizing x f with
  | zero =>
    simp only [mass_zero,cut,Pi.neg_apply,add_neg_cancel_right]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hk _)
  | succ t ih =>
    simp only [mass_succ,← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun j _ ↦ ?_
    rw [commute,add_right_comm x (d i)]
    exact ih _ _

theorem commute_diff (j : J) (t : ℕ) (f : X → ℝ) :
    cut (-d) j ((diff d)^[t] f) = (diff d)^[t] (cut (-d) j f) := by
  have he (g : X → ℝ) : cut (-d) j (diff d g) = diff d (cut (-d) j g) := by
    funext x
    simp only [cut,diff,Pi.sub_apply,step,Finset.expect_sub_distrib,add_right_comm x ((-d) j)]
    ring
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',he,ih,Function.iterate_succ_apply']

theorem power [Nonempty J] (t : ℕ) (f : X → ℝ) (x : X) :
    |(diff d)^[t] f x| ≤ mass d t f (fun _ ↦ 1) x := by
  induction t generalizing x f with
  | zero => simp [mass_zero]
  | succ t ih =>
    have he (g : X → ℝ) : diff d g x = 𝔼 j, -cut (-d) j g (x+d j) := by
      simp [cut,diff,step,Finset.expect_sub_distrib]
    rw [Function.iterate_succ_apply',he,mass_succ]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun j _ ↦ ?_)
    rw [abs_neg,commute_diff]
    exact ih _ _

end

/-! ## Charging each change at the common endpoint -/

section
variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X)

theorem alternate (w : X → J → ℝ) (t : ℕ) (F : X → X → ℝ) (K : X → ℝ) (x : X) :
    (𝔼 i, 𝔼 j, cube d t (fun y ↦ cut (-d) j (cut (-d) i (F y)))
      (fun y ↦ K y * w y j) (x + d i + d j)) =
    𝔼 j, cube d (t+1) (fun y ↦ cut (-d) j (F y))
      (fun y ↦ K y * w y j) (x + d j) := by
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun j _ ↦ ?_
  rw [cube]
  refine Finset.expect_congr rfl fun i _ ↦ ?_
  simp_rw [commute (-d) j i,add_right_comm x (d i)]

variable {w : X → J → ℝ} {p F : X → X → ℝ} {K : X → ℝ}

/-- For each possible endpoint y, changes are measured starting at y
and removing increments. The weight of a coordinate can depend on y. -/
theorem charge (h : ∀ y, Pays (-d) (w y) (p y) (F y))
    (hk : ∀ x, 0 ≤ K x) (t : ℕ) (x : X) :
    cube d (t+1) F K x ≤ cube d (t+1) F (fun y ↦ K y * p y y) x +
      (t+1:ℝ) * 𝔼 i, cube d t (fun y ↦ cut (-d) i (F y))
        (fun y ↦ K y * w y i) (x+d i) := by
  induction t generalizing p F x with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,cube,← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun i _ ↦ ?_
    let y := x+d i
    rw [← add_mul,← mul_add]
    by_cases he : cut (-d) i (F y) y = 0
    · simp [y] at he
      simp [he]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (hk y)
      ((cut_pays (-d) (h y) i).2.2 y he)) (abs_nonneg _)
  | succ t ih =>
    have hh := Finset.expect_le_expect (s := Finset.univ)
      (fun i _ ↦ ih (fun y ↦ cut_pays (-d) (h y) i) (x+d i))
    simp only [mul_add,add,Finset.expect_add_distrib,← Finset.mul_expect,alternate] at hh
    refine hh.trans_eq ?_
    rw [Nat.cast_succ,add_mul (_+1 : ℝ),one_mul]
    conv_rhs => lhs; rw [cube]
    ring

def Supported (w : X → J → ℝ) (f : X → ℝ) :=
  ∀ y, ∃ u : X → ℝ, u y = 0 ∧ Pays (-d) (w y) u (fun z ↦ f z - f y)

variable {f : X → ℝ}

omit [Fintype J] in
theorem positive (h : Supported d w f) (y : X) (i : J) : 0 ≤ w y i := by
  obtain ⟨_,_,hi⟩ := h y
  exact hi.1 i

theorem pay (h : Supported d w f) (hk : ∀ x, 0 ≤ K x) (t : ℕ) (x : X) :
    mass d (t+1) f K x ≤ (t+1:ℝ) * 𝔼 i,
      mass d t (cut (-d) i f) (fun y ↦ K y * w y i) (x+d i) := by
  choose u hu he using h
  have hc := charge d he hk t x
  simp only [hu,mul_zero,zero,zero_add,cut_const] at hc
  rw [cube] at hc
  simp only [cut_const] at hc
  exact hc

theorem remove (h : Supported d w f) (hk : ∀ x, 0 ≤ K x) (t : ℕ) (x : X) :
    mass d (t+1) f K x ≤ (t+1:ℝ) * 𝔼 i,
      (mass d t f (fun y ↦ K y * w y i) (x+d i) +
       mass d t f (fun y ↦ K (y+d i) * w (y+d i) i) x) := by
  refine (pay d h hk t x).trans (mul_le_mul_of_nonneg_left
    (Finset.expect_le_expect fun i _ ↦ ?_) (by positivity))
  exact cut_le d i t f (fun y ↦ mul_nonneg (hk y) (positive d h y i)) x

theorem last (h : Supported d w f) (hk : ∀ x, 0 ≤ K x)
    (hf : ∀ x y, |f x - f y| ≤ 1) (x : X) :
    mass d 1 f K x ≤ 𝔼 i, K (x+d i)*w (x+d i) i := by
  refine (pay d h hk 0 x).trans ?_
  rw [Nat.cast_zero,zero_add,one_mul]
  refine Finset.expect_le_expect fun i _ ↦ ?_
  rw [mass_zero]
  exact mul_le_of_le_one_right (mul_nonneg (hk _) (positive d h _ i)) (hf _ _)

end

end FormalProof4FHE.LWE.GSWOneCircular.ReverseCube
