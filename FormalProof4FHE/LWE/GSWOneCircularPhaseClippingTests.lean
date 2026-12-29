import FormalProof4FHE.LWE.GSWOneCircularPhaseClippingRotation

/-! # Simultaneous approximations after arbitrary deletions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseClipping

/-! ## Simultaneous control for both components after arbitrary deletions -/

section

variable {I J : Type} [Fintype I] [Fintype J]

def Safe (D : ℕ) (w : J → I → ℝ) (x : I → Fin 4) :=
  ∀ (l : Bool) (r : Fin (D^2) → Bool × J),
    (𝔼 i, cap l (plan w r i) (x i)) ≤ (D:ℝ)/4

noncomputable def cost (N D L : ℕ) : ℝ :=
  2 * (2*(L:ℝ))^(D^2) * loss N D

theorem flag_nonneg (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num

theorem union_bound {A B : Type} [Fintype A] [Fintype B]
    {p : A → B → Prop} {δ : ℝ} (h : ∀ j, (𝔼 x, flag (p x j)) ≤ δ) :
    (𝔼 x, flag (∃ j, p x j)) ≤ Fintype.card B * δ := by
  have he (x : A) : flag (∃ j, p x j) ≤ ∑ j, flag (p x j) := by
    by_cases hx : ∃ j, p x j
    · obtain ⟨j,hj⟩ := hx
      refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ flag (p x i))
        (fun i _ ↦ flag_nonneg _) (Finset.mem_univ j))
      simp [flag,hj,show ∃ i, p x i from ⟨j,hj⟩]
    simpa only [flag, ite_eq_right hx] using
      (Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ flag_nonneg (p x j))
  refine (Finset.expect_le_expect fun x _ ↦ he x).trans ?_
  rw [Finset.expect_sum_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h j)

variable [Nonempty I]

theorem failure [DecidableEq I] {D : ℕ} (hD : 0 < D)
    {w : J → I → ℝ} (hw : ∀ j i, |w j i| ≤ 5) :
    (𝔼 x, flag (¬Safe D w x)) ≤ cost (Fintype.card I) D (Fintype.card J) := by
  let p := fun (x : I → Fin 4) (j : Bool × (Fin (D^2) → Bool × J)) ↦
    (D:ℝ)/4 < 𝔼 i, cap j.1 (plan w j.2 i) (x i)
  have he (x : I → Fin 4) : (¬Safe D w x) = (∃ j, p x j) := by
    simp only [Safe,not_forall,not_le,p,Prod.exists]
  have h (j : Bool × (Fin (D^2) → Bool × J)) : (𝔼 x, flag (p x j)) ≤
      loss (Fintype.card I) D := by
    exact fixed hD _ _ fun i ↦ by simpa using length_bound hw j.2 i
  simp only [he]
  simpa [cost,Fintype.card_fun] using union_bound h

omit [Fintype J] in
theorem resolve {D : ℕ} (hD : 0 < D) {w : J → I → ℝ} (hw : ∀ j i, |w j i| ≤ 5)
    {x : I → Fin 4} (hs : Safe D w x) {z : I → ℂ}
    (hz : ∀ i, z i = 0 ∨ z i = phase (x i)) (l : Bool) :
    ∃ b, Matches (D:ℝ) w (fun i ↦ 4 * part l (z i)) b := by
  refine approximate hw D hD fun r ↦ le_trans ?_ (hs l r)
  exact Finset.expect_le_expect fun i _ ↦ dominates _ _ _ _ (hz i)

end

/-! ## Small complex approximations with controlled correlations -/

section

open scoped ComplexConjugate
section

noncomputable def radius := Real.sqrt 2 / 4

theorem radius_pos : 0 < radius := by unfold radius; positivity

theorem radius_lt : radius < 1/2 := by
  unfold radius
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem both {z : ℂ} (hr : |z.re| ≤ 1/4) (hi : |z.im| ≤ 1/4) : ‖z‖ ≤ radius := by
  apply le_of_sq_le_sq _ radius_pos.le
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, radius, div_pow, Real.sq_sqrt (by norm_num)]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h₁ h₂
  nlinarith

variable {I J : Type} [Fintype I]

noncomputable def parts (u : J → I → ℂ) (j : Bool × J) (i : I) :=
  part j.1 (u j.2 i)

noncomputable def cross (v w : I → ℂ) := 𝔼 i, v i * conj (w i)

theorem cross_symm (v w : I → ℂ) : ‖cross v w‖ = ‖cross w v‖ := by
  have h : cross v w = conj (cross w v) := by
    unfold cross
    simp [map_expect,map_mul,mul_comm]
  rw [h,Complex.norm_conj]

theorem cross_bound (v w : I → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ l e, t * |𝔼 i, (4 * part l (v i)) * part e (w i)| ≤ 14) :
    t * ‖cross v w‖ ≤ 14 := by
  have hr (l e : Bool) : t * |𝔼 i, part l (v i) * part e (w i)| ≤ 14/4 := by
    have hv := h l e
    simp only [mul_assoc, ← Finset.mul_expect, abs_mul, abs_of_pos (by norm_num : 0 < (4:ℝ))]
      at hv
    linarith
  have h₀ := hr true true
  have h₁ := hr false false
  have h₂ := hr false true
  have h₃ := hr true false
  simp only [part,ite_true,Bool.false_eq_true,ite_false] at h₀ h₁ h₂ h₃
  refine (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) ht).trans ?_
  simp only [cross,Complex.re_expect,Complex.im_expect,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add,Finset.expect_add_distrib,
    Finset.expect_neg_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (abs_add_le _ _) (abs_add_le _ _)) ht).trans ?_
  rw [abs_neg]
  linarith

variable [Nonempty I]

theorem erase {D : ℕ} (hD : 0 < D) {u : J → I → ℂ} (hu : ∀ j i, ‖u j i‖ ≤ 2)
    {x : I → Fin 4} (hs : Safe D (parts u) x) {v : I → ℂ}
    (hv : ∀ i, v i = 0 ∨ v i = phase (x i)) :
    ∃ b : I → ℂ, (∀ i, ‖b i‖ ≤ radius) ∧ ∀ j, (D:ℝ)*‖cross (v-b) (u j)‖ ≤ 14 := by
  have hw (j : Bool × J) (i : I) : |parts u j i| ≤ 5 :=
    (component _ _).trans ((hu _ _).trans (by norm_num))
  choose a ha using fun l ↦ resolve hD hw hs hv l
  let b : I → ℂ := fun i ↦ ⟨a true i/4, a false i/4⟩
  refine ⟨b,fun i ↦ both ?_ ?_,fun j ↦ cross_bound _ _ (Nat.cast_nonneg _) ?_⟩
  · change |a true i/4| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : 0 < (4:ℝ))]
    exact div_le_div_of_nonneg_right ((ha true).1 i) (by norm_num)
  · change |a false i/4| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : 0 < (4:ℝ))]
    exact div_le_div_of_nonneg_right ((ha false).1 i) (by norm_num)
  intro l e
  have he (i : I) : 4 * part l ((v-b) i) = 4 * part l (v i) - a l i := by
    cases l <;> simp [part,b] <;> ring
  simp only [he]
  exact (ha l).2 (e,j)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseClipping
