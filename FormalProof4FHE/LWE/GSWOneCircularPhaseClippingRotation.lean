import FormalProof4FHE.LWE.GSWOneCircularPhaseClippingBound

/-! # Four phases and a finite concentration bound -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseClipping

/-! ## A finite exponential estimate for independent coordinates -/

section
variable {I X : Type} [Fintype I] [Fintype X]

theorem factor [DecidableEq I] {K : Type} [Semifield K] [CharZero K] (f : I → X → K) :
    (𝔼 x : I → X, ∏ i, f i (x i)) = ∏ i, 𝔼 z, f i z := by
  simp only [Finset.expect_eq_sum_div_card,Finset.card_univ,Fintype.card_fun,
    Nat.cast_pow, Finset.prod_div_distrib,Fintype.prod_sum,Finset.prod_const]

variable [Nonempty X]

theorem one (f : X → ℝ) {t B : ℝ}
    (ht : 0 ≤ t) (hu : t*B ≤ 1) (hb : ∀ x, |f x| ≤ B) (hz : (𝔼 x, f x) = 0) :
    (𝔼 x, Real.exp (t * f x)) ≤ Real.exp ((t*B)^2) := by
  have he (x : X) : Real.exp (t*f x) ≤ 1 + t*f x + (t*B)^2 := by
    have hs : |t*f x| ≤ t*B := by
      rw [abs_mul,abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (hb x) ht
    have hv := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at hv
    linarith only [hv,(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hs.trans hu))).2]
  refine (Finset.expect_le_expect fun x _ ↦ he x).trans ?_
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect, hz, Finset.expect_const
    Finset.univ_nonempty, mul_zero, add_zero]
  linarith only [Real.add_one_le_exp ((t*B)^2)]

theorem exponential [DecidableEq I] (f : I → X → ℝ) {t B : ℝ}
    (ht : 0 ≤ t) (hu : t*B ≤ 1) (hb : ∀ i x, |f i x| ≤ B)
    (hz : ∀ i, (𝔼 x, f i x) = 0) :
    (𝔼 x : I → X, Real.exp (t * ∑ i, f i (x i))) ≤
      Real.exp ((Fintype.card I:ℝ) * (t*B)^2) := by
  simp only [Finset.mul_sum,Real.exp_sum]
  rw [factor (fun i x ↦ Real.exp (t*f i x))]
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ ↦ Finset.expect_nonneg fun x _ ↦ Real.exp_pos (t * f i x) |>.le)
    (fun i _ ↦ one (f i) ht hu (hb i) (hz i))
  simpa only [Finset.prod_const,Finset.card_univ,Real.exp_nat_mul] using h

noncomputable def flag (p : Prop) : ℝ := if p then 1 else 0

theorem tail [DecidableEq I] [Nonempty I] (f : I → X → ℝ) {t B : ℝ}
    (ht : 0 ≤ t) (hu : t*B ≤ 1) (hb : ∀ i x, |f i x| ≤ B)
    (hz : ∀ i, (𝔼 x, f i x) = 0) (a : ℝ) :
    (𝔼 x : I → X, flag (a < 𝔼 i, f i (x i))) ≤
      Real.exp ((Fintype.card I:ℝ) * ((t*B)^2 - t*a)) := by
  have hi (x : I → X) :
      flag (a < 𝔼 i, f i (x i)) ≤ Real.exp (-((Fintype.card I:ℝ)*(t*a))) *
        Real.exp (t * ∑ i, f i (x i)) := by
    unfold flag
    split
    · rename_i h
      rw [Finset.expect_eq_sum_div_card,Finset.card_univ] at h
      have hn : 0 < (Fintype.card I:ℝ) := by positivity
      have hl := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hn).mp h).le ht
      rw [← Real.exp_add,Real.one_le_exp_iff]
      linarith only [hl]
    · positivity
  refine (Finset.expect_le_expect fun x _ ↦ hi x).trans ?_
  rw [← Finset.mul_expect]
  refine (mul_le_mul_of_nonneg_left (exponential f ht hu hb hz) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply le_of_eq
  congr 1
  ring

end

/-! ## Four rotations with arbitrary erasures -/

section

noncomputable def phase (x : Fin 4) : ℂ := Complex.I ^ x.val

theorem phase_unit (x : Fin 4) : ‖phase x‖ = 1 := by simp [phase]

noncomputable def part (l : Bool) (z : ℂ) : ℝ := if l then z.re else z.im

noncomputable def cap (l : Bool) (p : ℝ) (x : Fin 4) :=
  max (4 * p * part l (phase x)) 0 - |p|

theorem cap_mean (l : Bool) (p : ℝ) : (𝔼 x, cap l p x) = 0 := by
  have he : phase 3 = -Complex.I := by
    change Complex.I ^ 3 = _
    rw [pow_succ,Complex.I_sq,neg_one_mul]
  have h₀ : phase 0 = 1 := pow_zero _
  have h₁ : phase 1 = Complex.I := pow_one _
  have h₂ : phase 2 = -1 := Complex.I_sq
  rw [Finset.expect_eq_sum_div_card, Fin.sum_univ_four]
  cases l <;> simp [cap,part,h₀,h₁,h₂,he] <;>
    cases le_total 0 p with
    | inl hp =>
      simp [abs_of_nonneg hp,max_eq_left (show 0 ≤ 4*p by linarith),
        max_eq_right (show -(4*p) ≤ 0 by linarith)]
      ring
    | inr hp =>
      simp [abs_of_nonpos hp,max_eq_left (show 0 ≤ -(4*p) by linarith),
        max_eq_right (show 4*p ≤ 0 by linarith)]
      ring

theorem component (l : Bool) (z : ℂ) : |part l z| ≤ ‖z‖ := by
  cases l
  · exact Complex.abs_im_le_norm z
  · exact Complex.abs_re_le_norm z

theorem cap_bound (l : Bool) (p : ℝ) (x : Fin 4) : |cap l p x| ≤ 3*|p| := by
  have hu : |part l (phase x)| ≤ 1 := (component l _).trans (phase_unit x).le
  have hv := mul_le_mul_of_nonneg_left hu (abs_nonneg (4*p))
  rw [← abs_mul,abs_mul 4 p,abs_of_pos (by norm_num : 0 < (4:ℝ)),mul_one] at hv
  rw [cap, abs_le]
  constructor
  · linarith [abs_nonneg p, le_max_right (4 * p * part l (phase x)) 0]
  have hm : max (4*p*part l (phase x)) 0 ≤ 4*|p| :=
    max_le ((le_abs_self _).trans hv) (by positivity)
  linarith

theorem dominates (l : Bool) (p : ℝ) (x : Fin 4) (z : ℂ) (hz : z = 0 ∨ z = phase x) :
    p * (4 * part l z) - |p| ≤ cap l p x := by
  unfold cap
  refine sub_le_sub ?_ le_rfl
  rcases hz with rfl | rfl
  · simp [part]
  · rw [← mul_assoc,mul_comm p]
    exact le_max_left _ _
noncomputable def loss (N D : ℕ) := Real.exp (-(N:ℝ) / (14400 * D^2))

theorem fixed {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {D : ℕ} (hD : 0 < D) (l : Bool) (p : I → ℝ)
    (hp : ∀ i, |p i| ≤ (D:ℝ)^2 * 5) :
    (𝔼 x : I → Fin 4, flag ((D:ℝ)/4 < 𝔼 i, cap l (p i) (x i))) ≤
      loss (Fintype.card I) D := by
  let d : ℝ := D
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast Nat.succ_le_of_lt hD
  have hd' : 0 < d := by linarith
  let t := 1/(1800*d^3)
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t * (15*d^2) ≤ 1 := by
    unfold t
    field_simp
    nlinarith
  have hb (i : I) (x : Fin 4) : |cap l (p i) x| ≤ 15*d^2 := by
    refine (cap_bound l _ _).trans ?_
    change 3*|p i| ≤ 15*(D:ℝ)^2
    linarith only [hp i]
  refine (tail (fun i ↦ cap l (p i)) ht hu hb (fun i ↦ cap_mean _ _) (d/4)).trans ?_
  unfold loss t
  apply le_of_eq
  congr 1
  change _ = -(Fintype.card I:ℝ) / (14400 * d^2)
  field_simp
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseClipping
