import FormalProof4FHE.LWE.GSWOneCircularPhasePackingChoice

/-! # Products of approximations and residuals -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhasePacking
open PhaseClipping
open scoped ComplexConjugate

/-! ## Controlling products by the correlations within each group -/

section
variable {A J : Type} [Fintype A] [Nonempty A] [Fintype J]

theorem quadratic (f : A → ℝ) : (𝔼 a, f a)^2 ≤ 𝔼 a, (f a)^2 := by
  let m := 𝔼 a, f a
  have ht (a : A) : 2*m*f a - m^2 ≤ (f a)^2 := by nlinarith only [sq_nonneg (f a - m)]
  have hb := Finset.expect_le_expect (s := Finset.univ) fun a _ ↦ ht a
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,← Finset.mul_expect] at hb
  unfold m at hb
  linarith only [hb]

theorem square_bound (w : A → ℂ) (hw : ∀ a, ‖w a‖ ≤ 1) (f : A → ℂ) :
    ‖𝔼 a, w a * f a‖^2 ≤ 𝔼 a, ‖f a‖^2 := by
  have h : ‖𝔼 a, w a * f a‖ ≤ 𝔼 a, ‖f a‖ := by
    refine (norm_average _).trans (Finset.expect_le_expect fun a _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw a)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (quadratic _)

omit [Nonempty A] in
theorem gram (f : J → A → ℂ) :
    (𝔼 a, ‖𝔼 j, f j a‖^2) = (𝔼 j, 𝔼 l, 𝔼 a, f j a * conj (f l a)).re := by
  have he (a : A) : ‖𝔼 j, f j a‖^2 = (𝔼 j, 𝔼 l, f j a * conj (f l a)).re := by
    rw [← Complex.normSq_eq_norm_sq]
    simp_rw [← Finset.mul_expect,← Finset.expect_mul,← map_expect]
    rw [Complex.mul_conj,Complex.ofReal_re]
  simp_rw [he]
  rw [← Complex.re_expect, Finset.expect_comm]
  simp_rw [Finset.expect_comm (ι := A) (κ := J)]

theorem price (w : A → ℂ) (hw : ∀ a, ‖w a‖ ≤ 1) (f : J → A → ℂ) :
    ‖𝔼 j, 𝔼 a, w a * f j a‖^2 ≤ 𝔼 j, 𝔼 l, ‖𝔼 a, f j a * conj (f l a)‖ := by
  rw [Finset.expect_comm]
  simp_rw [← Finset.mul_expect]
  refine (square_bound w hw (fun a ↦ 𝔼 j, f j a)).trans ?_
  rw [gram f]
  exact (Complex.re_le_norm _).trans ((norm_average _).trans
    (Finset.expect_le_expect fun j _ ↦ norm_average _))

end

section
variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I]
local notation "V" => G → I → ℂ

noncomputable def row (u : V) (f : ℂ) (a : G → I) := f * ∏ g, u g (a g)

theorem product (u w : V) (b c : ℂ) :
    (𝔼 a, row u b a * conj (row w c a)) = (b*conj c) * ∏ g, cross (u g) (w g) := by
  simp only [row,map_mul,map_prod]
  unfold cross
  rw [← factor (fun g i ↦ u g i * conj (w g i)), Finset.mul_expect]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem product_le (u w : V) {b c : ℂ} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) {r : G → ℝ}
    (ht : ∀ g, ‖cross (u g) (w g)‖ ≤ r g) :
    ‖𝔼 a, row u b a * conj (row w c a)‖ ≤ ∏ g, r g := by
  rw [product,norm_mul,norm_mul,Complex.norm_conj,norm_prod]
  exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hc)).trans
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ ht i))

end

/-! ## Diagonal and distinct products of residuals -/

section
variable {X G I : Type}
local notation "Batch" => X → G → I → ℂ
local notation "Trial" => X × (G → I → ℂ)

variable [DecidableEq G]

noncomputable def mixed (v : Batch) (z : Trial) (H : Finset G) (g : G) : I → ℂ :=
  if g ∈ H then residue v z g else z.2 g

variable [Fintype I] [Nonempty I]

theorem bound_cross (u w : I → ℂ) (hu : ∀ i, ‖u i‖ ≤ 2) (hw : ∀ i, ‖w i‖ ≤ 2) :
    ‖cross u w‖ ≤ 4 := by
  refine (norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_mul (hu i) (hw i) (norm_nonneg _) (by norm_num)).trans (by norm_num)

variable {x : X → G → I → Fin 4} {v : X → G → I → ℂ} (hv : Select x v) {D m : ℕ}
    {z : Fin m → X × (G → I → ℂ)} (hz : Spaced v D z)

omit [Nonempty I] in
include hv hz in
theorem mixed_bound (j : Fin m) (H : Finset G) (g : G) (i : I) :
    ‖mixed v (z j) H g i‖ ≤ 2 := by
  unfold mixed
  split
  · exact two hv (hz.1 _) _ _
  · exact ((hz.1 j) _ _).trans (radius_lt.le.trans (by norm_num))

variable [Fintype G] {f : Fin m → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1)

include hv hz hf in
theorem diagonal (j : Fin m) (H : Finset G) :
    ‖𝔼 a, row (mixed v (z j) H) (f j) a *
      conj (row (mixed v (z j) H) (f j) a)‖ ≤ 4^(Fintype.card G) := by
  simpa using product_le (mixed v (z j) H) (mixed v (z j) H) (hf j) (hf j)
    (r := fun _ ↦ 4) (fun g ↦ bound_cross _ _
      (mixed_bound hv hz j H g) (mixed_bound hv hz j H g))

include hv hz hf in
theorem off {q : ℝ} (hq : 0 ≤ q) (hd : 14 ≤ (D:ℝ)*q) {j l : Fin m} (hne : j ≠ l)
    (H : Finset G) :
    ‖𝔼 a, row (mixed v (z j) H) (f j) a *
      conj (row (mixed v (z l) H) (f l) a)‖ ≤ 4^(Fintype.card G)*q^H.card := by
  have hd' : 0 < (D:ℝ) := lt_of_not_ge fun hn ↦ by
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hq]
  have h (g : G) :
      ‖cross (mixed v (z j) H g) (mixed v (z l) H g)‖ ≤ 4 * (if g ∈ H then q else 1) := by
    by_cases hg : g ∈ H
    · simp only [mixed,hg,ite_true]
      have hu := le_of_mul_le_mul_left ((hz.2 j l hne g).trans hd) hd'
      linarith
    simp only [hg,ite_false,mul_one]
    exact bound_cross _ _ (mixed_bound hv hz j H g) (mixed_bound hv hz l H g)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_ite_mem, Finset.univ_inter] using product_le _ _ (hf j) (hf l) h

include hv hz hf in
theorem decay (hm : 0 < m) {q : ℝ} (hq : 0 ≤ q) (hd : 14 ≤ (D:ℝ)*q)
    (H : Finset G) (w : (G → I) → ℂ) (hw : ∀ a, ‖w a‖ ≤ 1) :
    ‖𝔼 j, 𝔼 a, w a * row (mixed v (z j) H) (f j) a‖ ≤
      2^(Fintype.card G) * Real.sqrt (1/(m:ℝ) + q^H.card) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let u := fun j ↦ row (mixed v (z j) H) (f j)
  let b : ℝ := 4^(Fintype.card G)
  have h (j l : Fin m) : ‖𝔼 a, u j a * conj (u l a)‖ ≤
      (if j = l then b else 0) + b*q^H.card := by
    split
    · rename_i he
      subst l
      exact (diagonal hv hz hf j H).trans (le_add_of_nonneg_right (by unfold b; positivity))
    · rename_i he
      rw [zero_add]
      exact off hv hz hf hq hd he H
  have he (j : Fin m) : (𝔼 l, ‖𝔼 a, u j a * conj (u l a)‖) ≤ b/(m:ℝ) + b*q^H.card := by
    refine (Finset.expect_le_expect fun l _ ↦ h j l).trans ?_
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
      Finset.expect_eq_sum_div_card]
    simp
  apply le_of_sq_le_sq _ (by positivity)
  refine (price w hw u).trans ((Finset.expect_le Finset.univ_nonempty fun j _ ↦ he j).trans ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm, pow_mul]
  unfold b
  norm_num [mul_add,div_eq_mul_inv]

end

end FormalProof4FHE.LWE.GSWOneCircular.PhasePacking
