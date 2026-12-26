import FormalProof4FHE.LWE.GSWOneCircularWalshStreamPrograms

/-! # Weighted character estimates for individual mask words -/

open scoped BigOperators Classical ComplexConjugate
namespace FormalProof4FHE.LWE.GSWOneCircular.WordRectangle

open Finset
open WalshMachine (series series_bound)
open WalshWindow (direction rescale unit shift_distance moments series_average shifted_moments)
open WalshProduct (product_mean norm_mean)

/-! ## Concentration of a character after observing one word -/

section

variable {G : Type} [AddCommGroup G] [Fintype G] {l a h : ℕ}
local notation "Dual" => AddChar G ℂ
local notation "Row" => G → ℝ

/-- The mean of one character, weighted by a possible answer about a word. -/
noncomputable def pulse (χ : Dual) (g : Row) := 𝔼 x, (g x:ℂ) * χ x

theorem pulse_le (χ : Dual) (g : Row) (hg : ∀ x, 0 ≤ g x) :
    ‖pulse χ g‖ ≤ 𝔼 x, g x := by
  refine (norm_mean _).trans_eq ?_
  refine expect_congr rfl fun x _ ↦ ?_
  rw [norm_mul,χ.norm_apply,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hg x)]

theorem moments_zero (χ : Dual) (ho : l < addOrderOf χ) : moments l χ = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have hn : (j+1) • χ ≠ 0 := by
    intro he
    exact (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (mem_range.mp hj) ho))
      (addOrderOf_le_of_nsmul_eq_zero (Nat.succ_pos _) he)
  simp_rw [← χ.nsmul_apply,AddChar.expect_eq_zero_iff_ne_zero.mpr hn,norm_zero]

theorem series_le (χ : Dual) (ho : l < addOrderOf χ) (d : ℂ) (hd : ‖d‖ = 1) :
    (𝔼 x, ‖series l (χ x * conj d)‖^2) ≤ l := by
  have h := series_average (fun x ↦ χ x * conj d)
    (fun _ ↦ by rw [norm_mul,Complex.norm_conj,hd,χ.norm_apply,one_mul]) (le_refl l)
  rw [shifted_moments χ hd,moments_zero χ ho] at h
  simpa using h

theorem along (c : ℂ) : (c * conj (direction c)).re = ‖c‖ := by
  have h := congrArg (fun z ↦ z * conj (direction c)) (rescale c)
  simp only [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,unit,one_pow,
    Complex.ofReal_one,mul_one] at h
  rw [← h,Complex.ofReal_re]

theorem distance (χ : Dual) (g : Row) :
    (𝔼 x, g x * ‖χ x - direction (pulse χ g)‖^2) =
      2*((𝔼 x, g x) - ‖pulse χ g‖) := by
  let d := direction (pulse χ g)
  have h (x : G) : g x * ‖χ x - d‖^2 =
      2 * (g x - ((g x:ℂ) * χ x * conj d).re) := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,χ.norm_apply,show ‖d‖ = 1 from unit _,mul_assoc (g x:ℂ)]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  change (𝔼 x, g x * ‖χ x - d‖^2) = _
  simp_rw [h]
  rw [← Finset.mul_expect,expect_sub_distrib,← Complex.re_expect,← Finset.expect_mul]
  exact congrArg (fun y ↦ 2*((𝔼 x, g x) - y)) (along _)

end

/-! ## Contraction for answers with enough probability -/

section

variable {G : Type} [AddCommGroup G] [Fintype G] {l : ℕ}
local notation "Dual" => AddChar G ℂ
local notation "Row" => G → ℝ

theorem weighted (χ : Dual) (ho : l < addOrderOf χ) (g : Row)
    (hg : ∀ x, 0 ≤ g x) (hu : ∀ x, g x ≤ 1) :
    (l:ℝ)^2 * (𝔼 x, g x) ≤ 2*l + 4*(l:ℝ)^4 * ((𝔼 x, g x) - ‖pulse χ g‖) := by
  let d := direction (pulse χ g)
  have hd : ‖d‖ = 1 := unit _
  have he (x : G) : (l:ℝ)^2 * g x ≤ 2*‖series l (χ x * conj d)‖^2 +
      2*(l:ℝ)^4 * (g x * ‖χ x-d‖^2) := by
    have hs := series_bound (z := χ x * conj d)
      (by rw [norm_mul,Complex.norm_conj,hd,χ.norm_apply,one_mul]) l
    rw [shift_distance hd] at hs
    linarith only [mul_le_mul_of_nonneg_right hs (hg x),
      mul_le_mul_of_nonneg_left (hu x) (sq_nonneg ‖series l (χ x * conj d)‖)]
  have ht := Finset.expect_le_expect (s := univ) fun x _ ↦ he x
  rw [← Finset.mul_expect,expect_add_distrib,← Finset.mul_expect,← Finset.mul_expect] at ht
  unfold d at ht
  rw [distance] at ht
  linarith only [ht,series_le χ ho _ (unit (pulse χ g))]

noncomputable def ratio (l : ℕ) := 1-1/((8*l^2:ℕ):ℝ)

theorem ratio_mem (hl : 0 < l) : 0 ≤ ratio l ∧ ratio l ≤ 1 := by
  have hp : (1:ℝ) ≤ (8*l^2:ℕ) := by exact_mod_cast Nat.succ_le_of_lt (by positivity : 0 < 8*l^2)
  exact ⟨sub_nonneg.mpr ((one_div_le_one_div_of_le (by norm_num) hp).trans_eq (by norm_num)),
    sub_le_self _ (by positivity)⟩

theorem shrink (χ : Dual) (ho : l < addOrderOf χ) (hl : 0 < l) (g : Row)
    (hg : ∀ x, 0 ≤ g x) (hu : ∀ x, g x ≤ 1) (hm : 4/(l:ℝ) ≤ 𝔼 x, g x) :
    ‖pulse χ g‖ ≤ ratio l * 𝔼 x, g x := by
  have he : (𝔼 x, g x) ≤ 8*(l:ℝ)^2 * ((𝔼 x, g x)-‖pulse χ g‖) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (l:ℝ)^2)
    have hh := (div_le_iff₀ (by positivity)).mp hm
    linarith only [weighted χ ho g hg hu,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg l)]
  unfold ratio
  push_cast
  field_simp
  linarith only [he]

end

end FormalProof4FHE.LWE.GSWOneCircular.WordRectangle
