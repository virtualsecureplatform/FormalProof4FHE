import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import FormalProof4FHE.LWE.GSWOneCircularNativeLevelMixture

/-! # Power weights on a Hamming level -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLevel
open Prediction
open NativeMoment (ones ones_le level_card central_bound)

section

theorem pair_bound {r x y : ℝ} (hr : 0 ≤ r) (hl : r ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^r + y^r ≤ 2^(1-r) * (x+y)^r := by
  have h := (Real.concaveOn_rpow hr hl).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1/2*x + 1/2*y = (x+y)/2 by ring,Real.div_rpow (by linarith) (by norm_num)] at h
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one,
    div_mul_eq_mul_div, mul_div_assoc]
  linarith

theorem near_one {δ x : ℝ} (hd : 0 ≤ δ) (hl : 2*δ ≤ 1) (hx : 0 ≤ x) :
    x^(1-δ) ≤ x+2*δ*(Real.sqrt x-x) := by
  rcases hx.eq_or_lt with e|e
  · rw [← e,Real.zero_rpow (by linarith : 1-δ ≠ 0),Real.sqrt_zero]
    simp
  have h := (convexOn_rpow_left e).2 (Set.mem_univ (1:ℝ)) (Set.mem_univ (1/2:ℝ))
    (by linarith : 0 ≤ 1-2*δ) (by linarith : 0 ≤ 2*δ) (by ring)
  simp only [smul_eq_mul,Real.rpow_one,← Real.sqrt_eq_rpow,
    show (1-2*δ)*1 + 2*δ*(1/2) = 1-δ by ring] at h
  linarith

theorem fine_pair {δ x y : ℝ} (hd : 0 ≤ δ) (hl : 2*δ ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=1) :
    x^(1-δ) + y^(1-δ) ≤ 1+4*δ*Real.sqrt (min x y) := by
  have h₁ := near_one hd hl hx
  have h₂ := near_one hd hl hy
  have hxy : Real.sqrt x - x + (Real.sqrt y - y) ≤ 2*Real.sqrt (min x y) := by
    have hv : Real.sqrt x ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩)
    have hw : Real.sqrt y ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩)
    rcases le_total x y with h|h
    · rw [min_eq_left h]
      nlinarith [Real.sqrt_nonneg x]
    rw [min_eq_right h]
    nlinarith [Real.sqrt_nonneg y]
  linarith [mul_le_mul_of_nonneg_left hxy hd]

theorem lower {δ x : ℝ} (hd : 0 ≤ δ) (hl : 2*δ ≤ 1) (hx : 0 ≤ x) (hu : x ≤ 1) :
    x ≤ x^(1-δ) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (by linarith : 1-δ ≠ 0)]
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge h hu (by linarith : 1-δ ≤ 1)

end

/-! ## Renormalization and the amount of fair randomness retained -/

section

variable {I : Type} [Fintype I]
local notation "L" => I → Bool
local notation "Weights" => I → Bool → ℝ
local notation "sz" => Fintype.card I

noncomputable def mass (δ : ℝ) (p : Weights) (i : I) : ℝ :=
  p i true ^ (1-δ) + p i false ^ (1-δ)

noncomputable def tilted (δ : ℝ) (p : Weights) (i : I) (x : Bool) : ℝ :=
  (p i x) ^ (1-δ) / mass δ p i

noncomputable def light (p : Weights) (i : I) : ℝ := min (p i true) (p i false)

variable {δ : ℝ} {p : I → Bool → ℝ}

omit [Fintype I] in
theorem light_nonneg (h : Normal p) (i : I) : 0 ≤ light p i :=
  le_min (h.1 _ _) (h.1 _ _)

omit [Fintype I] in
theorem Normal.bound (h : Normal p) (i : I) (x : Bool) : p i x ≤ 1 := by
  cases x <;> linarith [h.1 i false,h.1 i true,h.2 i]

omit [Fintype I] in
theorem range_mass (hd : 0 ≤ δ) (hl : 2*δ ≤ 1) (h : Normal p) (i : I) :
    mass δ p i ∈ Set.Icc (1:ℝ) 2 := by
  constructor
  · conv_lhs => rw [← h.2 i]
    exact add_le_add (lower hd hl (h.1 _ _) (h.bound _ _)) (lower hd hl (h.1 _ _) (h.bound _ _))
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact add_le_add (Real.rpow_le_one (h.1 _ _) (h.bound _ _) (by linarith))
    (Real.rpow_le_one (h.1 _ _) (h.bound _ _) (by linarith))

omit [Fintype I] in
theorem tilt_normal (hd : 0 ≤ δ) (hl : 2*δ ≤ 1) (h : Normal p) :
    Normal (tilted δ p) := by
  have hu (i) := lt_of_lt_of_le zero_lt_one (range_mass hd hl h i).1
  refine ⟨fun i x ↦ div_nonneg (Real.rpow_nonneg (h.1 _ _) _) (hu _).le,fun i ↦ ?_⟩
  unfold tilted
  rw [← add_div]
  exact div_self (hu _).ne'

omit [Fintype I] in
theorem tilt_retain (hd : 0 ≤ δ) (hl : 2*δ ≤ 1) (h : Normal p) (i : I) :
    light p i ≤ amount (tilted δ p) i := by
  have hm := range_mass hd hl h i
  have hu (x : Bool) : p i x ≤ 2*tilted δ p i x := by
    rw [tilted,← mul_div_assoc,le_div_iff₀ (by linarith [hm.1])]
    have hq := lower hd hl (h.1 i x) (h.bound i x)
    nlinarith [mul_le_mul_of_nonneg_left hm.2 (h.1 i x)]
  unfold light amount
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact min_le_min (hu true) (hu false)

theorem factor (hd : 0 ≤ δ) (hl : 2*δ ≤ 1) (h : Normal p) (x : L) :
    (∏ i, (p i (x i))^(1-δ)) = (∏ i, mass δ p i) * law (tilted δ p) x := by
  rw [law,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [tilted,mul_div_cancel₀ _ (by linarith [(range_mass hd hl h i).1] : mass δ p i ≠ 0)]

theorem total_mass (hd : 0 ≤ δ) (hl : 2*δ ≤ 1) (h : Normal p) :
    (∏ i, mass δ p i) ≤ (2:ℝ)^(δ*(sz:ℝ)) := by
  rw [Real.rpow_mul_natCast (by norm_num),← Finset.card_univ (α := I),← Finset.prod_const ((2:ℝ)^δ)]
  apply Finset.prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (range_mass hd hl h i).1)
  intro i _
  have he := pair_bound (r := 1-δ) (by linarith) (by linarith) (h.1 i true) (h.1 i false)
  simpa only [mass,h.2 i,Real.one_rpow,mul_one,sub_sub_cancel] using he

theorem light_sum (h : Normal p) :
    (∑ i, Real.sqrt (light p i))^2 ≤ (sz:ℝ)*(∑ i, light p i) := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I ↦ (1:ℝ))
    (fun i ↦ Real.sqrt (light p i))
  simpa [Real.sq_sqrt (light_nonneg h _)] using hh

theorem half_exp {s : ℝ} (hs : 2*s ≤ 1) : Real.exp s ≤ 2 := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by norm_num)
  rw [sq,← Real.exp_add]
  exact (Real.exp_le_exp.mpr (by linarith : s+s ≤ 1)).trans
    (Real.exp_one_lt_three.le.trans (by norm_num))

theorem fine_mass (hd : 0 ≤ δ) (hl : 2*δ ≤ 1) (h : Normal p)
    (hb : (8*δ)^2 * ((sz:ℝ) * ∑ i, light p i) ≤ 1) :
    (∏ i, mass δ p i) ≤ 2 := by
  have hs := (mul_le_mul_of_nonneg_left (light_sum h) (sq_nonneg (8*δ))).trans hb
  rw [← mul_pow] at hs
  calc
    _ ≤ ∏ i, Real.exp (4*δ*Real.sqrt (light p i)) := by
      apply Finset.prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (range_mass hd hl h i).1)
      intro i _
      refine (fine_pair hd hl (h.1 _ _) (h.1 _ _) (h.2 i)).trans ?_
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum,← Finset.mul_sum]
      apply half_exp
      nlinarith [sq_nonneg (8*δ*(∑ i, Real.sqrt (light p i))-1)]

end

/-! ## A uniform bound on the mass of a weighted Boolean level -/

section

variable {I : Type} [Fintype I]
local notation "L" => I → Bool
local notation "sz" => Fintype.card I

theorem probability {p : I → Bool → ℝ} (h : Normal p) (c : ℕ) :
    ∑ x, law p x * hit c x ≤ 1 := by
  refine le_trans ?_ (total h).le
  exact Finset.sum_le_sum fun x _ ↦ mul_le_of_le_one_right (law_nonneg h x)
    (by unfold hit; split <;> norm_num)

theorem sparse_scale {a m : ℕ} {δ s : ℝ} (hm : 0 < m)
    (hδ : δ*(m:ℝ) = a) (hs : s ≤ ((2:ℝ)^a)^2)
    (hb : (8*a*2^a)^2 ≤ m) :
    (8*δ)^2 * ((m:ℝ)*s) ≤ 1 := by
  have ht : (8*(a:ℝ)*2^a)^2 ≤ m := by exact_mod_cast hb
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < m by positivity)
  calc
    _ = (8*(δ*(m:ℝ)))^2 * s := by ring
    _ ≤ (8*(a:ℝ))^2 * ((2:ℝ)^a)^2 := by
      rw [hδ]
      exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ _ := by rw [one_mul,← mul_pow]; exact ht

/-- A uniform bound on the weighted mass of a fixed Hamming level.
The coordinates can have different biases, including deterministic bits. -/
theorem weighted {a : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (hl : 2*δ ≤ 1)
    (hm : 0 < sz) (hδ : δ*(sz:ℝ) = a) (hb : (8*a*2^a)^2 ≤ sz)
    {p : I → Bool → ℝ} (h : Normal p) (c : ℕ) :
    (∑ x : L, (∏ i, (p i (x i))^(1-δ)) * hit c x) ≤ 2 := by
  simp_rw [factor hd hl h,mul_assoc,← Finset.mul_sum]
  have hh := tilt_normal hd hl h
  have hz : 0 ≤ ∏ i, mass δ p i :=
    Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (range_mass hd hl h i).1
  rcases le_total (∑ i, light p i) (((2:ℝ)^a)^2) with hu|hu
  · exact (mul_le_of_le_one_right hz (probability hh c)).trans
      (fine_mass hd hl h (sparse_scale hm hδ hu hb))
  have hq := total_mass hd hl h
  rw [hδ,Real.rpow_natCast] at hq
  have hc := (pow_le_pow_left₀ hz hq 2).trans
    (hu.trans (Finset.sum_le_sum fun i _ ↦ tilt_retain hd hl h i))
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by norm_num)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
    ((concentration hh c).trans (by norm_num))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLevel
