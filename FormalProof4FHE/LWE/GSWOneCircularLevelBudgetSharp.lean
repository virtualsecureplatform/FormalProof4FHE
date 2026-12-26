import FormalProof4FHE.LWE.GSWOneCircularNativeLevelTilt

/-! # A sharper bound on weighted Hamming levels -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelBudget
open NativeLevel

/-! ## Interpolating the mass of a biased Hamming level -/

section

variable {I : Type} [Fintype I]
local notation "sz" => Fintype.card I
variable {p : I → Bool → ℝ} {δ : ℝ} {a : ℕ}

theorem interpolate (a : ℕ) {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1) :
    Real.exp (x * (a / 2 : ℝ)) ≤ 1 + x * 2^a := by
  have he := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (a/2:ℝ))
    (sub_nonneg.mpr ht) hx (sub_add_cancel 1 x)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at he
  have hy : Real.exp (a / 2 : ℝ) ≤ 2^a := by
    rw [div_eq_mul_one_div,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (half_exp (by norm_num)) _
  exact he.trans (add_le_add (sub_le_self _ hx) (mul_le_mul_of_nonneg_left hy hx))

theorem bound (hd : 0 ≤ δ) (hl : 2*δ ≤ 1) (h : Normal p) :
    (∏ i, mass δ p i) ≤ Real.exp (4*δ*∑ i, Real.sqrt (light p i)) := by
  rw [Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (range_mass hd hl h i).1)
  intro i _
  refine (fine_pair hd hl (h.1 _ _) (h.1 _ _) (h.2 i)).trans ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

theorem cost (h : Normal p) (hb : (16*2^a)^2 ≤ sz) :
    (16 * (2:ℝ)^a) * (∑ i, Real.sqrt (light p i)) ≤
      Real.sqrt (∑ i, light p i) * (sz:ℝ) := by
  have hp := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ light_nonneg h i)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity)
  rw [mul_pow,mul_pow (Real.sqrt _),Real.sq_sqrt hp]
  exact (mul_le_mul (show (16*(2:ℝ)^a)^2 ≤ sz from by exact_mod_cast hb)
    (light_sum h) (sq_nonneg _) (by positivity)).trans (le_of_eq (by ring))

end

/-! ## Paying a square root of the total minority probability -/

section

variable {I : Type} [Fintype I]
local notation "sz" => Fintype.card I
variable {p : I → Bool → ℝ} {δ : ℝ} {a : ℕ}

theorem mass_le (hd : 0 ≤ δ) (hl : 2*δ ≤ 1) (hm : 0 < sz)
    (hδ : δ*(sz:ℝ) = a) (hb : (16*2^a)^2 ≤ sz) (h : Normal p) :
    (∏ i, mass δ p i) ≤ 1 + Real.sqrt (∑ i, light p i) / 2 := by
  let u := Real.sqrt (∑ i, light p i)
  let v := (2:ℝ) * 2^a
  have hv : 0 < v := by unfold v; positivity
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  rcases le_total u v with ht|ht
  · have he : 4*δ*(∑ i, Real.sqrt (light p i)) ≤ (u/v)*((a:ℝ)/2) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hv]
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (sz:ℝ))
      calc
        _ = δ*(sz:ℝ)/2 * (16*2^a*(∑ i, Real.sqrt (light p i))) := by unfold v; ring
        _ ≤ δ*(sz:ℝ)/2 * (u*(sz:ℝ)) :=
          mul_le_mul_of_nonneg_left (cost h hb) (by positivity)
        _ = _ := by rw [hδ]; ring
    refine (bound hd hl h).trans ((Real.exp_le_exp.mpr he).trans ?_)
    refine (interpolate a (div_nonneg hu hv.le) ((div_le_one hv).mpr ht)).trans ?_
    change 1+u/v*2^a ≤ 1+u/2
    apply add_le_add le_rfl
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hv (by norm_num)]
    unfold v
    exact le_of_eq (by ring)
  have he := total_mass hd hl h
  rw [hδ,Real.rpow_natCast] at he
  change 2 * (2:ℝ)^a ≤ u at ht
  exact he.trans (show (2:ℝ)^a ≤ 1 + u/2 by linarith)

end

/-! ## A uniform bound independent of the moment index outside the exponential -/

section

variable {I : Type} [Fintype I]
local notation "L" => I → Bool
local notation "sz" => Fintype.card I
variable {p : I → Bool → ℝ} {δ : ℝ} {a : ℕ}

/-- The old hypothesis still suffices for small values of a. For large
a the square root concentration bound cancels the entire extra cost. -/
theorem level (hd : 0 ≤ δ) (hl : 2*δ ≤ 1)
    (hm : 0 < sz) (hδ : δ*(sz:ℝ) = a)
    (hb : (8*a*2^a)^2 ≤ sz ∨ (16*2^a)^2 ≤ sz)
    (h : Normal p) (c : ℕ) :
    (∑ x : L, (∏ i, (p i (x i))^(1-δ)) * hit c x) ≤ 2 := by
  rcases hb with hb | hb
  · exact weighted hd hl hm hδ hb h c
  simp_rw [factor hd hl h,mul_assoc,← Finset.mul_sum]
  have hh := tilt_normal hd hl h
  let P := ∑ x, law (tilted δ p) x * hit c x
  have hp : 0 ≤ P := Finset.sum_nonneg fun i _ ↦ mul_nonneg (law_nonneg hh i)
    (by unfold hit; split <;> norm_num)
  have hu : Real.sqrt (∑ i, light p i) * P ≤ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by norm_num)
    rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ light_nonneg h i)]
    exact (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ tilt_retain hd hl h i)
      (sq_nonneg P)).trans ((concentration hh c).trans (by norm_num))
  refine (mul_le_mul_of_nonneg_right (mass_le hd hl hm hδ hb h) hp).trans ?_
  have hh' : P ≤ 1 := probability hh c
  linarith

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelBudget
