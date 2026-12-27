import FormalProof4FHE.LWE.GSWOneCircularLevelBudgetSharp

/-! # Parity and concentration for weighted Hamming levels -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelExact
open Prediction NativeLevel
open NativeMoment (ones)

/-! ## A Hamming level is contained in its parity class -/

section

variable {I : Type} [Fintype I]
local notation "L" => I → Bool
variable {p : I → Bool → ℝ} {δ : ℝ} {a : ℕ}

theorem parity (p : I → Bool → ℝ) (hp : ∀ i b, 0 ≤ p i b) (c : ℕ) :
    2 * (∑ x : L, law p x * hit c x) ≤
      (∏ i, (p i true + p i false)) + ∏ i, |p i true - p i false| := by
  let v := fun (i : I) (b : Bool) ↦ p i b * (-1:ℝ)^(if b then 1 else 0 : ℕ)
  have hv (x : L) : (∏ i, v i (x i)) = law p x * (-1:ℝ)^ones x := by
    simp only [v,Finset.prod_mul_distrib,law,ones,Finset.prod_pow_eq_pow_sum]
  have he : (∏ i, |p i true - p i false|) = |∑ x : L, law p x * (-1:ℝ)^ones x| := by
    simp_rw [← hv,← Fintype.prod_sum,Finset.abs_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.sum_bool,abs_sub_comm]
    simp [v,sub_eq_add_neg,add_comm]
  have hu : (∏ i, (p i true + p i false)) = ∑ x, law p x := by
    simpa only [Fintype.sum_bool,law] using Fintype.prod_sum p
  have hs (z : ℝ) : (-1:ℝ)^c * z ≤ |z| :=
    (le_abs_self _).trans_eq (by simp [abs_mul])
  rw [hu,he]
  refine le_trans ?_ (add_le_add le_rfl (hs _))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have hx : 0 ≤ law p x := Finset.prod_nonneg fun i _ ↦ hp _ _
  by_cases hm : ones x = c
  · rw [hm,hit,ite_eq_left hm]
    have hc : ((-1:ℝ)^c)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    nlinarith [congrArg (fun y ↦ law p x * y) hc]
  rw [hit,ite_eq_right hm]
  have hh := neg_abs_le ((-1:ℝ)^c * (law p x * (-1:ℝ)^ones x))
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,mul_one,abs_of_nonneg hx] at hh
  linarith

theorem parity_bound (h : Normal p) (c : ℕ) :
    2 * (∑ x, law p x * hit c x) ≤ 1 + Real.exp (-(∑ i, amount p i)) := by
  refine (parity p h.1 c).trans ?_
  simp only [h.2,Finset.prod_const_one,← Finset.sum_neg_distrib,Real.exp_sum]
  refine add_le_add le_rfl (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ ?_))
  refine le_trans ?_ (Real.add_one_le_exp _)
  unfold amount
  rcases le_total (p i true) (p i false) with ht|ht
  · rw [min_eq_left ht,abs_of_nonpos (sub_nonpos.mpr ht)]
    linarith [h.2 i]
  rw [min_eq_right ht,abs_of_nonneg (sub_nonneg.mpr ht)]
  linarith [h.2 i]

end

/-! ## Using the concentration loss to pay for tilting -/

section

variable {I : Type} [Fintype I]
local notation "sz" => Fintype.card I
local notation "L" => I → Bool
variable {p : I → Bool → ℝ} {δ : ℝ} {a : ℕ}

theorem mass_le (hd : 0 ≤ δ) (hl : 2*δ ≤ 1) (hm : 0 < sz)
    (hδ : δ*(sz:ℝ) = a) (hb : (16*2^(a+10))^2 ≤ sz) (h : Normal p) :
    (∏ i, mass δ p i) ≤ 1 + Real.sqrt (∑ i, light p i) / 2048 := by
  let u := Real.sqrt (∑ i, light p i)
  let v := (2048:ℝ) * 2^a
  have hv : 0 < v := by unfold v; positivity
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  rcases le_total u v with ht|ht
  · have he : 4*δ*(∑ i, Real.sqrt (light p i)) ≤ (u/v)*((a:ℝ)/2) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hv]
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (sz:ℝ))
      calc
        _ = δ*(sz:ℝ)/2 * (16*2^(a+10)*(∑ i, Real.sqrt (light p i))) := by
          unfold v
          rw [pow_add]
          ring
        _ ≤ δ*(sz:ℝ)/2 * (u*(sz:ℝ)) :=
          mul_le_mul_of_nonneg_left (LevelBudget.cost h hb) (by positivity)
        _ = _ := by rw [hδ]; ring
    refine (LevelBudget.bound hd hl h).trans ((Real.exp_le_exp.mpr he).trans ?_)
    refine (LevelBudget.interpolate a (div_nonneg hu hv.le) ((div_le_one hv).mpr ht)).trans ?_
    change 1+u/v*2^a ≤ 1+u/2048
    apply add_le_add le_rfl
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hv (by norm_num)]
    unfold v
    exact le_of_eq (by ring)
  have he := total_mass hd hl h
  rw [hδ,Real.rpow_natCast] at he
  change 2048 * (2:ℝ)^a ≤ u at ht
  exact he.trans (show (2:ℝ)^a ≤ 1 + u/2048 by linarith)

theorem offset {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1/(1+x) := by
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp x])

theorem gap {S P : ℝ} (hs : 1/65536 ≤ S)
    (hp : 2*P ≤ 1 + Real.exp (-S)) (hc : Real.sqrt S * P ≤ 2) (hu : P ≤ 1) :
    (1 + Real.sqrt S / 2048) * P ≤ 1 := by
  have hs' : 0 ≤ S := by linarith
  have he := hp.trans (add_le_add le_rfl (offset hs'))
  rcases le_total S 1 with hl|hl
  · have hy : Real.sqrt S ≤ 256 * S := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by nlinarith⟩
    have hv : 1/(1+S) ≤ 1-S/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg S]
  have hv : 1/(1+S) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

theorem moderate (hd : 0 ≤ δ) (hl : 2*δ ≤ 1) (hm : 0 < sz)
    (hδ : δ*(sz:ℝ) = a) (hb : (16*2^(a+10))^2 ≤ sz)
    (h : Normal p) (c : ℕ) (hs : 1/65536 ≤ ∑ i, light p i) :
    (∑ x : L, (∏ i, p i (x i) ^ (1-δ)) * hit c x) ≤ 1 := by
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
  refine (mul_le_mul_of_nonneg_right (mass_le hd hl hm hδ hb h) hp).trans
    (gap hs ?_ hu (probability hh c))
  exact (parity_bound hh c).trans (add_le_add le_rfl (Real.exp_le_exp.mpr
    (neg_le_neg (Finset.sum_le_sum fun i _ ↦ tilt_retain hd hl h i))))

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelExact
