import FormalProof4FHE.LWE.GSWOneCircularOrientationEntropyCenter

/-! # Exponential moments of the information in the Walsh index -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.OrientationEntropy
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct (coin coin_nonneg coin_sum moment_exact product_mean factor_sq
  energy factor signal)
open Real (log exp)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open ProjectionCells (response)
open OrientationBudget (rounds ratio)

/-! ## Uniform exponential control of both entropy tails -/

section

variable {n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ

theorem quadratic (x : ℝ) : exp x ≤ 1+x + x^2*exp |x| := by
  have ha : exp x - 1 ≤ x * exp x := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
    linarith
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    linarith [mul_le_mul_of_nonneg_left ha h]
  have hb : 1 ≤ exp |x| := Real.one_le_exp (abs_nonneg _)
  have hc := mul_le_mul_of_nonpos_left (Real.add_one_le_exp x) h
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg x)]

theorem suppress {y t : ℝ} (hy : 0 ≤ y) (ht : |t| ≤ 1/2) :
    exp (-y) * ((t*y)^2*exp |t*y|) ≤ 16*t^2 := by
  have he : y ≤ 4*exp (y/4) := by linarith [Real.add_one_le_exp (y/4)]
  have hu : y^2 ≤ 16*exp (y/2) := by
    apply (pow_le_pow_left₀ hy he 2).trans_eq
    rw [mul_pow,sq (exp _),← Real.exp_add,show y/4+y/4 = y/2 by ring]
    norm_num
  rw [abs_mul,abs_of_nonneg hy]
  calc
    _ = (t^2*exp (-y + |t| * y))*y^2 := by rw [Real.exp_add]; ring
    _ ≤ (t^2*exp (-y + |t| * y))*(16*exp (y/2)) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = (16*t^2)*exp (-y + |t| * y + y/2) := by simp only [Real.exp_add]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [mul_le_mul_of_nonneg_right ht hy]))

theorem mgf {x t : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (ht : |t| ≤ 1/2) :
    x * exp (t * (-log x)) ≤ x + t*(x * (-log x)) + 16*t^2 := by
  rcases eq_or_lt_of_le hx with h|h
  · rw [← h]
    simp
    positivity
  have he := suppress (neg_nonneg.mpr (Real.log_nonpos h.le hu)) ht
  rw [neg_neg,Real.exp_log h] at he
  linarith only [he,mul_le_mul_of_nonneg_left (quadratic (t * (-log x))) h.le]

noncomputable def moment (t : ℝ) (z : ℂ) :=
  ∑ b, coin z b * exp (t * (-log (coin z b)))

theorem two_terms {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : |t| ≤ 1/2) :
    moment t z ≤ 1 + t * loss z + 32*t^2 := by
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun b _ ↦ mgf (coin_nonneg z b) (PivotSpectrum.coin_le hz b) ht)).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,coin_sum hz,← Finset.mul_sum,loss,
    Fintype.sum_bool (fun _ ↦ 16*t^2)]
  ring

theorem moment_le (χ : Dual) {m : ℕ} (ho : m+1 < addOrderOf χ)
    {t : ℝ} (ht : |t| ≤ 1/2) :
    (𝔼 x, moment t (χ x)) ≤ exp (t*center m + |t| * (2/(m+1:ℝ)) + 32*t^2) := by
  refine (Finset.expect_le_expect (fun x _ ↦ two_terms (χ.norm_apply x) ht)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,← Finset.mul_expect,
    Finset.expect_const Finset.univ_nonempty,Finset.expect_const Finset.univ_nonempty]
  have he := mul_le_mul_of_nonneg_left (entropy χ m ho) (abs_nonneg t)
  rw [← abs_mul] at he
  exact le_trans (by linarith only [(le_abs_self _).trans he]) (Real.add_one_le_exp _)

end

/-! ## Moments of the product distribution on Walsh indices -/

section

variable {n : ℕ}
local notation "K" => Bits n

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G

noncomputable def info (z : Fin n → ℂ) (w : K) := ∑ i, -log (coin (z i) (w i))

theorem amplitude (z : Fin n → ℂ) (w : K) (h : 0 < ‖factor z w‖) :
    ‖factor z w‖ = exp (-info z w/2) := by
  have hp : ∏ i, coin (z i) (w i) ≠ 0 := by rw [← factor_sq]; positivity
  apply (sq_eq_sq₀ h.le (Real.exp_pos _).le).mp
  rw [factor_sq,sq (exp _),← Real.exp_add,add_halves,info,Finset.sum_neg_distrib,neg_neg,
    ← Real.log_prod (Finset.prod_ne_zero_iff.mp hp),Real.exp_log]
  rw [← factor_sq]
  positivity

theorem unit (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ∑ w, ‖factor z w‖^2 = 1 := by
  simp only [factor_sq]
  rw [← Fintype.prod_sum (fun i b ↦ coin (z i) b)]
  exact Finset.prod_eq_one fun i _ ↦ coin_sum (hz i)

noncomputable def momentN (t : ℝ) (z : Fin n → ℂ) :=
  ∑ w, ‖factor z w‖^2 * exp (t * info z w)

theorem momentN_eq (t : ℝ) (z : Fin n → ℂ) :
    momentN t z = ∏ i, moment t (z i) := by
  simp only [momentN,info,Finset.mul_sum,Real.exp_sum,factor_sq,← Finset.prod_mul_distrib,moment]
  exact (Fintype.prod_sum (fun i b ↦ coin (z i) b * exp (t * (-log (coin (z i) b))))).symm

theorem product_bound (χ : Dual) {m : ℕ} (ho : m+1 < addOrderOf χ)
    {t : ℝ} (ht : |t| ≤ 1/2) :
    (𝔼 T : Rows, momentN t (χ ∘ T)) ≤
      exp (n * (t*center m + |t| * (2/(m+1:ℝ)) + 32*t^2)) := by
  simp only [momentN_eq,Function.comp_apply]
  rw [product_mean (fun (_ : Fin n) x ↦ moment t (χ x)),Finset.prod_const,
    Finset.card_univ,Fintype.card_fin, Real.exp_nat_mul]
  apply pow_le_pow_left₀ _ (moment_le χ ho ht)
  exact Finset.expect_nonneg fun x _ ↦ Finset.sum_nonneg fun b _ ↦
    mul_nonneg (coin_nonneg _ _) (Real.exp_pos _).le

end

/-! ## An exponential bound on both information tails -/

section

variable {n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G

noncomputable def step (m : ℕ) : ℝ := 1/m

theorem step_bounds {m : ℕ} (hm : 2 ≤ m) :
    0 < step m ∧ step m ≤ 1/2 ∧ 2/(m+1:ℝ) ≤ 2 * step m := by
  have hh : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  unfold step
  rw [← mul_div_assoc,mul_one]
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) hh,
    div_le_div_of_nonneg_left (by norm_num) hp (by linarith)⟩

noncomputable def tilt (m n : ℕ) (t x : ℝ) :=
  exp (t*(x-n*center m)-40*n*t^2)

noncomputable def tilted (m : ℕ) (t : ℝ) (z : Fin n → ℂ) :=
  ∑ w, ‖factor z w‖^2 * tilt m n t (info z w)

theorem tilted_eq (m : ℕ) (t : ℝ) (z : Fin n → ℂ) :
    tilted m t z = momentN t z * exp (-t*n*center m-40*n*t^2) := by
  rw [tilted,momentN,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [mul_assoc,← Real.exp_add,tilt]
  congr 2
  ring

theorem tilted_bound (χ : Dual) {m : ℕ} (hm : 2 ≤ m) (ho : m+1 < addOrderOf χ)
    {t : ℝ} (ht : |t| = step m) :
    (𝔼 T : Rows, tilted m t (χ ∘ T)) ≤ exp (-6*n*step m^2) := by
  obtain ⟨hp,hu,he⟩ := step_bounds hm
  simp only [tilted_eq,← Finset.expect_mul]
  refine (mul_le_mul_of_nonneg_right (product_bound χ ho (ht.trans_le hu))
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,← sq_abs t,ht]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ)*step m by positivity)]

noncomputable def penalty (m n : ℕ) (x : ℝ) :=
  tilt m n (step m) x + tilt m n (-step m) x

noncomputable def excess (m : ℕ) (z : Fin n → ℂ) :=
  ∑ w, ‖factor z w‖^2 * penalty m n (info z w)

theorem excess_bound (χ : Dual) {m : ℕ} (hm : 2 ≤ m) (ho : m+1 < addOrderOf χ) :
    (𝔼 T : Rows, excess m (χ ∘ T)) ≤ 2 * exp (-6*n*step m^2) := by
  have hp := (step_bounds hm).1
  simp only [excess,penalty,mul_add,Finset.sum_add_distrib,Finset.expect_add_distrib,two_mul]
  exact add_le_add (tilted_bound χ hm ho (abs_of_pos hp))
    (tilted_bound χ hm ho ((abs_neg _).trans (abs_of_pos hp)))

end

end FormalProof4FHE.LWE.GSWOneCircular.OrientationEntropy
