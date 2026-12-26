import FormalProof4FHE.LWE.GSWOneCircularPivotSpectrumMoments

/-! # An absolute Walsh mass estimate at the half-length threshold -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PivotSpectrum
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open NativeSpan (mass applyRow matrix_kernel weighted)
open WalshProduct (energy factor signal)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open NativeWindow (prepare sample)
open OrientationResidual (residual)
open OrientationBudget (rounds ratio)

/-! ## Controlling the character sum by the absolute Walsh mass -/

section

variable {n : ℕ}
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ

open WalshProduct (product_mean coin coin_nonneg coin_sum moment_exact factor_sq)
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G

noncomputable def line : ℝ := 9574/10000

noncomputable def decay : ℝ := 4095/4096

def SmallSpectrum (f : Fn) := (∑ w, |coefficient f w|)^2 ≤ (2:ℝ)^(n/2)

theorem line_pos : 0 < line := by unfold line; norm_num

theorem decay_pos : 0 < decay := by unfold decay; norm_num

theorem split {p h u : ℝ} (hh : 0 ≤ h) (hu : 0 < u) (he : p^2 ≤ h^8) :
    p ≤ u^4 + Real.sqrt (p^2*h/u) := by
  rcases le_total h u with ht|ht
  · refine le_add_of_le_of_nonneg ?_ (Real.sqrt_nonneg _)
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [← pow_mul]
    exact he.trans (pow_le_pow_left₀ hh ht 8)
  refine le_add_of_nonneg_of_le (by positivity) (Real.le_sqrt_of_sq_le ?_)
  rw [le_div_iff₀ hu]
  gcongr

theorem energy_bound (χ : Dual) (T : Rows) (f : Fn) (hf : ∀ s, |f s| ≤ 1) (hs : SmallSpectrum f)
    {u : ℝ} (hu : 0 < u) :
    ‖signal χ T f‖^2 ≤ 2*((2:ℝ)^(n/2) * u^8 + total (χ ∘ T) / u) := by
  let A (w : K) := |coefficient f w|
  let p (w : K) := ‖factor (χ ∘ T) w‖
  let B (w : K) := p w^2 * weight (χ ∘ T) w / u
  have hb (w : K) : 0 ≤ B w :=
    div_nonneg (mul_nonneg (sq_nonneg _) (weight_pos χ T w).le) hu.le
  have he : ‖signal χ T f‖ ≤ (∑ w, A w)*u^4 + ∑ w, A w * Real.sqrt (B w) := by
    rw [WalshProduct.decomposition,Finset.sum_mul,← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_add]
    exact mul_le_mul_of_nonneg_left (split (weight_pos χ T w).le hu
      (factor_le χ T w)) (abs_nonneg _)
  have h₁ : ((∑ w, A w)*u^4)^2 ≤ (2:ℝ)^(n/2)*u^8 := by
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  have h₂ : (∑ w, A w * Real.sqrt (B w))^2 ≤ total (χ ∘ T) / u := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ A (fun w ↦ Real.sqrt (B w))).trans ?_
    simp only [Real.sq_sqrt (hb _)]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg (fun w _ ↦ hb w)) (energy f hf)).trans_eq
      (Finset.sum_div _ _ _).symm
  have hh (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ((hh _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)))

theorem line_bound (n : ℕ) : (2:ℝ)^(n/2)*(line^n)^8 ≤ decay^n := by
  have hl := line_pos
  have hd := decay_pos
  have ht : 2 * line^16 ≤ decay^2 := by norm_num [line,decay]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow,← pow_mul,← pow_mul,show 8*2=16 by decide,← pow_mul _ n 16,
    mul_comm n 16,pow_mul,← pow_mul _ n 2,mul_comm n 2,pow_mul decay,← pow_mul (2:ℝ)]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) ht n)
  rw [mul_pow,pow_mul line]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega : n/2*2 ≤ n)) (show 0 ≤ (line^16)^n by positivity)

end

/-! ## Half the secret length as a bound on the logarithm of the rank -/

section

variable {n : ℕ}
local notation "Fn" => Bits n → ℝ

open WalshProduct (product_mean coin coin_nonneg coin_sum moment_exact factor_sq)
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G

theorem average_square (χ : Dual) (ho : 6 < addOrderOf χ)
    (F : (Rows) → Fn) (hf : ∀ T s, |F T s| ≤ 1) (hs : ∀ T, SmallSpectrum (F T)) :
    (𝔼 T, ‖signal χ T (F T)‖)^2 ≤ 4*decay^n := by
  have hl := line_pos
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  refine (Finset.expect_le_expect (fun T _ ↦ energy_bound χ T (F T) (hf T) (hs T)
    (pow_pos hl n))).trans ?_
  rw [← Finset.mul_expect,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    ← Finset.expect_div]
  have hc : (𝔼 T : Rows, total (χ ∘ T)) / line^n ≤ decay^n := by
    refine (div_le_div_of_nonneg_right (total_mean χ ho) (by positivity)).trans ?_
    rw [← div_pow]
    exact pow_le_pow_left₀ (by unfold cost; positivity) (by norm_num [cost,line,decay]) _
  linarith only [line_bound n,hc]

theorem half : decay^4096 ≤ 1/2 := by
  have ht := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/4095) 4096
  have hb : 2 ≤ (1+1/4095:ℝ)^4096 := le_trans (by norm_num) ht
  have he : decay = (1+1/4095:ℝ)⁻¹ := by norm_num [decay]
  rw [he,inv_pow,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hb

theorem signal_mean (χ : Dual) (ho : 6 < addOrderOf χ)
    (F : (Rows) → Fn) (hf : ∀ T s, |F T s| ≤ 1) (hs : ∀ T, SmallSpectrum (F T))
    {u : ℕ} (hn : 8192*(u+1) ≤ n) :
    (𝔼 T, ‖signal χ T (F T)‖) ≤ (1/2:ℝ)^u := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  refine (average_square χ ho F hf hs).trans ?_
  have he := pow_le_pow_of_le_one decay_pos.le (by norm_num [decay])
    (show 4096*(u*2+2) ≤ n by omega)
  rw [pow_mul] at he
  have ha := he.trans (pow_le_pow_left₀ (pow_nonneg decay_pos.le _) half _)
  refine (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  rw [pow_add,pow_mul]
  ring

theorem compare {w h u : ℕ} (D : G → G) (hd : NativeCube.Representative h D)
    (hg : ∀ x : G, (2^w : ℕ) • x = 0) (J : (Rows) → G → Fn)
    (hh : 6 ≤ 2^h) (hn : 8192*(u+1) ≤ n)
    (hf : ∀ T z s, |J T z s| ≤ 1) (hs : ∀ T z, SmallSpectrum (J T z)) :
    |WalshBand.contrast D J| ≤ Fintype.card G * (1/2:ℝ)^u := by
  refine WalshProduct.comparison D hd hg _ (by positivity) ?_
  intro χ ho
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty (fun z _ ↦ signal_mean χ (hh.trans_lt ho)
    (fun T ↦ J T z) (fun T ↦ hf T z) (fun T ↦ hs T z) hn)

end

end FormalProof4FHE.LWE.GSWOneCircular.PivotSpectrum
