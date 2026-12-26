import FormalProof4FHE.LWE.GSWOneCircularPivotSpectrumMatrix

/-! # Bounding a fractional moment by a polynomial of degree six -/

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

/-! ## A polynomial upper bound for the eighth root -/

section

/-- Degree five expansion at one of the eighth root. Its eighth power
majorizes x throughout the unit interval. -/
noncomputable def major (x : ℝ) :=
  1 - (32768*(1-x) + 14336*(1-x)^2 + 8960*(1-x)^3 +
    6440*(1-x)^4 + 4991*(1-x)^5) / 262144

noncomputable def slope (x : ℝ) :=
  (32768 + 28672*(1-x) + 26880*(1-x)^2 + 25760*(1-x)^3 + 24955*(1-x)^4) / 262144

theorem positive {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : 0 < major x := by
  have he (d : ℕ) : (1-x)^d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold major
  linarith [he 2,he 3,he 4,he 5]

theorem derivative (x : ℝ) : HasDerivAt major (slope x) x := by
  have ht := (hasDerivAt_id' x).const_sub 1
  have hs := ((((ht.const_mul 32768).add ((ht.pow 2).const_mul 14336)).add
    ((ht.pow 3).const_mul 8960)).add ((ht.pow 4).const_mul 6440)).add
    ((ht.pow 5).const_mul 4991)
  convert (hs.div_const 262144).const_sub 1 using 1
  · rfl
  · unfold slope
    norm_num
    ring

theorem lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : x ≤ major x ^ 8 := by
  let f (u : ℝ) := u / major u^8
  have hd (u : ℝ) (hh : u ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt f (major u^7 * (194649*(1-u)^5 / 262144) / (major u^8)^2) u := by
    have hp := positive hh.1 hh.2
    have he := (hasDerivAt_id' u).div ((derivative u).pow 8)
      (show (major^8) u ≠ 0 from pow_ne_zero _ hp.ne')
    convert he using 1
    · simp only [Pi.pow_apply,one_mul]
      norm_num
      have ha : major u - u*(8*slope u) = 194649*(1-u)^5 / 262144 := by
        unfold major slope
        ring
      rw [← ha]
      ring
  have hm : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).hasDerivWithinAt)
    intro u hu
    have hh : u ∈ Set.Icc (0:ℝ) 1 := interior_subset hu
    have hp := positive hh.1 hh.2
    have hs := sub_nonneg.mpr hh.2
    positivity
  have he := hm (show x ∈ Set.Icc (0:ℝ) 1 from ⟨hx,hu⟩) (Set.right_mem_Icc.mpr zero_le_one) hu
  rw [show f 1 = 1 by norm_num [f,major]] at he
  exact (div_le_one (pow_pos (positive hx hu) 8)).mp he

end

/-! ## A product majorant from the first six moments of a character -/

section

variable {n : ℕ}
local notation "K" => Bits n

open WalshProduct (product_mean coin coin_nonneg coin_sum moment_exact factor_sq)
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G

noncomputable def tilt (z : ℂ) (b : Bool) := major (coin z b)
noncomputable def loadAt (z : ℂ) := ∑ b, coin z b * tilt z b
noncomputable def cost : ℝ := 95712/100000

theorem coin_le {z : ℂ} (hz : ‖z‖ = 1) (b : Bool) : coin z b ≤ 1 := by
  rw [← coin_sum hz]
  exact Finset.single_le_sum (fun i _ ↦ coin_nonneg _ i) (Finset.mem_univ b)

theorem tilt_pos {z : ℂ} (hz : ‖z‖ = 1) (b : Bool) : 0 < tilt z b :=
  positive (coin_nonneg z b) (coin_le hz b)

theorem expand (x : ℝ) :
    x * major x =
      (194649*x^1+139035*x^2-129766*x^3+84630*x^4-31395*x^5+4991*x^6)/262144 := by
  unfold major
  ring

theorem entry (χ : Dual) (ho : 6 < addOrderOf χ) (b : Bool) :
    (𝔼 x, coin (χ x) b * tilt (χ x) b) ≤ cost / 2 := by
  simp only [tilt,expand,← Finset.expect_div,Finset.expect_add_distrib,
    Finset.expect_sub_distrib,← Finset.mul_expect]
  rw [moment_exact (show 1 < addOrderOf χ by omega),moment_exact (show 2 < addOrderOf χ by omega),
    moment_exact (show 3 < addOrderOf χ by omega),moment_exact (show 4 < addOrderOf χ by omega),
    moment_exact (show 5 < addOrderOf χ by omega),moment_exact ho]
  norm_num [Nat.centralBinom,Nat.choose,cost]

theorem coin_mean (χ : Dual) (ho : 6 < addOrderOf χ) :
    (𝔼 x, loadAt (χ x)) ≤ cost := by
  simp only [loadAt,Fintype.sum_bool,Finset.expect_add_distrib]
  linarith [entry χ ho true,entry χ ho false]

noncomputable def weight (z : Fin n → ℂ) (w : K) := ∏ i, tilt (z i) (w i)
noncomputable def total (z : Fin n → ℂ) := ∑ w, ‖factor z w‖^2 * weight z w

theorem weight_pos (χ : Dual) (T : Rows) (w : K) : 0 < weight (χ ∘ T) w :=
  Finset.prod_pos fun i _ ↦ tilt_pos (χ.norm_apply (T i)) (w i)

theorem factor_le (χ : Dual) (T : Rows) (w : K) :
    ‖factor (χ ∘ T) w‖^2 ≤ weight (χ ∘ T) w ^ 8 := by
  rw [factor_sq,weight,← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ coin_nonneg _ _) (fun i _ ↦
    lower (coin_nonneg _ _) (coin_le (χ.norm_apply (T i)) (w i)))

theorem total_eq (z : Fin n → ℂ) : total z = ∏ i, loadAt (z i) := by
  simp only [total,weight,factor_sq,← Finset.prod_mul_distrib,loadAt]
  exact (Fintype.prod_sum (fun i b ↦ coin (z i) b * tilt (z i) b)).symm

theorem total_mean (χ : Dual) (ho : 6 < addOrderOf χ) :
    (𝔼 T : Rows, total (χ ∘ T)) ≤ cost^n := by
  simp only [total_eq,Function.comp_apply]
  rw [product_mean (fun (_ : Fin n) x ↦ loadAt (χ x)),Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  apply pow_le_pow_left₀ _ (coin_mean χ ho)
  exact Finset.expect_nonneg fun x _ ↦ Finset.sum_nonneg fun b _ ↦
    mul_nonneg (coin_nonneg _ _) (tilt_pos (χ.norm_apply x) b).le

end

end FormalProof4FHE.LWE.GSWOneCircular.PivotSpectrum
