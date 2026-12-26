import FormalProof4FHE.LWE.GSWOneCircularOrientationEntropyMoments

/-! # Bounds on central binomial coefficients and polynomial approximations -/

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

/-! ## Bounding the entropy series by a longer partial sum -/

section

theorem central_zero : central 0 = 1 := by norm_num [central]

theorem central_pos (m : ℕ) : 0 < central m := by
  have := Nat.centralBinom_pos m
  unfold central
  positivity

theorem central_le (m : ℕ) : central m ≤ 1 := by
  rw [central,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.centralBinom_le_four_pow m

theorem central_next (m : ℕ) : 2*(m+1:ℝ)*central (m+1) = (2*m+1:ℝ)*central m := by
  have he : (m + 1 : ℝ) * ↑(m+1).centralBinom =
      2 * (2*m + 1) * (m.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  unfold central
  rw [pow_succ]
  field_simp
  linarith only [he]

theorem central_square (m : ℕ) : (m+1:ℝ)*central m^2 ≤ 1 := by
  rw [central,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  exact WalshProduct.central_square m

noncomputable def heightAt (m : ℕ) := (2*m+1:ℝ)*central m

theorem height_pos (m : ℕ) : 0 < heightAt m := mul_pos (by positivity) (central_pos _)

theorem height_square (m : ℕ) : (m+1:ℝ) ≤ heightAt m ^ 2 := by
  induction m with
  | zero => norm_num [heightAt,central_zero]
  | succ m ih =>
    rw [heightAt,← central_next] at ih
    rw [heightAt,Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m+1 by positivity)
    calc
      _ ≤ (2*(m+1)+1:ℝ)^2/4 := by nlinarith
      _ ≤ (2*(m+1)+1:ℝ)^2/4 * ((2*(m+1:ℝ)*central (m+1))^2/(m+1:ℝ)) :=
        le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr ih)
      _ = _ := by field_simp; ring

theorem center_next (m : ℕ) :
    center (m+1) = center m + central (m+1)/((m+1:ℝ)*(m+2)) := by
  rw [center,center,Finset.sum_range_succ]
  have he := central_next (m+1)
  push_cast at he
  field_simp
  linarith only [he]

theorem center_diff {m l : ℕ} (h : m ≤ l) :
    center m ≤ center l ∧ center l+1/(l+1:ℝ) ≤ center m+1/(m+1:ℝ) := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ l _ ih =>
    rw [center_next,Nat.cast_succ]
    have hp := central_pos (l+1)
    refine ⟨ih.1.trans (le_add_of_nonneg_right (by positivity)),le_trans ?_ ih.2⟩
    rw [add_assoc,add_le_add_iff_left,show (l+1+1:ℝ) = l+2 by ring]
    field_simp
    linarith only [central_le (l+1)]

end

/-! ## Two polynomials for evaluating the limiting entropy -/

section

noncomputable def curve (m : ℕ) (x : ℝ) :=
  x + ∑ j ∈ Finset.range m, x * central (j+1) * (1-x^2)^(j+1)

noncomputable def logPoly (m : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range m, central (j+1) * (1-x^2)^(j+1)/(j+1:ℝ)

theorem curve_zero (m : ℕ) : curve m 0 = 0 := by simp [curve]

theorem curve_one (m : ℕ) : curve m 1 = 1 := by simp [curve]

theorem logPoly_one (m : ℕ) : logPoly m 1 = 0 := by simp [logPoly]

theorem logPoly_zero (m : ℕ) : center m = logPoly m 0 - 1 + 2*central (m+1) := by
  induction m with
  | zero => norm_num [center,logPoly,central,Nat.centralBinom,Nat.choose]
  | succ m ih =>
    rw [center_next,ih,logPoly,logPoly,Finset.sum_range_succ]
    have he := central_next (m+1)
    push_cast at he
    simp only [ne_eq, OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,one_pow,mul_one]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left he.le (show (0:ℝ) ≤ m+1 by positivity),
      mul_le_mul_of_nonneg_left he.ge (show (0:ℝ) ≤ m+1 by positivity)]

theorem core_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1-y^2)^(m+1)) ((m+1)*(1-x^2)^m*(-2*x)) x := by
  convert (((hasDerivAt_id' x).pow 2).const_sub 1).pow (m+1) using 1
  simp

theorem curve_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (curve m) (heightAt m * (1-x^2)^m) x := by
  induction m with
  | zero =>
    rw [show curve 0 = (fun x ↦ x) from by ext; simp [curve]]
    simpa [heightAt,central_zero] using hasDerivAt_id' x
  | succ m ih =>
    have eq : curve (m+1) = fun y ↦ curve m y + y*central (m+1)*(1-y^2)^(m+1) := by
      ext y
      rw [curve,curve,Finset.sum_range_succ,add_assoc]
    rw [eq]
    convert ih.add (((hasDerivAt_id' x).mul_const (central (m+1))).mul
      (core_deriv m x)) using 1
    rw [heightAt,heightAt,← central_next m,Nat.cast_succ,pow_succ]
    ring

theorem poly_deriv (m : ℕ) (x : ℝ) :
    ∃ v, HasDerivAt (logPoly m) v x ∧ (1-x^2)*v = 2*(x-curve m x) := by
  induction m with
  | zero =>
    refine ⟨0,?_,by simp [curve]⟩
    rw [show logPoly 0 = (fun _ ↦ 0) from by ext; simp [logPoly]]
    exact hasDerivAt_const x (0:ℝ)
  | succ m ih =>
    obtain ⟨v,hv,he⟩ := ih
    have eq : logPoly (m+1) = fun y ↦ logPoly m y + central (m+1)*(1-y^2)^(m+1)/(m+1:ℝ) := by
      ext y
      rw [logPoly,logPoly,Finset.sum_range_succ]
    rw [eq]
    refine ⟨_,hv.add (((core_deriv m x).const_mul (central (m+1))).div_const (m+1:ℝ)),?_⟩
    rw [mul_add,he,curve,curve,Finset.sum_range_succ,pow_succ (1-x^2) m]
    field_simp
    ring

end

/-! ## Bounding the polynomial between two elementary functions -/

section

theorem rise {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hp : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  rcases eq_or_lt_of_le hab with h|h
  · rw [h]
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f f' h
    (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ hd y ⟨hy.1.le,hy.2.le⟩)
  have hp' := hp x hx
  rw [he,le_div_iff₀ (sub_pos.mpr h),zero_mul] at hp'
  exact sub_nonneg.mp hp'

theorem fall {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hp : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) : f b ≤ f a := by
  exact neg_le_neg_iff.mp (rise hab (fun x hx ↦ (hd x hx).neg) fun x hx ↦
    neg_nonneg.mpr (hp x hx))

theorem curve_range (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    1-(1-x^2)^(m+1) ≤ curve m x ∧ curve m x ≤ 1 := by
  constructor
  · have hd (y : ℝ) := (curve_deriv m y).add (core_deriv m y)
    rcases le_total x (central (m+1)) with ht|ht
    · have hh := rise hx (fun y _ ↦ hd y) (by
        intro y hy
        have hn : 0 ≤ 1-y^2 := by nlinarith [hy.1,hy.2]
        rw [heightAt,← central_next m]
        linarith only [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ m+1 by positivity)
          (sub_nonneg.mpr (hy.2.le.trans ht))) (pow_nonneg hn m)])
      simp only [Pi.add_apply,curve_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,
        one_pow,zero_add] at hh
      linarith only [hh]
    have hh := fall hu (fun y _ ↦ hd y) (by
      intro y hy
      have hn : 0 ≤ 1-y^2 := by nlinarith [hy.1,hy.2]
      rw [heightAt,← central_next m]
      linarith only [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ m+1 by positivity)
        (sub_nonneg.mpr (ht.trans hy.1.le))) (pow_nonneg hn m)])
    simp [curve_one] at hh
    linarith only [hh]
  rw [← curve_one m]
  exact rise hu (fun y _ ↦ curve_deriv m y) fun y hy ↦
    mul_nonneg (height_pos _).le (pow_nonneg (by nlinarith [hy.1,hy.2]) _)

end

end FormalProof4FHE.LWE.GSWOneCircular.OrientationEntropy
