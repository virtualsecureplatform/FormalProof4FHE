import FormalProof4FHE.LWE.GSWOneCircularOrientationEntropyPolynomials

/-! # Evaluating the center at twice the logarithm of two minus one -/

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

/-! ## Comparing the logarithm and the polynomial expansion -/

section

noncomputable def combined (m : ℕ) (x : ℝ) := 2*log (1+x) + logPoly m x

theorem combined_deriv (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (combined m) (deriv (combined m) x) x ∧
    (1-x^2)*deriv (combined m) x = 2*(1-curve m x) := by
  obtain ⟨v,hv,he⟩ := poly_deriv m x
  have hp : (1+x) ≠ 0 := by positivity
  have hh : HasDerivAt (combined m) (2*(1/(1+x))+v) x :=
    ((((hasDerivAt_id' x).const_add 1).log hp).const_mul 2).add hv
  rw [hh.deriv]
  refine ⟨hh,?_⟩
  rw [mul_add,he,show 1-x^2 = (1-x)*(1+x) by ring]
  field_simp
  ring

theorem combined_range (m : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ deriv (combined m) x ∧ deriv (combined m) x ≤ 2*(1-x^2)^m := by
  have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  obtain ⟨hl,hu⟩ := curve_range m hx.1.le hx.2.le
  have he := (combined_deriv m hx.1.le).2
  rw [pow_succ] at hl
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith only [hl,hu,he]

theorem combined_bound (m : ℕ) :
    logPoly m 0 ≤ 2*log 2 ∧ 2*log 2 ≤ logPoly m 0 + 2/heightAt m := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) := (combined_deriv m hx.1).1
  have hl := rise zero_le_one hd (fun x hx ↦ (combined_range m x hx).1)
  have hu := fall zero_le_one (fun x hx ↦ ((hd x hx).const_mul (heightAt m)).sub
      ((curve_deriv m x).const_mul 2)) (by
    intro x hx
    linarith only [mul_le_mul_of_nonneg_left (combined_range m x hx).2 (height_pos m).le])
  simp only [Pi.sub_apply,combined,curve_one,curve_zero,logPoly_one,add_zero,Real.log_one,
    mul_zero,zero_add,one_add_one_eq_two,sub_zero] at hl hu
  exact ⟨hl,by rw [← sub_le_iff_le_add',le_div_iff₀ (height_pos _)]; linarith only [hu]⟩

end

/-! ## An exact center for the Walsh band -/

section

/-- Entropy per coordinate in natural logarithm units. -/
noncomputable def limit : ℝ := 2*log 2 - 1

theorem approximate {m b : ℕ} (h : (2*(b+1))^2 ≤ m) :
    |center m - limit| ≤ 1/(b+1:ℝ) := by
  have ht : (2*(b+1:ℝ))^2 ≤ m := by exact_mod_cast h
  have hu : 2*(b+1:ℝ) ≤ heightAt m := le_of_pow_le_pow_left₀
    (by decide : 2 ≠ 0) (height_pos m).le (ht.trans (by linarith [height_square m]))
  have ha : 2/heightAt m ≤ 1/(b+1:ℝ) := by
    rw [div_le_div_iff₀ (height_pos m) (by positivity)]
    linarith only [hu]
  have hb : 2 * central (m+1) ≤ 1/(b+1:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le_one
    rw [one_pow,show (2 * central (m+1) * (b+1:ℝ))^2 =
      (2*(b+1:ℝ))^2 * central (m+1)^2 by ring]
    exact (mul_le_mul_of_nonneg_right (ht.trans (show (m:ℝ) ≤ ↑(m+1) + (1:ℝ) by
      push_cast; linarith)) (sq_nonneg _)).trans (central_square (m+1))
  rw [abs_le,limit,logPoly_zero]
  obtain ⟨hl,hr⟩ := combined_bound m
  constructor <;> linarith only [hl,hr,ha,hb,central_pos (m+1)]

theorem limit_bounds (m : ℕ) : center m ≤ limit ∧ limit ≤ center m+1/(m+1:ℝ) := by
  have ht (ε : ℝ) (hε : 0 < ε) :
      center m ≤ limit + ε ∧ limit ≤ center m + 1/(m+1:ℝ) + ε := by
    obtain ⟨b,hb⟩ := exists_nat_one_div_lt hε
    let l := m + (2*(b+1))^2
    have ha : |center l - limit| ≤ ε := (approximate (Nat.le_add_left _ m)).trans hb.le
    obtain ⟨h₁,h₂⟩ := abs_le.mp ha
    obtain ⟨h₃,h₄⟩ := center_diff (show m ≤ l from Nat.le_add_right _ _)
    constructor <;> linarith only [h₁,h₂,h₃,h₄,show (0:ℝ) < 1/(l+1:ℝ) by positivity]
  exact ⟨le_of_forall_pos_le_add fun ε hε ↦ (ht ε hε).1,
    le_of_forall_pos_le_add fun ε hε ↦ (ht ε hε).2⟩

theorem limit_close {m : ℕ} (hm : 2 ≤ m) : |center m - limit| ≤ 2 * step m := by
  obtain ⟨hl,hu⟩ := limit_bounds m
  have hp : (0:ℝ) < 1/(m+1:ℝ) := by positivity
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  exact le_trans (by
    rw [show (2:ℝ) = 1+1 by norm_num,add_div]
    linarith only [hu,hp]) (step_bounds hm).2.2

/-- A band around the amplitude exp(−nc/2), on a logarithmic scale. -/
def Inside (c r : ℝ) (n : ℕ) (a : ℝ) :=
  exp (n*(-c/2-22*r)) < a ∧ a < exp (n*(-c/2+22*r))

theorem amplitude_base (n : ℕ) (v : ℝ) :
    exp (n*(-limit/2+v)) = (exp (1/2)/2 * exp v)^n := by
  rw [Real.exp_nat_mul,Real.exp_add,limit,show -(2*log 2-1)/2 = 1/2 - log 2 by ring,
    Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ) < 2)]

theorem inside_iff (n : ℕ) (r a : ℝ) :
    Inside limit r n a ↔
      (exp (1/2)/2 * exp (-(22*r)))^n < a ∧ a < (exp (1/2)/2 * exp (22*r))^n := by
  rw [Inside,sub_eq_add_neg,amplitude_base,amplitude_base]

end

end FormalProof4FHE.LWE.GSWOneCircular.OrientationEntropy
