import FormalProof4FHE.LWE.GSWOneCircularReorderApproximation

/-! # Independent replacement of control messages -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n : ℕ}

noncomputable def massAt (x : ℝ) (S : Groups n) :=
  x^S.card * (1-x)^(n-S.card)

noncomputable def blend (f : Groups n → ℝ) (x : ℝ) :=
  ∑ S, massAt x S * f S

theorem sum_mass (x : ℝ) : (∑ S : Groups n, massAt x S) = 1 := by
  simpa [massAt] using Fintype.sum_pow_mul_eq_add_pow (Fin n) x (1-x)

theorem tilted (x : ℝ) :
    (∑ S : Groups n, massAt x S * (1/2)^S.card) = (1-x/2)^n := by
  have h := Fintype.sum_pow_mul_eq_add_pow (Fin n) (x*(1/2)) (1-x)
  rw [Fintype.card_fin, show x*(1/2)+(1-x) = 1-x/2 by ring] at h
  rw [← h]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [massAt,mul_pow,mul_right_comm]

theorem blend_bound {d : ℕ} (f : Groups n → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hf : ∀ S, |f S| ≤ 1) (hl : ∀ S : Groups n, d ≤ S.card → |f S| ≤ b)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |blend f x| ≤ b + 2^d * (1-x/2)^n := by
  have h (S : Groups n) : |f S| ≤ b + 2^d * (1/2)^S.card := by
    rcases le_total d S.card with hs|hs
    · exact (hl S hs).trans (le_add_of_nonneg_right (by positivity))
    refine (hf S).trans (le_trans ?_ (le_add_of_nonneg_left hb))
    rw [one_div,inv_pow,← div_eq_mul_inv,one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hs
  unfold blend
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ S : Groups n, massAt x S * (b + 2^d * (1/2)^S.card) := by
      refine Finset.sum_le_sum fun S _ ↦ ?_
      have hp : 0 ≤ massAt x S := mul_nonneg (pow_nonneg hx.1 _)
        (pow_nonneg (sub_nonneg.mpr hx.2) _)
      rw [abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (h S) hp
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,sum_mass,one_mul]
      simp_rw [mul_left_comm (massAt x _) ((2:ℝ)^d)]
      rw [← Finset.mul_sum,tilted]

theorem damping {t d : ℕ} (hn : n = t^2*(2*d)) (x : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (h : 2 ≤ (t:ℝ)^2*x) :
    2^d * (1-x/2)^n ≤ (1/2:ℝ)^d := by
  have hs : (1-x/2)^(t^2) ≤ 1/2 := by
    have hm := one_add_mul_le_pow (show -2 ≤ x/2 by linarith [hx.1]) (t^2)
    rw [Nat.cast_pow] at hm
    have ht : 2 ≤ (1+x/2)^(t^2) := by linarith
    have hh : ((1-x/2)*(1+x/2))^(t^2) ≤ 1 :=
      pow_le_one₀ (mul_nonneg (by linarith [hx.2]) (by linarith [hx.1]))
        (by nlinarith [sq_nonneg x])
    rw [mul_pow] at hh
    have hc := mul_le_mul_of_nonneg_left ht (pow_nonneg
      (show 0 ≤ 1-x/2 by linarith [hx.2]) (t^2))
    linarith
  rw [hn,pow_mul,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hz := pow_nonneg (show 0 ≤ 1-x/2 by linarith [hx.2]) (t^2)
  nlinarith

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
