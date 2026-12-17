import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import FormalProof4FHE.LWE.GSWOneCircularReorderBlend

/-! # Endpoint extrapolation on the independent replacement curve -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

open Polynomial Polynomial.Chebyshev

theorem extremal {m : ℕ} (P : ℝ[X]) (hd : P.natDegree ≤ m)
    (b : ℝ) (hb : 0 < b) (hp : ∀ x ∈ Set.Icc (-1:ℝ) 1, |P.eval x| ≤ b)
    (z : ℝ) : |P.eval (Real.cosh z)| ≤ b * Real.cosh ((m:ℝ)*z) := by
  have h (Q : ℝ[X]) (hq : Q.natDegree ≤ m)
      (hu : ∀ x ∈ Set.Icc (-1:ℝ) 1, |Q.eval x| ≤ b) :
      Q.eval (Real.cosh z) ≤ b * Real.cosh ((m:ℝ)*z) := by
    have hq' : (C b⁻¹ * Q).natDegree ≤ m :=
      natDegree_mul_le.trans (by simpa using hq)
    have h' := eval_iterate_derivative_le_of_forall_abs_le_one (k := 0)
      (Real.one_le_cosh z) (degree_le_of_natDegree_le hq') (by
        intro x hx
        rw [eval_mul,eval_C,abs_mul,abs_inv,abs_of_pos hb,inv_mul_le_iff₀ hb,mul_one]
        exact hu x hx)
    simp only [Function.iterate_zero_apply,eval_mul,eval_C,T_real_cosh,
      Int.cast_natCast,inv_mul_le_iff₀ hb] at h'
    exact h'
  refine abs_le.mpr ⟨?_,h P hd hp⟩
  have hn := h (-P) (by simpa) (fun x hx ↦ by simpa using hp x hx)
  rw [eval_neg] at hn
  linarith

noncomputable def edgePoint (t : ℕ) := Real.cosh (4 / (t:ℝ))

theorem edge_lower {t : ℕ} (ht : 2 ≤ t) : 8 ≤ (t:ℝ)^2 * (edgePoint t - 1) := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  unfold edgePoint
  rw [show 4/(t:ℝ) = 2*(2/t) by ring,Real.cosh_two_mul,Real.cosh_sq]
  have ha := Real.self_le_sinh_iff.mpr (show 0 ≤ 2/(t:ℝ) by positivity)
  have hh := (div_le_iff₀ ht0).mp ha
  nlinarith [sq_nonneg (Real.sinh (2/(t:ℝ)) * t - 2)]

theorem rate {t : ℕ} (ht : 2 ≤ t) (u : ℝ) (hu : u ∈ Set.Icc (-1:ℝ) 1) :
    let x := (edgePoint t - u) / (edgePoint t + 1)
    x ∈ Set.Icc (0:ℝ) 1 ∧ 2 ≤ (t:ℝ)^2*x := by
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ) < t := by linarith
  have h1 : 1 ≤ edgePoint t := Real.one_le_cosh _
  have h2 : 0 < edgePoint t + 1 := by linarith
  have h3 := edge_lower ht
  dsimp only
  refine ⟨⟨div_nonneg (by linarith [hu.2]) h2.le, (div_le_one h2).mpr
    (by linarith [hu.1])⟩,?_⟩
  rw [← mul_div_assoc,le_div_iff₀ h2]
  have h4 : 4 ≤ (t:ℝ)^2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h1),
    mul_nonneg (sq_nonneg (t:ℝ)) (sub_nonneg.mpr hu.2)]

def reach (t : ℕ) := t * Nat.log 2 t

theorem growth {t : ℕ} (ht : 2 ≤ t) :
    Real.cosh ((reach t : ℝ) * (4 / (t:ℝ))) ≤ (t:ℝ)^8 := by
  have ht0 : (t:ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  let L := Nat.log 2 t
  have he : (reach t : ℝ) * (4 / (t:ℝ)) = (L:ℝ) * 4 := by
    rw [reach,Nat.cast_mul]
    change (t:ℝ) * L * _ = _
    field_simp
  rw [he,Real.cosh_eq]
  have hz : 0 ≤ (L:ℝ) * 4 := by positivity
  have hm := Real.exp_le_exp.mpr (neg_le_self hz)
  refine le_trans (by linarith : _ ≤ Real.exp ((L:ℝ) * 4)) ?_
  rw [Real.exp_nat_mul]
  have hx : Real.exp 4 ≤ (2:ℝ)^8 := by
    have ha := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
    rw [← Real.exp_nat_mul] at ha
    norm_num at ha ⊢
    linarith
  refine (pow_le_pow_left₀ (Real.exp_pos _).le hx L).trans ?_
  rw [← pow_mul,mul_comm, pow_mul]
  have hl : (2:ℝ)^L ≤ t := by
    exact_mod_cast Nat.pow_log_le_self 2 (show t ≠ 0 by omega)
  exact pow_le_pow_left₀ (by positivity) hl _

theorem endpoint {t : ℕ} (ht : 2 ≤ t) (P : ℝ[X]) (hd : P.natDegree ≤ reach t)
    (b : ℝ) (hb : 0 < b)
    (hp : ∀ x ∈ Set.Icc (0:ℝ) 1, 2 ≤ (t:ℝ)^2*x → |P.eval x| ≤ b) :
    |P.eval 0| ≤ (t:ℝ)^8 * b := by
  let A : ℝ[X] := (C (edgePoint t) - X) * C (edgePoint t + 1)⁻¹
  have ha : A.natDegree ≤ 1 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,add_zero]
    exact (natDegree_sub_le _ _).trans (by simp)
  have hc : (P.comp A).natDegree ≤ reach t := by
    rw [natDegree_comp]
    simpa using Nat.mul_le_mul hd ha
  have he := extremal (P.comp A) hc b hb (by
    intro u hu
    obtain ⟨h1,h2⟩ := rate ht u hu
    rw [eval_comp]
    simpa only [A,eval_mul,eval_sub,eval_X,eval_C,div_eq_mul_inv] using hp _ h1 h2)
    (4 / (t:ℝ))
  rw [eval_comp,show A.eval (Real.cosh (4 / (t:ℝ))) = 0 by simp [A,edgePoint]] at he
  rw [mul_comm]
  exact he.trans (mul_le_mul_of_nonneg_left (growth ht) hb.le)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
