import FormalProof4FHE.LWE.GSWOneCircularReorderChebyshev

/-! # Explicit extrapolation weights and their total absolute value -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

open Polynomial Polynomial.Chebyshev

noncomputable def lag (m : ℕ) (z : ℝ) (i : ℕ) :=
  (Lagrange.basis (Finset.range (m+1)) (Chebyshev.node m) i).eval z

theorem exact_eval {m : ℕ} (P : ℝ[X]) (hp : P.natDegree ≤ m) (z : ℝ) :
    P.eval z = ∑ i ∈ Finset.range (m+1), P.eval (Chebyshev.node m i) * lag m z i := by
  have hd : P.degree < (Finset.range (m+1)).card := by
    rw [Finset.card_range]
    exact (degree_le_of_natDegree_le hp).trans_lt (by norm_cast; simp)
  have h := congrArg (Polynomial.eval z) (Lagrange.eq_interpolate (strictAntiOn_node m).injOn hd)
  simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,lag] using h

theorem lag_sign {m i : ℕ} (hi : i ≤ m) (z : ℝ) (hz : 1 ≤ z) :
    |lag m z i| = (-1:ℝ)^i * lag m z i := by
  have h : 0 ≤ (-1:ℝ)^i * lag m z i := by
    simp only [lag,Lagrange.basis,eval_prod,Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,
      eval_X,Finset.prod_mul_distrib,Finset.prod_inv_distrib,← mul_assoc]
    refine mul_nonneg ?_ (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr
      (node_mem_Icc.2.trans hz))
    have hp := (inv_pos.mpr (zero_lt_prod_node_sub_node hi))
    rw [mul_inv,← inv_pow,inv_neg,inv_one] at hp
    exact hp.le
  simpa [abs_mul,abs_pow] using abs_of_nonneg h

theorem total_lag (m : ℕ) (z : ℝ) :
    (∑ i ∈ Finset.range (m+1), |lag m (Real.cosh z) i|) = Real.cosh ((m:ℝ)*z) := by
  have h := exact_eval (m := m) (T ℝ m) (by simp) (Real.cosh z)
  rw [T_real_cosh,Int.cast_natCast] at h
  rw [h]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hl := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [eval_T_real_node (Finset.mem_Iic.mpr hl),lag_sign hl _ (Real.one_le_cosh _)]

noncomputable def pointAt (t i : ℕ) :=
  (edgePoint t - Chebyshev.node (reach t) i) / (edgePoint t + 1)

noncomputable def forecast (t : ℕ) (f : ℝ → ℝ) :=
  ∑ i ∈ Finset.range (reach t+1), f (pointAt t i) * lag (reach t) (edgePoint t) i

theorem reproduce {t : ℕ} (P : ℝ[X]) (hp : P.natDegree ≤ reach t) :
    forecast t (fun x ↦ P.eval x) = P.eval 0 := by
  let A : ℝ[X] := (C (edgePoint t) - X) * C (edgePoint t + 1)⁻¹
  have ha : A.natDegree ≤ 1 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,add_zero]
    exact (natDegree_sub_le _ _).trans (by simp)
  have hc : (P.comp A).natDegree ≤ reach t := by
    rw [natDegree_comp]
    simpa using Nat.mul_le_mul hp ha
  have he := exact_eval _ hc (edgePoint t)
  simpa only [eval_comp,A,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,
    forecast,pointAt,div_eq_mul_inv] using he.symm

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
