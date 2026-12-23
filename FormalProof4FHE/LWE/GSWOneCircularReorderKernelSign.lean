import FormalProof4FHE.LWE.GSWOneCircularReorderAlternating

/-! # The interpolation error has one sign on every surviving monomial -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

open Filter
open scoped Topology

noncomputable def monomialError (S : Finset ℕ) (x w : ℕ → ℝ) (j : ℕ) :=
  (0:ℝ)^j - ∑ i ∈ S, x i ^ j * w i

theorem error_sign (S : Finset ℕ) (x w : ℕ → ℝ) (hx : ∀ i ∈ S, 0 < x i)
    (he : ∀ j < S.card, monomialError S x w j = 0) (j : ℕ) :
    0 ≤ (-1:ℝ)^S.card * monomialError S x w j := by
  induction S using Finset.induction_on generalizing w j with
  | empty => simp [monomialError]
  | @insert i S hi ih =>
    have hp := hx i (Finset.mem_insert_self _ _)
    let v := fun l ↦ (1 - x l / x i) * w l
    let E := monomialError (insert i S) x w
    have step (l : ℕ) : E (l+1) = x i * (E l - monomialError S x v l) := by
      have h : (∑ a ∈ S, x a ^ l * v a) =
          (∑ a ∈ S, x a ^ l * w a) - (∑ a ∈ S, x a ^ (l+1) * w a) / x i := by
        rw [Finset.sum_div,← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [pow_succ]
        unfold v
        field_simp
      simp only [E,monomialError,h,Finset.sum_insert hi]
      rw [zero_pow (Nat.succ_ne_zero _),pow_succ (x i)]
      field_simp
      ring
    rw [Finset.card_insert_of_notMem hi] at he ⊢
    have hv : ∀ l < S.card, monomialError S x v l = 0 := by
      intro l hl
      have h := step l
      unfold E at h
      rw [he (l+1) (by omega), he l (by omega),zero_sub] at h
      exact neg_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hp.ne')
    change 0 ≤ (-1:ℝ)^(S.card+1) * E j
    induction j with
    | zero =>
      rw [show E 0 = 0 from he 0 (by omega),mul_zero]
    | succ j hj =>
      have ha := ih v (fun l hl ↦ hx l (Finset.mem_insert_of_mem hl)) hv j
      rw [step,mul_left_comm,mul_sub,pow_succ]
      rw [pow_succ] at hj
      exact mul_nonneg hp.le (by linarith)

theorem kernel_sign {u : ℕ} (hu : 2 ≤ u) (j : ℕ) :
    0 ≤ (-1:ℝ)^(reach u+1) * kernelAt u j := by
  let S := Finset.range (reach u+1)
  have hp (i : ℕ) (_ : i ∈ S) : 0 < pointAt u i := by
    have h : 2 ≤ (u:ℝ)^2 * pointAt u i :=
      (rate hu (Polynomial.Chebyshev.node (reach u) i) Polynomial.Chebyshev.node_mem_Icc).2
    exact pos_of_mul_pos_right (by linarith : 0 < (u:ℝ)^2 * pointAt u i) (sq_nonneg _)
  let w := lag (reach u) (edgePoint u)
  have he : ∀ l < S.card, monomialError S (pointAt u) w l = 0 := by
    intro l hl
    have hl' : l ≤ reach u := Nat.le_of_lt_succ (by simpa [S] using hl)
    have h := reproduce (t := u) ((Polynomial.X : Polynomial ℝ)^l) (by simpa)
    simp only [Polynomial.eval_pow,Polynomial.eval_X] at h
    exact sub_eq_zero.mpr h.symm
  have h := error_sign S _ w hp he j
  unfold kernelAt
  split
  · rename_i hj
    simpa only [S,Finset.card_range,monomialError,zero_pow (show j ≠ 0 by omega),
      zero_sub,w,forecast] using h
  · simp

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
