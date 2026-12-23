import FormalProof4FHE.LWE.GSWOneCircularReorderFilter

/-! # Selecting an alternating sequence of exceptional orders -/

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

def Alternates (c : ℕ → ℝ) (R : Finset ℕ) : Prop :=
  ∀ j ∈ R, 0 < c j * (-1:ℝ)^(R.filter (· < j)).card

theorem mult_pos {i j : ℕ} (hi : 0 < i) (hj : j < i) : 0 < multiplierAt i j := by
  obtain ⟨hp,hu⟩ := ratio_mem hi
  exact div_pos (sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hp hu hj))
    (sub_pos.mpr (pow_lt_one₀ hp.le hu hi.ne'))

theorem mult_neg {i j : ℕ} (hi : 0 < i) (hj : i < j) : multiplierAt i j < 0 := by
  obtain ⟨hp,hu⟩ := ratio_mem hi
  exact div_neg_of_neg_of_pos (sub_neg.mpr (pow_lt_pow_right_of_lt_one₀ hp hu hj))
    (sub_pos.mpr (pow_lt_one₀ hp.le hu hi.ne'))

theorem select_alternating (J : Finset ℕ) (hj : ∀ j ∈ J, 0 < j) (c : ℕ → ℝ) :
    ∃ R ⊆ J, Alternates c R ∧ ∀ j ∈ J, c j * ∏ i ∈ R, multiplierAt i j ≤ 0 := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases h : J.Nonempty
    · let m := J.max' h
      have hm : m ∈ J := J.max'_mem h
      have hm0 := hj m hm
      have lt (j : ℕ) (hu : j ∈ J.erase m) : j < m :=
        lt_of_le_of_ne (Finset.le_max' J j (Finset.mem_erase.mp hu).2) (Finset.mem_erase.mp hu).1
      obtain ⟨R,hr,ha,hn⟩ := ih (J.erase m) (Finset.erase_ssubset hm)
        (fun j hj' ↦ hj j (Finset.mem_erase.mp hj').2)
      have hs := hr.trans (Finset.erase_subset m J)
      by_cases hv : 0 < c m * ∏ i ∈ R, multiplierAt i m
      · have hmr : m ∉ R := fun hh ↦ (lt_irrefl m) (lt m (hr hh))
        refine ⟨insert m R,Finset.insert_subset hm hs,?_,?_⟩
        · intro j hje
          rcases Finset.mem_insert.mp hje with rfl | hR
          · have hp : 0 < ∏ i ∈ R, -multiplierAt i m :=
              Finset.prod_pos fun i hi ↦ neg_pos.mpr (mult_neg (hj _ (hs hi)) (lt _ (hr hi)))
            have he : (insert m R).filter (· < m) = R := by
              rw [Finset.filter_insert,ite_eq_right (lt_irrefl _)]
              exact Finset.filter_true_of_mem fun i hi ↦ lt i (hr hi)
            rw [he]
            apply pos_of_mul_pos_left _ hp.le
            rw [Finset.prod_neg,← mul_assoc, mul_assoc (c m),← mul_pow]
            simpa using hv
          · rw [Finset.filter_insert,ite_eq_right (not_lt_of_ge (lt _ (hr hR)).le)]
            exact ha _ hR
        · intro j hje
          rw [Finset.prod_insert hmr,mul_left_comm]
          by_cases he : j = m
          · simp [he,multiplierAt]
          · have hx := Finset.mem_erase.mpr ⟨he,hje⟩
            exact mul_nonpos_of_nonneg_of_nonpos (mult_pos hm0 (lt j hx)).le (hn j hx)
      · refine ⟨R,hs,ha,fun j hj' ↦ ?_⟩
        by_cases he : j = m
        · exact he.symm ▸ le_of_not_gt hv
        · exact hn j (Finset.mem_erase.mpr ⟨he,hj'⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,by simp [Alternates]⟩

theorem alternating_bound {m : ℕ} (J : Finset ℕ) (hj : ∀ j ∈ J, 0 < j ∧ j ≤ m)
    (a : ℝ) (c : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (he : ∀ x ∈ Set.Icc (3/4:ℝ) 1, |a - ∑ j ∈ J, c j * x^j| ≤ b)
    (hc : ∀ R ⊆ J, Alternates (fun j ↦ a * c j) R → ∑ j ∈ R, charge j ≤ 1/4) :
    |a| ≤ ((m:ℝ)+1)^2 * b := by
  obtain ⟨R,hr,ha,hn⟩ := select_alternating J (fun j h ↦ (hj j h).1) (fun j ↦ a * c j)
  have hz : a * modified J c R ≤ 0 := by
    rw [modified,Finset.mul_sum]
    exact Finset.sum_nonpos fun j h ↦ by rw [← mul_assoc]; exact hn j h
  refine le_trans ?_ (filter_bound J a R (fun j h ↦ hj j (hr h)) (hc R hr ha) c b hb he)
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs,sq_abs]
  nlinarith [sq_nonneg (modified J c R)]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
