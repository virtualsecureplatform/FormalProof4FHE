import FormalProof4FHE.LWE.GSWOneCircularReorderSparseFamily

/-! # Order-dependent rate changes with polynomial total loss -/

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

noncomputable def charge (i : ℕ) := Real.log ((i:ℝ)+1) / i

noncomputable def ratio (i : ℕ) := Real.exp (-charge i)

noncomputable def lossAt (i : ℕ) := ((i:ℝ)+2) / i

noncomputable def multiplierAt (i j : ℕ) :=
  (ratio i ^ j - ratio i ^ i) / (1 - ratio i ^ i)

theorem ratio_mem {i : ℕ} (hi : 0 < i) : ratio i ∈ Set.Ioo (0:ℝ) 1 := by
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hc : 0 < charge i := div_pos (Real.log_pos (by linarith)) hi'
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)⟩

theorem ratio_power {i : ℕ} (hi : 0 < i) : ratio i ^ i = ((i:ℝ)+1)⁻¹ := by
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  rw [ratio,← Real.exp_nat_mul,mul_neg,Real.exp_neg,charge,mul_div_cancel₀ _ hi'.ne',
    Real.exp_log (by positivity)]

theorem loss_eq {i : ℕ} (hi : 0 < i) :
    (1 - ratio i ^ i) * lossAt i = 1 + ratio i ^ i := by
  rw [ratio_power hi,lossAt]
  have h : (0:ℝ) < i := by exact_mod_cast hi
  field_simp
  ring

theorem product_lower (R : Finset ℕ) (hc : ∑ i ∈ R, charge i ≤ 1/4) :
    3/4 ≤ ∏ i ∈ R, ratio i := by
  unfold ratio
  rw [← Real.exp_sum,Finset.sum_neg_distrib]
  exact le_trans (by linarith) (Real.add_one_le_exp _)

theorem loss_major {m : ℕ} (R : Finset ℕ) (hr : ∀ i ∈ R, 0 < i ∧ i ≤ m) :
    (∏ i ∈ R, lossAt i) ≤ ((m:ℝ)+1)^2 := by
  induction m generalizing R with
  | zero =>
    have h : R = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦
      (not_lt_of_ge (hr i hi).2) (hr i hi).1
    simp [h]
  | succ m ih =>
    by_cases h : m+1 ∈ R
    · have hh : (∏ i ∈ R.erase (m+1), lossAt i) ≤ ((m:ℝ)+1)^2 := by
        refine ih _ fun i hi ↦ ?_
        obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
        have := hr i hi
        omega
      rw [← Finset.mul_prod_erase _ _ h]
      refine (mul_le_mul_of_nonneg_left hh (by unfold lossAt; positivity)).trans ?_
      rw [lossAt,Nat.cast_succ]
      field_simp
      nlinarith
    · refine (ih R (fun i hi ↦ ?_)).trans ?_
      · have := hr i hi
        have hne : i ≠ m+1 := fun he ↦ h (he ▸ hi)
        omega
      · push_cast
        gcongr
        linarith

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
