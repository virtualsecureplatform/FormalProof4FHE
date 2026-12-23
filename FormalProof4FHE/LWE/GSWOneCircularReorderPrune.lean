import FormalProof4FHE.LWE.GSWOneCircularReorderPoolFamily

/-! # Removing orders with small signed totals after averaging over blocks -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem kernel_bound {u : ℕ} (hu : 2 ≤ u) (j : ℕ) : |kernelAt u j| ≤ (u:ℝ)^8 := by
  unfold kernelAt
  split
  · rw [abs_neg,forecast]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ i ∈ Finset.range (reach u+1), |lag (reach u) (edgePoint u) i|)
      (Finset.sum_le_sum fun i _ ↦ ?_) ?_
    · have hp : pointAt u i ∈ Set.Icc (0:ℝ) 1 :=
        (rate hu (Polynomial.Chebyshev.node (reach u) i) Polynomial.Chebyshev.node_mem_Icc).1
      rw [abs_mul,abs_pow,abs_of_nonneg hp.1]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hp.1 hp.2)
    · rw [edgePoint,total_lag]
      exact growth hu
  · rw [abs_zero]; positivity

variable {n m u : ℕ} (f : Groups n → ℝ)

noncomputable def exceptional (u m : ℕ) :=
  (Finset.range (m+1)).filter fun j ↦
    reach u < j ∧ (1/2:ℝ)^j < |Color.total f j| * share n m j

noncomputable def retained (u m : ℕ) :=
  ∑ j ∈ exceptional f u m, Color.total f j * kernelAt u j * share n m j

theorem prune_superset (J : Finset ℕ) (hJ : exceptional f u m ⊆ J)
    (hjmax : J ⊆ Finset.range (m+1)) (hu : 2 ≤ u) (hm : m ≤ n) :
    |pooled u m f - (∑ j ∈ J, Color.total f j * kernelAt u j * share n m j)| ≤ ((n+1:ℕ):ℝ) * (u:ℝ)^8 * (1/2)^reach u := by
  let S := Finset.range (n+1)
  have hs : J ⊆ S :=
    hjmax.trans (Finset.range_mono (Nat.succ_le_succ hm))
  unfold pooled
  rw [← Finset.sum_sdiff_eq_sub hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let b := (u:ℝ)^8 * (1/2)^reach u
  have hb : 0 ≤ b := by unfold b; positivity
  refine le_trans (b := ∑ _j ∈ S \ J, b)
    (Finset.sum_le_sum fun j hj ↦ ?_) ?_
  · obtain ⟨_,hj⟩ := Finset.mem_sdiff.mp hj
    by_cases h : j ≤ m
    · by_cases hr : reach u < j
      · have hc : |Color.total f j| * share n m j ≤ (1/2:ℝ)^j := by
          exact le_of_not_gt fun ht ↦ hj (hJ (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h),hr,ht⟩))
        have hn : 0 ≤ share n m j := by unfold share; positivity
        rw [abs_mul,abs_mul,abs_of_nonneg hn,mul_comm |Color.total f j|,mul_assoc]
        exact mul_le_mul (kernel_bound hu j) (hc.trans (pow_le_pow_of_le_one
          (by norm_num) (by norm_num) hr.le)) (mul_nonneg (abs_nonneg _) hn) (by positivity)
      · simpa [kernelAt,hr] using hb
    · simpa [share,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)] using hb
  · rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    have hcard : (S \ J).card ≤ n+1 :=
      (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range _)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hb

theorem prune (hu : 2 ≤ u) (hm : m ≤ n) :
    |pooled u m f - retained f u m| ≤ ((n+1:ℕ):ℝ) * (u:ℝ)^8 * (1/2)^reach u :=
  prune_superset f _ (Finset.Subset.refl _) (Finset.filter_subset _ _) hu hm

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
