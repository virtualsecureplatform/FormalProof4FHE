import FormalProof4FHE.LWE.GSWOneCircularReorderOscillationFamily

/-! # A linear number of alternating orders at full dimension -/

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

theorem charge_le {u j : ℕ} (hu : 2 ≤ u) (hj : reach u < j) :
    charge j ≤ 3 / (u:ℝ) := by
  have hu' : (2:ℝ) ≤ u := by exact_mod_cast hu
  have hu0 : (0:ℝ) < u := by linarith
  have hj0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hg : Real.log (u:ℝ) ≤ 2 * (Nat.log 2 u:ℝ) := by
    have h := Real.log_le_log hu0 (show (u:ℝ) ≤ 2^(Nat.log 2 u + 1) by
      exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two u).le)
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at h
    have hl : (1:ℝ) ≤ Nat.log 2 u := by
      exact_mod_cast Nat.le_log_of_pow_le (show 1 < 2 by decide) (by simpa : 2^1 ≤ u)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    nlinarith
  have hr : (u:ℝ) * (Nat.log 2 u:ℝ) ≤ j := by exact_mod_cast hj.le
  have he := Real.log_le_sub_one_of_pos (show 0 < ((j:ℝ)+1)/u by positivity)
  rw [Real.log_div (by positivity) hu0.ne'] at he
  have ha := (le_div_iff₀ hu0).mp (show Real.log ((j:ℝ)+1) - Real.log u + 1 ≤
    ((j:ℝ)+1)/u by linarith)
  rw [charge,div_le_div_iff₀ hj0 hu0]
  nlinarith [mul_le_mul_of_nonneg_left hg hu0.le]

theorem many_alternations {u : ℕ} (hu : 2 ≤ u) (R : Finset ℕ)
    (hr : ∀ i ∈ R, reach u < i) (hc : 1/4 < ∑ i ∈ R, charge i) :
    u < 12 * R.card := by
  have ht := hc.trans_le (Finset.sum_le_sum fun i hi ↦ charge_le hu (hr i hi))
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,
    lt_div_iff₀ (by exact_mod_cast (show 0 < u by omega) : (0:ℝ) < u)] at ht
  exact_mod_cast (show (u:ℝ) < 12 * R.card by linarith)

theorem full_oscillation {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
    (hd : Small D P) (hl : Hard cubic)
    (h : ¬ negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k)))) :
    ∃ᶠ k in atTop, ∀ y : Bits (dimension k), ∃ R : Finset ℕ,
      Alternates (oriented (responseTable k (D k) y) (k+1)) R ∧
      k+1 < 12 * R.card ∧ ∀ j ∈ R, reach (k+1) < j ∧ j ≤ dimension k ∧
        (1/2:ℝ)^j < |Color.total (responseTable k (D k) y) j| := by
  refine ((necessary_oscillation D hd hl h).and_eventually (eventually_ge_atTop 1)).mono ?_
  rintro k ⟨hk,hk1⟩ y
  obtain ⟨R,ha,hc,hr⟩ := hk _ (log_fit k) le_rfl y
  refine ⟨R,ha,many_alternations (by omega : 2 ≤ k+1) R (fun i hi ↦ (hr i hi).1) hc,?_⟩
  intro j hj
  obtain ⟨hj1,hj2,hj3⟩ := hr j hj
  rw [← full_span] at hj2 hj3
  have hp : (0:ℝ) < dimension k := by
    have h0 : 0 < dimension k := (show 0 < cubic k by unfold cubic; positivity).trans_le (fits k)
    exact_mod_cast h0
  have he : (dimension k:ℝ) / (2 * dimension k) = 1/2 := by field_simp
  rw [threshold,he] at hj3
  exact ⟨hj1,hj2,hj3⟩

theorem half_fit {k : ℕ} (hk : 7 ≤ k) : logWidth k ≤ (k+1)/2 := by
  have h (l : ℕ) (hl : 3 ≤ l) : 2*(l+1) ≤ 2^l := by
    induction l,hl using Nat.le_induction with
    | base => decide
    | succ l _ ih => rw [pow_succ]; omega
  have ht : 3 ≤ Nat.log 2 (k+1) := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hs := (h _ ht).trans (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k))
  unfold logWidth
  omega

set_option maxHeartbeats 500000 in
theorem large_alternations {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
    (hd : Small D P) (hl : Hard cubic)
    (h : ¬ negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k)))) :
    ∃ᶠ k in atTop, ∀ y : Bits (dimension k), ∃ R : Finset ℕ,
      Alternates (oriented (responseTable k (D k) y) ((k+1)/2)) R ∧
      k+1 < 24 * R.card ∧ ∀ j ∈ R, reach ((k+1)/2) < j ∧ 4*j ≤ dimension k ∧
        (2:ℝ)^j < |Color.total (responseTable k (D k) y) j| := by
  refine ((necessary_oscillation D hd hl h).and_eventually (eventually_ge_atTop 7)).mono ?_
  rintro k ⟨hk,hk7⟩ y
  let u := (k+1)/2
  obtain ⟨R,ha,hc,hr⟩ := hk u (half_fit hk7) (by unfold u; omega) y
  have hc' := many_alternations (by unfold u; omega : 2 ≤ u) R (fun i hi ↦ (hr i hi).1) hc
  refine ⟨R,ha,by unfold u at hc'; omega,?_⟩
  intro j hj
  obtain ⟨hj1,hj2,hj3⟩ := hr j hj
  have hm : 4 * spanSize k u ≤ dimension k := by
    rw [full_span,spanSize,spanSize,← mul_assoc,show 4*u^2 = (2*u)^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by unfold u; omega) _)
  refine ⟨hj1,(Nat.mul_le_mul_left _ hj2).trans hm,lt_of_le_of_lt ?_ hj3⟩
  have hp : 0 < spanSize k u := by omega
  apply pow_le_pow_left₀ (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  rw [← mul_assoc]
  rw [show (2:ℝ)*2 = 4 by norm_num]
  exact_mod_cast hm

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
