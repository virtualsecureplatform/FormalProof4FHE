import FormalProof4FHE.LWE.GSWOneCircularReorderRates

/-! # Simultaneous signed comparisons at several control replacement rates -/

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

variable (J : Finset ℕ) (a : ℝ)

noncomputable def modified (c : ℕ → ℝ) (R : Finset ℕ) :=
  ∑ j ∈ J, c j * ∏ i ∈ R, multiplierAt i j

theorem move_rate {i : ℕ} (hi : 0 < i) (c : ℕ → ℝ) (b x : ℝ)
    (ha : |a - ∑ j ∈ J, c j * x^j| ≤ b)
    (hb : |a - ∑ j ∈ J, c j * (ratio i*x)^j| ≤ b) :
    |a - ∑ j ∈ J, c j * multiplierAt i j * x^j| ≤ lossAt i * b := by
  let q := ratio i
  have hp : 0 ≤ q^i := pow_nonneg (ratio_mem hi).1.le _
  have hd : 0 < 1-q^i := sub_pos.mpr
    (pow_lt_one₀ (ratio_mem hi).1.le (ratio_mem hi).2 hi.ne')
  have he : (1-q^i) * (a - ∑ j ∈ J, c j * multiplierAt i j * x^j) =
      (a - ∑ j ∈ J, c j*(q*x)^j) - q^i * (a - ∑ j ∈ J, c j*x^j) := by
    rw [mul_sub,Finset.mul_sum]
    have hh : (∑ j ∈ J, (1-q^i) * (c j * multiplierAt i j * x^j)) =
        (∑ j ∈ J, c j*(q*x)^j) - q^i * ∑ j ∈ J, c j*x^j := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (1-q^i) * (c j * ((q^j-q^i)/(1-q^i)) * x^j) = _
      rw [mul_pow]
      field_simp
    rw [hh]
    ring
  apply le_of_mul_le_mul_left _ hd
  conv_lhs => lhs; rw [← abs_of_pos hd]
  rw [← abs_mul,he,← mul_assoc,loss_eq hi]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hp,add_mul,one_mul]
  exact add_le_add hb (mul_le_mul_of_nonneg_left ha hp)

theorem product_filter (R : Finset ℕ) (hr : ∀ i ∈ R, 0 < i) (c : ℕ → ℝ) (b : ℝ)
    (he : ∀ x ∈ Set.Icc (∏ i ∈ R, ratio i) 1, |a - ∑ j ∈ J, c j * x^j| ≤ b) :
    |a - modified J c R| ≤ (∏ i ∈ R, lossAt i) * b := by
  induction R using Finset.induction_on generalizing c b with
  | empty => simpa [modified] using he 1 (by simp)
  | @insert i R hi ih =>
    have h := hr i (Finset.mem_insert_self _ _)
    have hr' : ∀ j ∈ R, 0 < j := fun j hj ↦ hr j (Finset.mem_insert_of_mem hj)
    have hp : 0 ≤ ∏ j ∈ R, ratio j :=
      Finset.prod_nonneg fun j hj ↦ (ratio_mem (hr' j hj)).1.le
    rw [Finset.prod_insert hi] at he ⊢
    have hh : modified J c (insert i R) =
        modified J (fun j ↦ c j * multiplierAt i j) R := by
      simp only [modified,Finset.prod_insert hi,mul_assoc]
    rw [hh,mul_comm (lossAt i),mul_assoc]
    refine ih hr' _ _ fun x hx ↦ move_rate J a h c b x ?_ ?_
    · exact he x ⟨(mul_le_of_le_one_left hp (ratio_mem h).2.le).trans hx.1,hx.2⟩
    · exact he _ ⟨mul_le_mul_of_nonneg_left hx.1 (ratio_mem h).1.le,
        (mul_le_of_le_one_right (ratio_mem h).1.le hx.2).trans (ratio_mem h).2.le⟩

theorem filter_bound {m : ℕ} (R : Finset ℕ) (hr : ∀ i ∈ R, 0 < i ∧ i ≤ m)
    (hc : ∑ i ∈ R, charge i ≤ 1/4) (c : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (he : ∀ x ∈ Set.Icc (3/4:ℝ) 1, |a - ∑ j ∈ J, c j * x^j| ≤ b) :
    |a - modified J c R| ≤ ((m:ℝ)+1)^2 * b := by
  exact (product_filter J a R (fun i hi ↦ (hr i hi).1) c b
    (fun x hx ↦ he x ⟨(product_lower R hc).trans hx.1,hx.2⟩)).trans
      (mul_le_mul_of_nonneg_right (loss_major R hr) hb)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
