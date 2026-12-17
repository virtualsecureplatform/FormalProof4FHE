import FormalProof4FHE.LWE.GSWOneCircularTangentGrid

/-! # Signed order totals under fair vertex selection -/

open scoped BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
open Interaction Extrapolate

variable {n : ℕ} (F : Groups n → ℝ)

theorem inclusion (A : Groups n) : (𝔼 T, monomialAt A T) = (1/2 : ℝ)^A.card := by
  let E : Equiv.Perm (Groups n) := ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
  have h : Finset.univ.filter (fun T : Groups n ↦ A ⊆ E T) = Aᶜ.powerset := by
    ext T
    simp [E, Finset.subset_compl_comm]
  have hc : A.card ≤ n := by simpa using Finset.card_le_univ A
  rw [Fintype.expect_eq_sum_div_card, ← Equiv.sum_comp E, Fintype.card_finset,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  unfold monomialAt
  rw [← Finset.sum_filter, h, Finset.sum_const, Finset.card_powerset, Finset.card_compl,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow,
    div_eq_div_iff (by positivity) (by positivity), ← pow_add, Nat.sub_add_cancel hc, one_mul]

theorem thin_coeff (A : Groups n) :
    coeff (thin F) A = coeff F A * (1/2 : ℝ)^A.card := by
  rw [← one_mul (coeff _ A)]
  apply Internal.Shuffle.unique _ (fun B ↦ coeff F B * (1/2 : ℝ)^B.card)
  intro S
  rw [one_mul, thin]
  conv_lhs => enter [2, T]; rw [Interaction.expand F (S ∩ T)]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [← inclusion, Finset.mul_expect, Finset.expect_mul]
  refine Finset.expect_congr rfl fun T _ ↦ ?_
  simp only [monomialAt, Finset.subset_inter_iff]
  split_ifs <;> simp_all

noncomputable def orderMass (r : ℕ) :=
  ∑ j ∈ Finset.range (n+1), if r ≤ j ∧ 2*j ≤ n then
    |Color.total F j| * (1/4 : ℝ)^(j-r) else 0

theorem grouped (r t : ℕ) (ht : t ≤ n) :
    mean (high r (thin F)) t =
      ∑ j ∈ Finset.range (n+1), if r ≤ j then
        Color.total F j * (1/2 : ℝ)^j * ((t.choose j : ℝ) / n.choose j) else 0 := by
  have hr : ∀ S ∈ (Finset.univ : Finset (Groups n)), S.card ∈ Finset.range (n+1) :=
    fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
  have he : mean (high r (thin F)) t =
      ∑ U ∈ Finset.univ.filter (fun U : Groups n ↦ r ≤ U.card),
        coeff (thin F) U * mean (monomialAt U) t := by
    unfold mean high
    rw [Finset.sum_comm, Finset.sum_div]
    simp only [← Finset.mul_sum, mul_div_assoc]
  rw [he, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Color.total, Finset.sum_mul, Finset.sum_mul, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [thin_coeff, monomial_mean _ t ht, (Finset.mem_filter.mp hU).2]

theorem grouped_bound (r t : ℕ) (ht : 2*t ≤ n) :
    |mean (high r (thin F)) t| ≤ orderMass F r * (1/4 : ℝ)^r := by
  rw [grouped F r t (by omega), orderMass, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases h : r ≤ j
  · rw [ite_eq_left h]
    by_cases hj : 2*j ≤ n
    · rw [ite_eq_left (And.intro h hj), mul_assoc |Color.total F j|, ← pow_add, Nat.sub_add_cancel h,
        show (1/4 : ℝ) = 1/2 * (1/2) by norm_num, mul_pow, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ)^j),
        abs_of_nonneg (by positivity : 0 ≤ (t.choose j : ℝ) / n.choose j), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hp : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (by omega : j ≤ n)
      rw [div_pow, one_pow, div_le_div_iff₀ hp (by positivity), one_mul, mul_comm]
      exact_mod_cast choose_scale ht j
    · rw [Nat.choose_eq_zero_of_lt (by omega : t < j)]
      simp [hj]
  · simp [h]

theorem residual_bound {d r : ℕ} (hr : 0 < r) (hn : 2*(d*r^2) ≤ n) :
    |difference d r (mean (high r (thin F)))| ≤
      ((2*r+1 : ℕ) : ℝ) * (orderMass F r * (1/4 : ℝ)^r) := by
  apply approximation d r _ 0 (by simpa using hr)
  intro i hi
  have he : node d r i ≤ d*r^2 := by
    by_cases hh : i = r
    · simp [hh, node_center]
    · exact (node_range hi hh).2
  simpa using grouped_bound F r (node d r i) (by omega)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
