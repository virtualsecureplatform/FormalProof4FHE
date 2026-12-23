import FormalProof4FHE.LWE.GSWOneCircularSymmetric

/-! # Suppression of the remaining interactions on layers up to half the controls -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Interaction
open GSWSampling Extrapolate

theorem choose_scale {j n : ℕ} (hj : 2*j ≤ n) (k : ℕ) :
    2^k * j.choose k ≤ n.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [mul_assoc, Nat.choose_succ_right_eq, Nat.choose_succ_right_eq, pow_succ]
    calc
      _ = 2^k * j.choose k * (2 * (j-k)) := by ring
      _ ≤ _ := Nat.mul_le_mul ih (by omega)

variable {n : ℕ}

theorem monomial_bound (U : Groups n) (j r : ℕ) (hj : 2*j ≤ n) (hr : r ≤ U.card) :
    |mean (monomialAt U) j| ≤ (1/2 : ℝ)^r := by
  have hu := Finset.card_le_univ U
  rw [Fintype.card_fin] at hu
  have hn : (0 : ℝ) < n.choose U.card := by exact_mod_cast Nat.choose_pos hu
  rw [monomial_mean U j (by omega), abs_of_nonneg (by positivity), div_pow, one_pow,
    div_le_div_iff₀ hn (by positivity), one_mul, mul_comm]
  exact_mod_cast (Nat.mul_le_mul_right (j.choose U.card)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hr)).trans (choose_scale hj U.card)

noncomputable def mass (r : ℕ) (F : Groups n → ℝ) :=
  ∑ U ∈ Finset.univ.filter (fun U : Groups n ↦ r ≤ U.card),
    if 2 * U.card ≤ n then |coeff F U| * (1/2 : ℝ)^(U.card - r) else 0

theorem high_le (F : Groups n → ℝ) (j r : ℕ) (hj : 2*j ≤ n) :
    |mean (high r F) j| ≤ mass r F * (1/2 : ℝ)^r := by
  have he : mean (high r F) j =
      ∑ U ∈ Finset.univ.filter (fun U : Groups n ↦ r ≤ U.card), coeff F U * mean (monomialAt U) j := by
    unfold mean high
    rw [Finset.sum_comm, Finset.sum_div]
    simp only [← Finset.mul_sum, mul_div_assoc]
  rw [he, mass, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun U hu ↦ ?_)
  rw [abs_mul]
  by_cases h : 2 * U.card ≤ n
  · rw [ite_eq_left h, mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.mem_filter.mp hu).2]
    exact mul_le_mul_of_nonneg_left (monomial_bound U j _ hj le_rfl) (abs_nonneg _)
  · rw [ite_eq_right h, monomial_mean U j (by omega),
      Nat.choose_eq_zero_of_lt (by omega : j < U.card)]
    simp

theorem high_difference (F : Groups n → ℝ) (d r : ℕ) (hr : 0 < r) (hn : 2*(d*r^2) ≤ n) :
    |difference d r (mean (high r F))| ≤
      ((2*r+1 : ℕ) : ℝ) * (mass r F * (1/2 : ℝ)^r) := by
  apply approximation d r _ 0 (by simpa using hr)
  intro i hi
  have he : node d r i ≤ d*r^2 := by
    by_cases hh : i = r
    · simp [hh, node_center]
    · exact (node_range hi hh).2
  simpa using high_le F (node d r i) r (by omega)

variable {q d : ℕ} [NeZero q] (h : d ≤ n) (r : ℕ)
  (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)

theorem advantage_le_mass (hr : 0 < r) (hn : 2*(d*r^2) ≤ n) :
    advantage g n p χ D ≤ ((2*r+1 : ℕ) : ℝ) * (mass r (gap χ g p D) * (1/2 : ℝ)^r) +
      (2 * ((2*r+1 : ℕ) : ℝ)) *
        LearningWithErrors.realAdvantage (binary d (errorCount g n p) χ) (Interaction.reduction h r g p D) :=
  (Interaction.bound h r χ g p D (by omega)).trans
    (add_le_add (high_difference _ _ _ hr hn) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.Interaction
