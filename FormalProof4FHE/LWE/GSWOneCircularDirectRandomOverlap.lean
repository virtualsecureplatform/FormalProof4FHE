import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalIntervalFamily

/-! # Overlap of two uniformly chosen sets of pinned guesses -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared.Random
open GSWSampling GSWSelfKey Prediction Restriction Interaction Extrapolate BinaryGuessCheck

variable {d m b : ℕ}

theorem choose_square (hd : m ≤ d) (hm : m^2 ≤ d*b) (i : ℕ) :
    (m.choose i)^2 * i.factorial ≤ d.choose i * b^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases hi : i < m
    · have ht : (m-i)^2 ≤ (d-i)*b := by
        by_cases hb : m ≤ b
        · rw [pow_two]
          exact Nat.mul_le_mul (by omega) (by omega)
        have he : (m-i)^2 + i*b ≤ m^2 := by
          conv_rhs => rw [← Nat.sub_add_cancel hi.le]
          nlinarith [Nat.mul_le_mul_left i (by omega : b ≤ (m-i)+i), Nat.zero_le ((m-i)*i)]
        rw [Nat.sub_mul]
        omega
      apply le_of_mul_le_mul_right _ (by omega : 0 < i+1)
      calc
        _ = (m.choose (i+1) * (i+1))^2 * i.factorial := by rw [Nat.factorial_succ]; ring
        _ = ((m.choose i)^2 * i.factorial) * (m-i)^2 := by rw [Nat.choose_succ_right_eq]; ring
        _ ≤ (d.choose i * b^i) * ((d-i)*b) := Nat.mul_le_mul ih ht
        _ = d.choose (i+1) * b^(i+1) * (i+1) := by
          rw [show d.choose (i+1) * b^(i+1) * (i+1) =
            d.choose (i+1) * (i+1) * b^(i+1) by ring, Nat.choose_succ_right_eq]
          ring
    · simp [Nat.choose_eq_zero_of_lt (show m < i+1 by omega)]

theorem expansion (S T : Groups d) :
    (2:ℝ)^(S ∩ T).card = ∑ U ∈ S.powerset, monomialAt U T := by
  have he : S.powerset.filter (· ⊆ T) = (S ∩ T).powerset := by
    ext U
    simp [Finset.subset_inter_iff]
  unfold monomialAt
  rw [← Finset.sum_filter, he, Finset.sum_const, Finset.card_powerset]
  simp

theorem layer_expect (F : Groups d → ℝ) :
    (𝔼 S ∈ layer d m, F S) = mean F m := by
  rw [mean, Finset.expect_eq_sum_div_card, Interaction.count]

theorem overlap (hd : m ≤ d) (hm : m^2 ≤ d*b) (S : Groups d) (hS : S ∈ layer d m) :
    (𝔼 T ∈ layer d m, (2:ℝ)^(S ∩ T).card) ≤ (4:ℝ)^b := by
  have hs := (Finset.mem_powersetCard.mp hS).2
  simp_rw [expansion, Finset.expect_sum_comm, layer_expect, fun U ↦ monomial_mean U m hd]
  rw [Finset.sum_powerset_apply_card (fun i ↦ (m.choose i:ℝ) / d.choose i), hs]
  have ht : Real.exp b ≤ (4:ℝ)^b := by
    rw [← mul_one (b:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
  refine le_trans ?_ ((Real.sum_le_exp_of_nonneg (Nat.cast_nonneg b) (m+1)).trans ht)
  apply Finset.sum_le_sum
  intro i hi
  rw [nsmul_eq_mul, ← mul_div_assoc, ← pow_two]
  have hp : 0 < (d.choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos (show i ≤ d by have := Finset.mem_range.mp hi; omega)
  rw [div_le_div_iff₀ hp (by positivity), mul_comm ((b:ℝ)^i)]
  exact_mod_cast choose_square hd hm i

theorem quadratic (hd : m ≤ d) (hm : m^2 ≤ d*b) (g : Groups d → ℝ) :
    (𝔼 S ∈ layer d m, 𝔼 T ∈ layer d m, g S * g T * 2^(S ∩ T).card) ≤
      ((4:ℝ)^b) * 𝔼 S ∈ layer d m, (g S)^2 := by
  let B := fun S T : Groups d ↦ (g S)^2 * 2^(S ∩ T).card
  have hb : (𝔼 S ∈ layer d m, 𝔼 T ∈ layer d m, B S T) ≤
      ((4:ℝ)^b) * 𝔼 S ∈ layer d m, (g S)^2 := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun S hS ↦ ?_
    unfold B
    rw [← Finset.mul_expect, mul_comm]
    exact mul_le_mul_of_nonneg_right (overlap hd hm S hS) (sq_nonneg _)
  have ht : (𝔼 S ∈ layer d m, 𝔼 T ∈ layer d m, B T S) =
      𝔼 S ∈ layer d m, 𝔼 T ∈ layer d m, B S T := by rw [Finset.expect_comm]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  refine le_trans ?_ (add_le_add hb (ht.le.trans hb) |>.trans_eq (two_mul _).symm)
  rw [Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun S _ ↦ ?_
  rw [Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun T _ ↦ ?_
  unfold B
  rw [Finset.inter_comm T S, ← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (g S - g T)]) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared.Random
