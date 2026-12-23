import FormalProof4FHE.LWE.GSWOneCircularTangentGridFamily

/-! # Signed partial sums across interaction orders -/

open scoped BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
open Interaction Extrapolate

theorem by_parts (f g : ℕ → ℝ) (n : ℕ) (B : ℝ)
    (hf : ∀ m ≤ n+1, |∑ j ∈ Finset.range m, f j| ≤ B)
    (hg : Antitone g) (hn : 0 ≤ g n) :
    |∑ j ∈ Finset.range (n+1), f j * g j| ≤ B * g 0 := by
  simp_rw [← smul_eq_mul, Finset.sum_range_by_parts' f g (n+1), smul_eq_mul, Nat.add_sub_cancel]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hn]
  have hs : |∑ i ∈ Finset.range n, (∑ j ∈ Finset.range (i+1), f j) * (g (i+1) - g i)| ≤
      B * (g 0 - g n) := by
    rw [← Finset.sum_range_sub' g n, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have h := hg (Nat.le_succ i)
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact mul_le_mul_of_nonneg_right (hf _ (by have := Finset.mem_range.mp hi; omega))
      (sub_nonneg.mpr h)
  exact (add_le_add (mul_le_mul_of_nonneg_right (hf _ le_rfl) hn) hs).trans_eq (by ring)

noncomputable def factor (n t j : ℕ) : ℝ := 2^j * (t.choose j : ℝ) / n.choose j

theorem factor_nonneg (n t j : ℕ) : 0 ≤ factor n t j := by unfold factor; positivity

theorem factor_anti {n t : ℕ} (ht : 2*t ≤ n) : Antitone (factor n t) := by
  apply antitone_nat_of_succ_le
  intro j
  by_cases h : j+1 ≤ t
  · have hn : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (show j ≤ n by omega)
    have hn' : (0:ℝ) < n.choose (j+1) := by
      exact_mod_cast Nat.choose_pos (show j+1 ≤ n by omega)
    rw [factor, factor, div_le_div_iff₀ hn' hn]
    have he : 2^(j+1) * t.choose (j+1) * n.choose j ≤ 2^j * t.choose j * n.choose (j+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
      rw [Nat.succ_eq_add_one]
      calc
        _ = (2^j * t.choose j * n.choose j) * (2*(t-j)) := by
          calc
            _ = 2^j * 2 * (t.choose (j+1) * (j+1)) * n.choose j := by rw [pow_succ]; ring
            _ = _ := by rw [Nat.choose_succ_right_eq]; ring
        _ ≤ (2^j * t.choose j * n.choose j) * (n-j) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by rw [mul_assoc _ (n.choose j), ← Nat.choose_succ_right_eq]; ring
    exact_mod_cast he
  · rw [factor, Nat.choose_eq_zero_of_lt (by omega : t < j+1), Nat.cast_zero,
      mul_zero, zero_div]
    exact factor_nonneg _ _ _

variable {n : ℕ} (F : Groups n → ℝ) (r : ℕ)

noncomputable def signedOrder (j : ℕ) :=
  if r ≤ j then Color.total F j * (1/4 : ℝ)^j else 0

noncomputable def prefixSum (m : ℕ) := ∑ j ∈ Finset.range m, signedOrder F r j

theorem layer_prefix {t : ℕ} (ht : 2*t ≤ n) (B : ℝ)
    (hp : ∀ m ≤ t+1, |prefixSum F r m| ≤ B) :
    |mean (high r (thin F)) t| ≤ B * factor n t r := by
  let g := fun j ↦ factor n t (max r j)
  have hg : Antitone g := fun _ _ h ↦ factor_anti ht (max_le_max le_rfl h)
  have he : mean (high r (thin F)) t =
      ∑ j ∈ Finset.range (n+1), signedOrder F r j * g j := by
    rw [grouped _ _ _ (by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : r ≤ j
    · rw [signedOrder, ite_eq_left h, ite_eq_left h]
      unfold g factor
      rw [max_eq_right h, show (1/4 : ℝ)^j = (1/2 : ℝ)^j * (1/2 : ℝ)^j by
        rw [← mul_pow]; norm_num]
      have hz : (1/2 : ℝ)^j * 2^j = 1 := by rw [← mul_pow]; norm_num
      linear_combination -(Color.total F j * (1/2 : ℝ)^j * (t.choose j : ℝ) / n.choose j) * hz
    · simp [signedOrder, h]
  have hs : (∑ j ∈ Finset.range (t+1), signedOrder F r j * g j) =
      ∑ j ∈ Finset.range (n+1), signedOrder F r j * g j := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have h : t < max r j := by simp only [Finset.mem_range] at hj; omega
    simp [g, factor, Nat.choose_eq_zero_of_lt h]
  rw [he, ← hs]
  simpa only [g, max_eq_left (Nat.zero_le r)] using
    by_parts (signedOrder F r) g t B hp hg (factor_nonneg _ _ _)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
