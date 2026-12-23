import FormalProof4FHE.LWE.GSWOneCircularTangentFresh

/-! # Stability under a uniform error in row acceptance probabilities -/

open scoped BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
open Interaction Extrapolate

variable {n : ℕ} (F G : Groups n → ℝ) (c ε : ℝ)

theorem layer_stable (hp : ∀ S, |F S - (G S - c)| ≤ ε) (t : ℕ) (ht : t ≤ n) :
    |mean (thin F) t - mean (thin G) t - (-c)| ≤ ε := by
  have h (S : Groups n) : |thin F S - thin G S - (-c)| ≤ ε := by
    rw [thin, thin, ← Finset.expect_sub_distrib]
    have hh : (𝔼 T : Groups n, (-c)) = -c := Finset.expect_const Finset.univ_nonempty _
    conv_lhs => arg 1; rhs; rw [← hh]
    rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun T _ ↦ ?_)
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hp (S ∩ T)
  have hn : (0:ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos ht
  have he : mean (thin F) t - mean (thin G) t - (-c) =
      (∑ S ∈ layer n t, (thin F S - thin G S - (-c))) / (n.choose t : ℝ) := by
    rw [mean, mean, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      count, nsmul_eq_mul, sub_div, sub_div, mul_div_cancel_left₀ _ hn.ne']
  rw [he, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (fun S _ ↦ h S)).trans_eq (by
    rw [Finset.sum_const, count, nsmul_eq_mul, mul_comm])

noncomputable def transform (d r : ℕ) :=
  (-1 : ℝ)^r * difference d r (mean (high r (thin F)))

theorem stable {d r : ℕ} (hr : 0 < r) (hn : d*r^2 ≤ n)
    (hp : ∀ S, |F S - (G S - c)| ≤ ε) :
    |transform F d r - transform G d r| ≤ ((2*r+1 : ℕ) : ℝ) * ε := by
  rw [transform, transform, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    ← cancel _ _ _ hn, ← cancel _ _ _ hn]
  let f := fun t ↦ mean (thin F) t - mean (thin G) t
  have he : difference d r (mean (thin F)) - difference d r (mean (thin G)) = difference d r f := by
    simp only [difference, f, mul_sub, Finset.sum_sub_distrib, sub_div]
  rw [he]
  apply approximation d r f (Polynomial.C (-c)) (by simpa using hr)
  intro i hi
  have ht : node d r i ≤ n := by
    by_cases h : i = r
    · simp [h, node_center]
    exact (node_range hi h).2.trans hn
  rw [Polynomial.eval_C]
  exact layer_stable F G c ε hp _ ht

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
