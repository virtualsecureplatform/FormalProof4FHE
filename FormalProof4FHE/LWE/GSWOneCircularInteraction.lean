import FormalProof4FHE.LWE.GSWOneCircularDifferenceFamily
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Exact cancellation of interactions involving fewer than r controls

A set S specifies which control messages are independently resampled.
Averaging the indicator U ⊆ S over the sets of size j gives a polynomial
of degree at most |U| in j. -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Interaction
open Polynomial Extrapolate

abbrev Groups (n : ℕ) := Finset (Fin n)

def layer (n j : ℕ) := (Finset.univ : Groups n).powersetCard j

theorem count (n j : ℕ) : (layer n j).card = n.choose j := by
  simp [layer]

variable {n : ℕ}

noncomputable def mean (F : Groups n → ℝ) (j : ℕ) :=
  (∑ S ∈ layer n j, F S) / (n.choose j : ℝ)

def monomialAt (U S : Groups n) : ℝ := if U ⊆ S then 1 else 0

theorem monomial_mean (U : Groups n) (j : ℕ) (hj : j ≤ n) :
    mean (monomialAt U) j = (j.choose U.card : ℝ) / n.choose U.card := by
  have hu := Finset.card_le_univ U
  rw [Fintype.card_fin] at hu
  have h₁ : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have h₂ : (n.choose U.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hu).ne'
  unfold mean monomialAt layer
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases h : U.card ≤ j
  · rw [Finset.card_filter_powersetCard_subset U _ j (Finset.subset_univ _) h,
      Finset.card_univ, Fintype.card_fin, div_eq_div_iff h₁ h₂,
      mul_comm _ (n.choose U.card : ℝ), mul_comm _ (n.choose j : ℝ)]
    exact_mod_cast (Nat.choose_mul (n := n) h).symm
  · have he : ((Finset.univ : Groups n).powersetCard j).filter (U ⊆ ·) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro S hs
      obtain ⟨hm, hi⟩ := Finset.mem_filter.mp hs
      exact h ((Finset.card_le_card hi).trans (Finset.mem_powersetCard.mp hm).2.le)
    simp [he, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

noncomputable def basis (U : Groups n) : ℝ[X] :=
  descPochhammer ℝ U.card * C ((U.card.factorial : ℝ) * n.choose U.card)⁻¹

theorem eval_basis (U : Groups n) (j : ℕ) (hj : j ≤ n) :
    (basis U).eval (j : ℝ) = mean (monomialAt U) j := by
  have hf : (U.card.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [basis, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, monomial_mean U j hj]
  rw [← div_eq_mul_inv, mul_div_mul_left _ _ hf]

theorem degree_basis (U : Groups n) : (basis U).natDegree ≤ U.card := by
  exact natDegree_mul_le.trans (by rw [descPochhammer_natDegree, natDegree_C, add_zero])

noncomputable def coeff (F : Groups n → ℝ) (S : Groups n) : ℝ :=
  F S - ∑ U ∈ (S.powerset.erase S).attach, coeff F U.val
termination_by S.card
decreasing_by
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp U.property
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hm, hne⟩)

theorem expand (F : Groups n → ℝ) (S : Groups n) :
    F S = ∑ U : Groups n, coeff F U * monomialAt U S := by
  simp only [monomialAt, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hs : Finset.univ.filter (fun U ↦ U ⊆ S) = S.powerset := by ext; simp
  rw [hs, ← Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl S))]
  conv_rhs => rhs; rw [coeff]
  rw [Finset.sum_attach]
  ring

noncomputable def high (r : ℕ) (F : Groups n → ℝ) (S : Groups n) :=
  ∑ U ∈ Finset.univ.filter (fun U : Groups n ↦ r ≤ U.card), coeff F U * monomialAt U S

theorem mean_expand (F : Groups n → ℝ) (j : ℕ) :
    mean F j = ∑ U : Groups n, coeff F U * mean (monomialAt U) j := by
  unfold mean
  conv_lhs => enter [1, 2, S]; rw [expand F S]
  rw [Finset.sum_comm, Finset.sum_div]
  simp only [← Finset.mul_sum, mul_div_assoc]

theorem cancel (F : Groups n → ℝ) (r d : ℕ) (hn : d*r^2 ≤ n) :
    difference d r (mean F) = difference d r (mean (high r F)) := by
  have hc (U : Groups n) (hu : U.card < r) :
      ∑ i ∈ Finset.range (2*r+1), Extrapolate.weight r i *
        (coeff F U * mean (monomialAt U) (node d r i)) = 0 := by
    rw [← mul_zero (coeff F U), ← annihilate d (basis U) ((degree_basis U).trans_lt hu),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : node d r i ≤ n := by
      by_cases h : i = r
      · simp [h, node_center]
      · exact (node_range (d := d) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) h).2.trans hn
    rw [eval_basis U _ hle, mul_left_comm]
  have he (j : ℕ) : mean (high r F) j =
      ∑ U ∈ Finset.univ.filter (fun U : Groups n ↦ r ≤ U.card), coeff F U * mean (monomialAt U) j := by
    unfold mean high
    rw [Finset.sum_comm, Finset.sum_div]
    simp only [← Finset.mul_sum, mul_div_assoc]
  unfold difference
  simp_rw [he, mean_expand F, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (2*r+1))]
  congr 1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun U _ hu ↦ hc U ?_
  simpa using hu

end FormalProof4FHE.LWE.GSWOneCircular.Interaction
