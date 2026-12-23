import FormalProof4FHE.LWE.GSWOneCircularTangentClique

/-! # Adjacent clique sizes cancel the two-vertex contribution -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique
open Recycle Restriction Prediction GSWSelfKey Interaction Twin

variable {q d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (a : ℕ)
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

theorem mean_sq (j : ℕ) (hj : j ≤ d) :
    (mean (response χ a K) j)^2 ≤ mean (power χ a K) j := by
  have hp : (0 : ℝ) < d.choose j := by exact_mod_cast Nat.choose_pos hj
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (layer d j)
    (fun _ ↦ (1 : ℝ)) (response χ a K)
  simp only [one_mul, one_pow, Finset.sum_const, count, nsmul_eq_mul, mul_one] at hs
  rw [mean, mean, div_pow, div_le_div_iff₀ (by positivity) hp]
  have he : (∑ S ∈ layer d j, (response χ a K S)^2) ≤ ∑ S ∈ layer d j, power χ a K S :=
    Finset.sum_le_sum fun S _ ↦ mean_square _
  calc
    _ ≤ ((d.choose j : ℝ) * ∑ S ∈ layer d j, power χ a K S) * d.choose j :=
      mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left he hp.le)) hp.le
    _ = _ := by ring

theorem next_count (j : ℕ) (hj : 0 < j) (hd : d = 2*j) :
    2^d ≤ (2*(d+1)) * d.choose (j+1) := by
  have hc := Nat.choose_succ_right_eq d j
  rw [show d-j = j by omega] at hc
  have hm := middle_count d
  rw [show d/2 = j by omega] at hm
  have he : d.choose j ≤ 2 * d.choose (j+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < j by omega)
    nlinarith [Nat.mul_le_mul_left (d.choose (j+1)) (show j+1 ≤ 2*j by omega)]
  exact hm.trans ((Nat.mul_le_mul_left _ he).trans_eq (by ring))

noncomputable def blend (j : ℕ) (F : Groups d → ℝ) :=
  ((j+1 : ℝ) * mean F j - (j-1 : ℝ) * mean F (j+1)) / 2

theorem singleton (i : Fin d) : coeff (response χ a K) {i} = 0 := by
  have he : ({i} : Groups d).powerset.erase {i} = {∅} := by
    ext U
    simp [Finset.subset_singleton_iff]
    have hn : (∅ : Groups d) ≠ {i} := by simp
    grind
  rw [coeff, he, Finset.sum_attach, Finset.sum_singleton, coeff]
  simp [Finset.sum_attach, small χ a K {i} (by simp), small χ a K ∅ (by simp)]

theorem weight (U : Groups d) (j : ℕ) (hd : j+1 ≤ d) :
    blend j (monomialAt U) =
      (2 - (U.card : ℝ)) / 2 * ((j+1).choose U.card / (d.choose U.card : ℝ)) := by
  rw [blend, monomial_mean U j (by omega), monomial_mean U (j+1) hd]
  by_cases h : U.card ≤ j+1
  · have he := congrArg (fun x : ℕ ↦ (x : ℝ)) (Nat.choose_mul_succ_eq j U.card)
    simp only [Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, Nat.cast_one] at he
    rw [← mul_div_assoc, mul_comm ((j:ℝ)+1), he]
    ring
  rw [Nat.choose_eq_zero_of_lt (show j < U.card by omega),
    Nat.choose_eq_zero_of_lt (show j+1 < U.card by omega)]
  simp

noncomputable def tail (j : ℕ) (F : Groups d → ℝ) :=
  ∑ U ∈ Finset.univ.filter (fun U : Groups d ↦ 3 ≤ U.card),
    coeff F U * blend j (monomialAt U)

theorem decompose (j : ℕ) (hd : j+1 ≤ d) :
    blend j (response χ a K) = value a χ K 0 + tail j (response χ a K) := by
  have he (F : Groups d → ℝ) :
      blend j F = ∑ U, coeff F U * blend j (monomialAt U) := by
    rw [blend, mean_expand, mean_expand, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun U _ ↦ by unfold blend; ring
  rw [he, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
  congr 1
  · have hm (t : ℕ) (ht : t ≤ d) : mean (monomialAt (∅ : Groups d)) t = 1 := by
      rw [monomial_mean _ _ ht]; simp
    rw [coeff, blend, hm _ (by omega), hm _ hd, small _ _ _ _ (by simp)]
    simp [Finset.sum_attach]
  · unfold tail
    symm
    apply Finset.sum_subset
    · intro U hU
      have h := (Finset.mem_filter.mp hU).2
      exact Finset.mem_erase.mpr ⟨by intro h'; simp [h'] at h, Finset.mem_univ _⟩
    intro U hU hn
    have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1)
    simp at hn
    rcases (show U.card = 1 ∨ U.card = 2 by omega) with h|h
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
      rw [singleton, zero_mul]
    rw [weight _ _ hd, h]
    norm_num

theorem blend_sq (j : ℕ) (hj : 0 < j) (hd : d = 2*j) :
    (blend j (response χ a K))^2 ≤
      (2 * ((d : ℝ)+1)^3) * (4 * LearningWithErrors.realAdvantage
        (binary d (d.choose 2 + d.choose 2) χ) (Twin.test a K guesses)) := by
  rw [← cube]
  let E := 𝔼 S, power χ a K S
  have h (i : ℕ) (hi : i ≤ d) (hc : 2^d ≤ (2*(d+1))*d.choose i) (b : ℝ)
      (hb : b^2 ≤ ((d:ℝ)+1)^2) :
      (b * mean (response χ a K) i)^2 ≤ (2 * ((d:ℝ)+1)^3) * E := by
    have hm := (mean_sq χ a K i hi).trans (layer_bound χ a K i _ hi hc)
    rw [mul_pow]
    refine (mul_le_mul hb hm (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
    unfold E
    push_cast
    ring
  have hc := middle_count d
  rw [show d/2 = j by omega] at hc
  have hjd : (j:ℝ) ≤ d := by exact_mod_cast (show j ≤ d by omega)
  have h₁ := h j (by omega) (hc.trans (Nat.mul_le_mul_right _ (by omega)))
    ((j:ℝ)+1) (by gcongr)
  have h₂ := h (j+1) (by omega) (next_count j hj hd) ((j:ℝ)-1) (by nlinarith)
  unfold blend
  generalize ((j:ℝ)+1) * mean (response χ a K) j = x at *
  generalize ((j:ℝ)-1) * mean (response χ a K) (j+1) = y at *
  unfold E at *
  nlinarith [sq_nonneg (x+y)]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique
