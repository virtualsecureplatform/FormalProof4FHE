import FormalProof4FHE.LWE.GSWOneCircularComplementFamily

/-! # Summing random single-coordinate differences inside a Hamming ball -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement.Single
open Interaction Extrapolate

variable {n : ℕ}

def toggle (i : Fin n) (S : Groups n) := if i ∈ S then S.erase i else insert i S

theorem involutive (i : Fin n) : Function.Involutive (toggle i) := by
  intro S
  by_cases h : i ∈ S <;> simp [toggle, h]

theorem member (i u : Fin n) (S : Groups n) :
    u ∈ toggle i S ↔ (u = i ∧ i ∉ S) ∨ (u ≠ i ∧ u ∈ S) := by
  unfold toggle
  split <;> simp <;> grind

variable (F : Groups n → ℝ)
noncomputable def gradient (S : Groups n) := F S - 𝔼 i, F (toggle i S)

theorem boundary (j : ℕ) (i : Fin n) (S : Groups n) :
    (if S.card ≤ j then F S else 0) - (if (toggle i S).card ≤ j then F S else 0) =
      (if S.card = j ∧ i ∉ S then F S else 0) -
      (if S.card = j+1 ∧ i ∈ S then F S else 0) := by
  by_cases hi : i ∈ S
  · have hp := Finset.card_pos.mpr ⟨i,hi⟩
    rw [toggle, ite_eq_left hi, Finset.card_erase_of_mem hi]
    split_ifs <;> grind
  rw [toggle, ite_eq_right hi, Finset.card_insert_of_notMem hi]
  split_ifs <;> grind

theorem flux (j : ℕ) (S : Groups n) :
    (∑ i, ((if S.card ≤ j then F S else 0) -
      (if (toggle i S).card ≤ j then F S else 0))) =
    (if S.card = j then ((n-j:ℕ):ℝ) * F S else 0) -
    (if S.card = j+1 then ((j:ℝ)+1) * F S else 0) := by
  simp_rw [boundary F, Finset.sum_sub_distrib]
  by_cases hs : S.card = j
  · simp only [hs, true_and, show j ≠ j+1 by omega, false_and, ite_true, ite_false,
      Finset.sum_const_zero, sub_zero]
    rw [← Finset.sum_filter, show (Finset.univ.filter fun i ↦ i ∉ S) = Sᶜ by ext; simp]
    simp [Finset.card_compl, hs]
  by_cases ht : S.card = j+1
  · simp [ht]
  simp [hs, ht]

theorem ball (j : ℕ) (hj : j < n) :
    (n:ℝ) * (∑ S : Groups n, if S.card ≤ j then gradient F S else 0) =
      ((n-j:ℕ):ℝ) * (∑ S ∈ layer n j, F S) -
        ((j:ℝ)+1) * (∑ S ∈ layer n (j+1), F S) := by
  have he (S : Groups n) : (n:ℝ) * (if S.card ≤ j then gradient F S else 0) =
      ∑ i, ((if S.card ≤ j then F S else 0) -
        (if S.card ≤ j then F (toggle i S) else 0)) := by
    by_cases hs : S.card ≤ j
    · have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp [hs, gradient, Fintype.expect_eq_sum_div_card, Finset.sum_sub_distrib,
        mul_sub, mul_div_cancel₀ _ hn]
    simp [hs]
  rw [Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_comm]
  have hr (i : Fin n) : (∑ S : Groups n, if S.card ≤ j then F (toggle i S) else 0) =
      ∑ S : Groups n, if (toggle i S).card ≤ j then F S else 0 := by
    have h := Equiv.sum_comp (involutive i).toPerm
      (fun S ↦ if (toggle i S).card ≤ j then F S else 0)
    simpa only [Function.Involutive.coe_toPerm, involutive i _] using h
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_sub_distrib, hr, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp_rw [flux F j, Finset.sum_sub_distrib]
  have hl (t : ℕ) : (Finset.univ.filter fun S : Groups n ↦ S.card = t) = layer n t := by
    ext; simp [layer]
  simp only [← Finset.sum_filter, hl, Finset.mul_sum]

theorem radial (j : ℕ) (hj : j < n) :
    (n:ℝ) * (∑ S : Groups n, if S.card ≤ j then gradient F S else 0) =
      ((n-j:ℕ):ℝ) * (n.choose j:ℝ) * (mean F j - mean F (j+1)) := by
  have hp : (n.choose j:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj.le).ne'
  have hq : (n.choose (j+1):ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have hc : ((n-j:ℕ):ℝ) * (n.choose j:ℝ) =
      ((j:ℝ)+1) * (n.choose (j+1):ℝ) := by
    rw [mul_comm, mul_comm ((j:ℝ)+1)]
    exact_mod_cast (Nat.choose_succ_right_eq n j).symm
  rw [ball F j hj, mul_sub, mean, mean, mul_assoc, mul_div_cancel₀ _ hp, hc,
    mul_assoc, mul_div_cancel₀ _ hq]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement.Single
