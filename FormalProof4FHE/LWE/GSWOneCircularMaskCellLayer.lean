import FormalProof4FHE.LWE.GSWOneCircularMaskCellAverage

/-! # Counting one-column insertions between consecutive subset sizes -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell
open Interaction Extrapolate


open Complement.Single
variable {n : ℕ} (F : Groups n → ℝ)

theorem outward (j : ℕ) (hj : j < n) :
    (n:ℝ) * (∑ S ∈ layer n j, rise F S) =
      ((n-j:ℕ):ℝ) * (n.choose j:ℝ) * (mean F j - mean F (j+1)) := by
  rw [← radial F j hj, ball F j hj]
  have hl (t : ℕ) : (Finset.univ.filter fun S : Groups n ↦ S.card = t) = layer n t := by
    ext; simp [layer]
  rw [← hl j, Finset.sum_filter, Finset.mul_sum]
  have he (S : Groups n) : (n:ℝ) * (if S.card = j then rise F S else 0) =
      ∑ i, ((if S.card = j ∧ i ∉ S then F S else 0) -
        (if S.card = j ∧ i ∉ S then F (toggle i S) else 0)) := by
    by_cases hs : S.card = j
    · have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have ht (i : Fin n) : (if S.card = j ∧ i ∉ S then F S else 0) -
          (if S.card = j ∧ i ∉ S then F (toggle i S) else 0) = F S - F (insert i S) := by
        by_cases hi : i ∈ S <;> simp [hs, hi, toggle, Finset.insert_eq_of_mem]
      simp_rw [ht]
      simp [hs, rise, Fintype.expect_eq_sum_div_card, Finset.sum_sub_distrib,
        mul_sub, mul_div_cancel₀ _ hn]
    simp [hs]
  simp_rw [he]
  rw [Finset.sum_comm]
  have hr (i : Fin n) : (∑ S : Groups n, if S.card = j ∧ i ∉ S then F (toggle i S) else 0) =
      ∑ S : Groups n, if S.card = j+1 ∧ i ∈ S then F S else 0 := by
    refine Fintype.sum_equiv (involutive i).toPerm _ _ fun S ↦ ?_
    by_cases hi : i ∈ S <;> simp [toggle, hi]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_sub_distrib, hr, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp_rw [← boundary F, flux F j, Finset.sum_sub_distrib]
  simp only [← Finset.sum_filter, hl, Finset.mul_sum]

variable {α : Type} (P Q : ProbComp α) (K : Groups n → α → ProbComp Bool) [NeZero n]

def stage (j : Fin n) :=
  let _ : NeZero (n-j.val) := ⟨by omega⟩
  Complement.Single.gate 1 (n-j.val) (uniformTest K j.val j.isLt.le)

theorem stage_eq (he : ∀ S, delta P Q (K S) = rise F S) (j : Fin n) :
    delta P Q (stage K j) = (mean F j.val - mean F (j.val+1)) / n := by
  let _ : NeZero (n-j.val) := ⟨by omega⟩
  have hz : delta P Q (fun _ ↦ pure false) = 0 := by simp [delta, score]
  have ht := uniformTest_eq K j.val j.isLt.le P Q (fun _ ↦ pure false)
  simp only [hz, sub_zero, mean, he] at ht
  unfold stage
  rw [Complement.Single.gate_eq P Q _ _ (by omega), ht, Nat.cast_one, one_mul]
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hu : (0:ℝ) < (n-j.val:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt j.isLt
  have hc : (0:ℝ) < n.choose j.val := by exact_mod_cast Nat.choose_pos j.isLt.le
  field_simp
  linear_combination outward F j.val j.isLt

theorem telescope (he : ∀ S, delta P Q (K S) = rise F S) :
    (n:ℝ)^2 * delta P Q (Color.mix (stage K)) = F ∅ - F Finset.univ := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [Color.mix_delta, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp_rw [stage_eq F P Q K he]
  have hu : layer n n = {Finset.univ} := by
    unfold layer
    conv_lhs => arg 1; rw [← Fintype.card_fin n, ← Finset.card_univ]
    exact Finset.powersetCard_self _
  have ht : (∑ i : Fin n, (mean F i.val - mean F (i.val+1))) = mean F 0 - mean F n := by
    rw [Finset.sum_fin_eq_sum_range, ← Finset.sum_range_sub' (mean F) n]
    exact Finset.sum_congr rfl fun i hi ↦ dite_eq_left (Finset.mem_range.mp hi)
  rw [← Finset.sum_div, ht, show mean F 0 = F ∅ by simp [mean, layer],
    show mean F n = F Finset.univ by simp [mean, hu]]
  field_simp

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell
