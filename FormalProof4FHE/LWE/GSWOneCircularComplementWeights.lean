import FormalProof4FHE.LWE.GSWOneCircularComplementBall

/-! # Sampling the weights of the single-control comparison -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement.Single
open Interaction Extrapolate

variable {α : Type} (P Q : ProbComp α) {n : ℕ}

def gate (a b : ℕ) [NeZero b] (K : α → ProbComp Bool) :=
  Color.mix fun i : Fin b ↦ if i.val < a then K else fun _ ↦ pure false

theorem gate_eq (a b : ℕ) [NeZero b] (hab : a ≤ b) (K : α → ProbComp Bool) :
    delta P Q (gate a b K) = (a:ℝ) * delta P Q K / b := by
  have hh : (Finset.univ.filter fun i : Fin b ↦ i.val < a).card = a := by
    conv_rhs => rw [← Finset.card_fin a]
    refine Finset.card_bij' (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin a))
      (fun i _ ↦ i.castLE hab) ?_ ?_ ?_ ?_
    · intros; exact Finset.mem_univ _
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
    · intros; rfl
    · intros; rfl
  have hz : delta P Q (fun _ ↦ pure false) = 0 := by simp [delta, score]
  rw [gate, Color.mix_delta, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp_rw [apply_ite (delta P Q), hz]
  rw [← Finset.sum_filter, Finset.sum_const, hh, nsmul_eq_mul]

theorem increasing {b j : ℕ} (hb : b ≤ j) (hj : j ≤ n/2) :
    n.choose b ≤ n.choose j := by
  induction j, hb using Nat.le_induction with
  | base => exact le_rfl
  | succ j hjb ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left hj)

variable (K : Groups n → α → ProbComp Bool)

def level (j b : Fin n) : α → ProbComp Bool :=
  let _ : NeZero (Binomial.binom n j.val) := ⟨by
    rw [Binomial.correct]
    exact Nat.choose_ne_zero j.isLt.le⟩
  if b.val ≤ j.val then gate (Binomial.binom n b.val) (Binomial.binom n j.val)
    (uniformTest K b.val b.isLt.le)
  else fun _ ↦ pure false

theorem level_eq (j b : Fin n) (hj : j.val ≤ n/2) :
    delta P Q (level K j b) =
      (if b.val ≤ j.val then ∑ S ∈ layer n b.val, delta P Q (K S) else 0) /
        (n.choose j.val:ℝ) := by
  have hz : delta P Q (fun _ ↦ pure false) = 0 := by simp [delta, score]
  by_cases hb : b.val ≤ j.val
  · have he := uniformTest_eq K b.val b.isLt.le P Q (fun _ ↦ pure false)
    simp only [hz, sub_zero, mean] at he
    have hp : (n.choose b.val:ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero b.isLt.le
    let _ : NeZero (Binomial.binom n j.val) := ⟨by
      rw [Binomial.correct]
      exact Nat.choose_ne_zero j.isLt.le⟩
    simp only [level, ite_eq_left hb]
    rw [gate_eq P Q _ _ (by simpa only [Binomial.correct] using increasing hb hj),
      he, Binomial.correct, Binomial.correct, mul_div_cancel₀ _ hp]
  simp [level, hb, hz]

theorem partition (j : Fin n) (F : Groups n → ℝ) :
    (∑ b : Fin n, if b.val ≤ j.val then ∑ S ∈ layer n b.val, F S else 0) =
    ∑ S, if S.card ≤ j.val then F S else 0 := by
  have he (b : Fin n) :
      (if b.val ≤ j.val then ∑ S ∈ layer n b.val, F S else 0) =
      ∑ S : Groups n, if S.card = b.val ∧ S.card ≤ j.val then F S else 0 := by
    rw [← Finset.sum_filter]
    split
    · congr 1
      ext S
      simp only [layer, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_filter,
        Finset.mem_univ]
      omega
    · symm
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have := (Finset.mem_filter.mp hS).2
      omega
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hs : S.card ≤ j.val
  · let b : Fin n := ⟨S.card,lt_of_le_of_lt hs j.isLt⟩
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · simp [b, hs]
    intro u _ hu
    exact ite_eq_right fun ht ↦ hu (Fin.ext ht.1.symm)
  simp [hs]

variable [NeZero n]

def shell (j : Fin n) : α → ProbComp Bool :=
  let _ : NeZero (2*(n-j.val)) := ⟨by omega⟩
  gate n (2*(n-j.val)) (Color.mix (level K j))

theorem shell_eq (F : Groups n → ℝ) (he : ∀ S, delta P Q (K S) = gradient F S)
    (j : Fin n) (hj : j.val ≤ n/2) :
    delta P Q (shell K j) = (mean F j.val - mean F (j.val+1)) / (2*n) := by
  let _ : NeZero (2*(n-j.val)) := ⟨by omega⟩
  unfold shell
  rw [gate_eq P Q _ _ (by omega), Color.mix_delta, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp_rw [fun b ↦ level_eq P Q K j b hj, he]
  rw [← Finset.sum_div, partition, Nat.cast_mul, Nat.cast_ofNat]
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have ht : (0:ℝ) < (n-j.val:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt j.isLt
  have hc : (0:ℝ) < n.choose j.val := by exact_mod_cast Nat.choose_pos j.isLt.le
  field_simp
  linear_combination radial F j.val j.isLt

def compile (t : ℕ) :=
  Color.mix fun j : Fin n ↦ if j.val < t then shell K j else fun _ ↦ pure false

theorem compile_eq (F : Groups n → ℝ) (he : ∀ S, delta P Q (K S) = gradient F S)
    (t : ℕ) (ht : t ≤ n/2) :
    2 * (n:ℝ)^2 * delta P Q (compile K t) = F ∅ - mean F t := by
  have hz : delta P Q (fun _ ↦ pure false) = 0 := by simp [delta, score]
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [compile, Color.mix_delta, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp_rw [apply_ite (delta P Q), hz]
  rw [← Finset.sum_filter]
  have hs : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t), delta P Q (shell K j)) =
      ∑ i ∈ Finset.range t, (mean F i - mean F (i+1)) / (2*n) := by
    apply Finset.sum_bij (fun j _ ↦ j.val)
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro i hi
      have := Finset.mem_range.mp hi
      exact ⟨⟨i,by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,this⟩,rfl⟩
    · intro j hj
      exact shell_eq P Q K F he j (le_trans (Finset.mem_filter.mp hj).2.le ht)
  rw [hs, ← Finset.sum_div, Finset.sum_range_sub', show mean F 0 = F ∅ by simp [mean, layer]]
  field_simp

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement.Single
