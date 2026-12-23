import FormalProof4FHE.LWE.GSWOneCircularSidesGrid

/-! # Cancellation by the number of distinct endpoints on each side -/

open OracleComp Polynomial
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Sides
open Interaction Extrapolate
open Compose (ends)

variable {d : ℕ} (m r : ℕ)

def avoid (U S : Groups d) := monomialAt U Sᶜ

theorem separate (A : Groups (d.choose 2)) (S T : Groups d) :
    monomialAt A (kept S T) = avoid (ends true A) S * avoid (ends false A) T := by
  have he : A ⊆ kept S T ↔ ends true A ⊆ Sᶜ ∧ ends false A ⊆ Tᶜ := by
    simp [Finset.subset_iff, kept, ends, Oriented.owner, forall_and]
  simp only [avoid, monomialAt, he]
  split_ifs <;> simp_all

theorem avoid_mean (U : Groups d) (j : ℕ) (hj : j ≤ d) :
    mean (avoid U) j = mean (monomialAt U) (d-j) := by
  unfold mean
  rw [Nat.choose_symm hj]
  congr 1
  refine Finset.sum_bij' (fun S _ ↦ Sᶜ) (fun T _ ↦ Tᶜ) ?_ ?_
    (fun _ _ ↦ compl_compl _) (fun _ _ ↦ compl_compl _) (fun _ _ ↦ rfl)
  · intro S hs
    simp [layer, Finset.card_compl, (Finset.mem_powersetCard.mp hs).2]
  · intro T ht
    simp [layer, Finset.card_compl, (Finset.mem_powersetCard.mp ht).2, Nat.sub_sub_self hj]

noncomputable def multiplier (U : Groups d) :=
  line r fun i ↦ mean (avoid U) (node m r i)

theorem multiplier_zero (hn : m*r^2 ≤ d) (U : Groups d) (hu : U.card < r) :
    multiplier m r U = 0 := by
  let P := (Interaction.basis U).comp (C (d : ℝ) - X)
  have hp : P.natDegree < r := by
    have hl : (C (d : ℝ) - X).natDegree ≤ 1 := natDegree_sub_le _ _ |>.trans (by simp)
    unfold P
    rw [natDegree_comp]
    exact (Nat.mul_le_mul (degree_basis U) hl).trans_lt (by simpa using hu)
  unfold multiplier line
  apply div_eq_zero_iff.mpr
  left
  rw [← annihilate m P hp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hj : node m r i ≤ d := by
    by_cases h : i = r
    · simp [h, node_center]
    exact (node_range (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) h).2.trans hn
  dsimp only
  rw [avoid_mean U _ hj, ← eval_basis U _ (Nat.sub_le _ _), Nat.cast_sub hj]
  simp [P, eval_comp]

variable {α : Type} [Fintype α]

theorem mean_weighted (w : α → ℝ) (F : α → Groups d → ℝ) (j : ℕ) :
    mean (fun S ↦ ∑ i, w i * F i S) j = ∑ i, w i * mean (F i) j := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]
  simp only [← Finset.mul_sum, mul_div_assoc]

theorem line_weighted (w : α → ℝ) (F : α → ℕ → ℝ) :
    line r (fun j ↦ ∑ i, w i * F i j) = ∑ i, w i * line r (F i) := by
  unfold line
  simp only [Finset.mul_sum, ← mul_div_assoc]
  rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg (· / _) (Finset.sum_congr rfl
    fun _ _ ↦ mul_left_comm _ _ _)

section General

variable (G : Groups d → Groups d → ℝ) (c : α → ℝ) (L R : α → Groups d)
  (hg : ∀ S T, G S T = ∑ A, (c A * avoid (L A) S) * avoid (R A) T)

include hg in
theorem general_layers (i j : ℕ) :
    layers m r (G) i j =
      ∑ A : α, (c A * mean (avoid (L A)) (node m r i)) *
        mean (avoid (R A)) (node m r j) := by
  have he (S : Groups d) :
      mean (G S) (node m r j) =
        ∑ A : α, (c A * mean (avoid (R A)) (node m r j)) *
          avoid (L A) S := by
    have hx : G S = fun T ↦ ∑ A : α,
        (c A * avoid (L A) S) * avoid (R A) T := by
      funext T
      exact hg S T
    rw [hx, mean_weighted (fun A ↦ c A * avoid (L A) S)
      (fun A ↦ avoid (R A))]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _
  unfold layers
  simp_rw [he]
  rw [mean_weighted (fun A ↦ c A * mean (avoid (R A)) (node m r j))
    (fun A ↦ avoid (L A))]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _

include hg in
theorem general_residual :
    residual m r (G) =
      ∑ A : α, c A * multiplier m r (R A) * multiplier m r (L A) := by
  have he (i : ℕ) : line r (layers m r (G) i) =
      ∑ A : α, (c A * multiplier m r (R A)) *
        mean (avoid (L A)) (node m r i) := by
    rw [show layers m r (G) i = _ from funext (general_layers m r G c L R hg i),
      line_weighted r (fun A ↦ c A * mean (avoid (L A)) (node m r i))
        (fun A j ↦ mean (avoid (R A)) (node m r j))]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _
  unfold residual
  simp_rw [he]
  exact line_weighted r (fun A ↦ c A * multiplier m r (R A))
    (fun A i ↦ mean (avoid (L A)) (node m r i))

include hg in
theorem general_survivors (hn : m*r^2 ≤ d) :
    residual m r (G) =
      ∑ A ∈ Finset.univ.filter (fun A : α ↦
        r ≤ (L A).card ∧ r ≤ (R A).card),
        c A * multiplier m r (R A) * multiplier m r (L A) := by
  rw [general_residual m r G c L R hg]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun A ha h ↦ ?_
  simp only [Finset.mem_filter, ha, true_and, not_and, not_le] at h
  by_cases ht : r ≤ (L A).card
  · rw [multiplier_zero m r hn _ (h ht), mul_zero, zero_mul]
  rw [multiplier_zero m r hn _ (lt_of_not_ge ht), mul_zero]

end General

variable {q : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

local notation "Rows" => Groups (d.choose 2)
local notation "c" => Interaction.coeff (Color.value a χ K)

theorem expansion (S T : Groups d) :
    gap a χ K S T = ∑ A : Rows, (c A * avoid (ends true A) S) * avoid (ends false A) T := by
  rw [gap, Interaction.expand (Color.value a χ K) (kept S T)]
  simp only [separate, mul_assoc]

theorem layers_eq (i j : ℕ) :
    layers m r (gap a χ K) i j =
      ∑ A : Rows, (c A * mean (avoid (ends true A)) (node m r i)) *
        mean (avoid (ends false A)) (node m r j) :=
  general_layers m r _ c (ends true) (ends false) (expansion a χ K) i j

theorem residual_eq :
    residual m r (gap a χ K) =
      ∑ A : Rows, c A * multiplier m r (ends false A) * multiplier m r (ends true A) :=
  general_residual m r _ c (ends true) (ends false) (expansion a χ K)

theorem survivors (hn : m*r^2 ≤ d) :
    residual m r (gap a χ K) =
      ∑ A ∈ Finset.univ.filter (fun A : Rows ↦
        r ≤ (ends true A).card ∧ r ≤ (ends false A).card),
        c A * multiplier m r (ends false A) * multiplier m r (ends true A) :=
  general_survivors m r _ c (ends true) (ends false) (expansion a χ K) hn

end FormalProof4FHE.LWE.GSWOneCircular.Sides
