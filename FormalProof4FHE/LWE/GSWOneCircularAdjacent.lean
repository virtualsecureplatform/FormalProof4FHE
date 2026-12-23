import FormalProof4FHE.LWE.GSWOneCircularHybrid

/-! # One random adjacent change in the complete stored view -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Restriction
open GSWSampling

def adjacent (m : ℕ) (H : ℕ → ProbComp Bool) (step : ℕ) : ProbComp Bool := do
  let j ← $ᵗ Fin (m+1)
  H (j.val + step)

theorem telescope (m : ℕ) (H : ℕ → ProbComp Bool) :
    (H 0).boolDistAdvantage (H (m+1)) =
      ((m+1 : ℕ) : ℝ) * (adjacent m H 0).boolDistAdvantage (adjacent m H 1) := by
  let f := fun j ↦ (Pr[= true | H j]).toReal
  have tel : (∑ j : Fin (m+1), f j.val) - (∑ j : Fin (m+1), f (j.val+1)) =
      f 0 - f (m+1) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_fin_eq_sum_range, ← Finset.sum_range_sub' f (m+1)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [dite_eq_left (Finset.mem_range.mp hi)]
  unfold ProbComp.boolDistAdvantage adjacent
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.card_fin, ← sub_div]
  simp only [Nat.add_zero]
  unfold f at tel
  rw [tel, abs_div, abs_of_pos (by positivity : 0 < ((m+1 : ℕ) : ℝ))]
  field_simp

variable {q d l n : ℕ} [NeZero q] (e : Fin d ⊕ Fin l ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)

local notation "M" => errorCount g n p

def stage (j : ℕ) :=
  game e g p χ D (fun a i ↦ if i.val < j then 0 else internal e g p a i)

theorem unchanged (j : ℕ) (a : Fin d → Bool) (i : Fin M) (hi : i.val ≠ j) :
    (if i.val < j then 0 else internal e g p a i) =
      (if i.val < j+1 then 0 else internal e g p a i) := by
  split_ifs <;> first | rfl | omega

noncomputable def gap : ℝ :=
  (adjacent M (stage e g p χ D) 0).boolDistAdvantage (adjacent M (stage e g p χ D) 1)

theorem endpoints :
    (real g n p χ >>= D).boolDistAdvantage
      (LearningWithErrors.realExperiment (binary d M χ) (reduce e g p D)) =
      ((M+1 : ℕ) : ℝ) * gap e g p χ D := by
  unfold gap
  rw [← telescope]
  have h₀ : stage e g p χ D 0 = game e g p χ D (internal e g p) := by simp [stage]
  have h₁ : stage e g p χ D (M+1) = game e g p χ D 0 := by
    unfold stage
    congr 1
    funext a i
    rw [ite_eq_left (by omega : i.val < M+1)]
    rfl
  rw [h₀, h₁]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (full e g p χ D), probOutput_congr rfl (erased e g p χ D)]

theorem distributional_le :
    advantage g n p χ D ≤ ((M+1 : ℕ) : ℝ) * gap e g p χ D +
      LearningWithErrors.realAdvantage (binary d M χ) (reduce e g p D) +
      LearningWithErrors.realAdvantage (binary n M χ) (liftObserver g n p D) := by
  refine (advantage_le g n p χ D).trans (add_le_add ?_ le_rfl)
  rw [← endpoints, advantage_eq_boolDistAdvantage]
  refine (ProbComp.boolDistAdvantage_triangle _ _ _).trans (add_le_add le_rfl ?_)
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (uniform e g p χ D)]

theorem gap_le :
    gap e g p χ D ≤ advantage g n p χ D +
      (LearningWithErrors.realAdvantage (binary n M χ) (liftObserver g n p D) +
      LearningWithErrors.realAdvantage (binary d M χ) (reduce e g p D)) := by
  have hn : 0 ≤ gap e g p χ D := abs_nonneg _
  refine (le_mul_of_one_le_left hn (by norm_cast; omega : (1 : ℝ) ≤ ((M+1 : ℕ) : ℝ))).trans ?_
  rw [← endpoints, ← zero_advantage, advantage_eq_boolDistAdvantage]
  unfold advantage
  refine (ProbComp.boolDistAdvantage_triangle _ _ _).trans (add_le_add le_rfl ?_)
  refine (ProbComp.boolDistAdvantage_triangle _ _ _).trans (add_le_add le_rfl ?_)
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (uniform e g p χ D), abs_sub_comm]

end FormalProof4FHE.LWE.GSWOneCircular.Restriction
