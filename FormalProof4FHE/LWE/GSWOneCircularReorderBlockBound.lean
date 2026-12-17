import FormalProof4FHE.LWE.GSWOneCircularReorderBlock

/-! # The exact residual after shuffling just the hidden block -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView Direct.Complement

variable {q n d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (M+M)


variable (e : Fin d ⊕ Fin (n-d) ≃ Fin n)


def extend (π : Equiv.Perm (Fin d)) : Equiv.Perm (Fin n) :=
  (e.symm.trans (Equiv.sumCongr π (Equiv.refl _))).trans e

theorem extend_one : extend e 1 = 1 := by
  ext i
  obtain ⟨u,rfl⟩ := e.surjective i
  cases u <;> simp [extend]

theorem permuted (s : Bits n) (π : Equiv.Perm (Fin d)) :
    s ∘ extend e π = fill e s (((join e Bool).symm s).1 ∘ π) := by
  funext i
  obtain ⟨u,rfl⟩ := e.surjective i
  cases u <;> simp [extend,fill,join]

noncomputable def residual :=
  𝔼 s : Bits n, 𝔼 π : Equiv.Perm (Fin d), effect χ g p D s (s ∘ extend e π)

theorem bound :
    (residual χ g p D e)^2 ≤ 16*((d:ℝ)+1) *
      LearningWithErrors.realAdvantage (binary d (M+M) χ) (trial g p D e) := by
  have hb : (residual χ g p D e)^2 ≤ ((d:ℝ)+1) * 𝔼 s, mass χ g p D e s := by
    rw [residual,Finset.mul_expect]
    refine (mean_square _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
    refine (mean_square _).trans ?_
    simp only [permuted]
    exact orbit_bound ((join e Bool).symm s).1
      (fun y ↦ (effect χ g p D s (fill e s y))^2) (fun _ ↦ sq_nonneg _)
  rw [advantage_eq_boolDistAdvantage]
  change _ ≤ _ * |delta _ _ (trial g p D e)|
  rw [identity]
  refine hb.trans ?_
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left (le_abs_self ((𝔼 s, mass χ g p D e s) /16))
      (by positivity : (0:ℝ) ≤ 16*((d:ℝ)+1)))

noncomputable def accept (π : Equiv.Perm (Fin d)) :=
  Swap.acceptance g p χ D (extend e π)

theorem residual_eq :
    residual χ g p D e = (𝔼 π, accept χ g p D e π) - score (zero g n p χ) D := by
  rw [zero_score]
  simp_rw [accept,Swap.acceptance,real_score,score,probOutput_congr rfl (law χ g p _ D _)]
  rw [Finset.expect_comm,← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [effect,score,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]

noncomputable def stepMean :=
  𝔼 π : Equiv.Perm (Fin d), 𝔼 i : Fin d,
    (accept χ g p D e (Swap.path π (i.val+1)) - accept χ g p D e (Swap.path π i.val))

theorem split [NeZero d] :
    (score (real g n p χ) D - score (zero g n p χ) D) - (d:ℝ) * stepMean χ g p D e =
      residual χ g p D e := by
  rw [residual_eq,stepMean,Finset.mul_expect]
  have h (π : Equiv.Perm (Fin d)) :
      (d:ℝ) * (𝔼 i : Fin d,
        (accept χ g p D e (Swap.path π (i.val+1)) - accept χ g p D e (Swap.path π i.val))) =
        score (real g n p χ) D - accept χ g p D e π := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,
      mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne d : (d:ℝ) ≠ 0)]
    simp only [Swap.step]
    rw [Swap.telescope]
    simp only [accept,extend_one,Swap.acceptance,Swap.one]
  simp_rw [h]
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  ring

theorem reduction [NeZero d] :
    ((score (real g n p χ) D - score (zero g n p χ) D) - (d:ℝ) * stepMean χ g p D e)^2 ≤
      16*((d:ℝ)+1) * LearningWithErrors.realAdvantage (binary d (M+M) χ) (trial g p D e) := by
  rw [split]
  exact bound χ g p D e

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block
