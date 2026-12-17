import FormalProof4FHE.LWE.GSWOneCircularReorderDiagonal

/-! # The joint fresh-key game as the diagonal of an acceptance matrix -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Diagonal
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView Direct.Complement

variable {q n d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (M+M)

variable (e : Fin d ⊕ Fin (n-d) ≃ Fin n)

local notation "P" => Equiv.Perm (Fin d)
open Summary

local notation "V" => EuclideanSpace ℝ P

noncomputable def row (s : Bits n) (ρ : P) : V :=
  WithLp.toLp 2 (fun π ↦ effect χ g p D (move e ρ s) (move e π s))

theorem entry (s : Bits n) (ρ π : P) :
    row χ g p D e s ρ (ρ * π) = PairOrder.response χ g p D e (move e ρ s) π := by
  change effect χ g p D (move e ρ s) (move e (ρ*π) s) = _
  rw [← action]
  rfl

theorem trace :
    score (real g n p χ) D - score (zero g n p χ) D =
      𝔼 s, 𝔼 ρ, row χ g p D e s ρ ρ := by
  rw [gap_eq,Finset.expect_comm (f := fun s ρ ↦ row χ g p D e s ρ ρ)]
  conv_lhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := P))
    (𝔼 s, PairOrder.response χ g p D e s 1)]
  refine Finset.expect_congr rfl fun ρ _ ↦ ?_
  symm
  refine Fintype.expect_equiv (move e ρ) _ _ fun s ↦ ?_
  simpa only [mul_one] using entry χ g p D e s ρ 1

theorem energy :
    (𝔼 s, 𝔼 ρ, 𝔼 π, (row χ g p D e s ρ π)^2) = (rms χ g p D e)^2 := by
  rw [rms_sq,Finset.expect_comm]
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := P))
    (𝔼 s, 𝔼 π, (PairOrder.response χ g p D e s π)^2)]
  refine Finset.expect_congr rfl fun ρ _ ↦ ?_
  refine Fintype.expect_equiv (move e ρ) _ _ fun s ↦ ?_
  symm
  refine Fintype.expect_equiv (Equiv.mulLeft ρ) _ _ fun π ↦ ?_
  simp only [Equiv.coe_mulLeft,entry]

variable (U : Bits n → Submodule ℝ (EuclideanSpace ℝ (Equiv.Perm (Fin d))))

noncomputable def missing (W : Submodule ℝ V) (v : V) (i : P) : ℝ :=
  v i - (project W v) i

noncomputable def rest : ℝ :=
  𝔼 s, 𝔼 ρ, missing (U s) (row χ g p D e s ρ) ρ

theorem comparison :
    ((score (real g n p χ) D - score (zero g n p χ) D) - rest χ g p D e U)^2 ≤
      (𝔼 s, (Module.finrank ℝ (U s):ℝ)) * (rms χ g p D e)^2 := by
  rw [trace,rest,← energy]
  simp only [missing,Finset.expect_sub_distrib]
  rw [sub_sub_cancel]
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ?_ 2).trans (average U (row χ g p D e))
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _)

theorem reduction :
    ((score (real g n p χ) D - score (zero g n p χ) D) - rest χ g p D e U)^2 ≤
      (𝔼 s, (Module.finrank ℝ (U s):ℝ)) * (16*((d:ℝ)+1) *
        LearningWithErrors.realAdvantage (binary d (M+M) χ) (trial g p D e)) :=
  (comparison χ g p D e U).trans
    (mul_le_mul_of_nonneg_left (energy_bound χ g p D e)
      (Finset.expect_nonneg fun _ _ ↦ Nat.cast_nonneg _))

noncomputable def spanRows (s : Bits n) :=
  Submodule.span ℝ (Set.range (row χ g p D e s))

theorem no_rest : rest χ g p D e (spanRows χ g p D e) = 0 := by
  have he (s : Bits n) (ρ : P) :
      project (spanRows χ g p D e s) (row χ g p D e s ρ) = row χ g p D e s ρ :=
    congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨_,Submodule.subset_span (Set.mem_range_self ρ)⟩ : spanRows χ g p D e s))
  simp only [rest,missing,he,sub_self,Finset.expect_const Finset.univ_nonempty]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Diagonal
