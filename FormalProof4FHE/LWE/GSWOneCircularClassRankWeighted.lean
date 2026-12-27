import FormalProof4FHE.LWE.GSWOneCircularRelationNoiseStructure

/-! # Arbitrary secret weights and profile errors -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ClassRank

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)

open BoundedMoment
open FreshEntropy (Source reserve)
open SourceRank (Close averaged replacement draw any_shift)
open RelativeMask (Approx localTest)
open RowResponse (difference)

section

variable {S J : Type} [Fintype S] [Fintype J]

theorem selected (μ : S → ℝ) (a : S → J) (T : J → S → ℝ)
    {r : ℝ} (h : ∀ i, (∑ s, (T i s)^2) ≤ r) :
    (∑ s, μ s * |T (a s) s|) ≤ Real.sqrt (((∑ s, μ s ^ 2) * r) * Fintype.card J) := by
  apply Real.le_sqrt_of_sq_le
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp only [sq_abs]
  calc
    _ ≤ ∑ s, ∑ i, (T i s)^2 :=
      Finset.sum_le_sum fun s _ ↦ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (a s))
    _ = ∑ i, ∑ s, (T i s)^2 := Finset.sum_comm
    _ ≤ ∑ _ : J, r := Finset.sum_le_sum fun i _ ↦ h i
    _ = _ := by simp [mul_comm]

theorem approximate (μ : S → ℝ) (hμ : ∀ s, 0 ≤ μ s) (a : S → J) (F : J → S → ℝ)
    {r η : ℝ} (h : ∀ i, ∃ b : S → ℝ, (∑ s, b s ^ 2) ≤ r ∧ ∀ s, |F i s| ≤ η + |b s|) :
    (∑ s, μ s * |F (a s) s|) ≤
      (∑ s, μ s) * η + Real.sqrt (((∑ s, μ s ^ 2) * r) * Fintype.card J) := by
  choose b hb ht using h
  refine le_trans ?_ (add_le_add le_rfl (selected μ a b hb))
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (ht _ _) (hμ s)

theorem replace_sum (μ : S → ℝ) (hμ : ∀ s, 0 ≤ μ s)
    (f g : S → ℝ) (t v : S → ℝ) {δ ε : ℝ}
    (hf : ∀ s, |f s - t s| ≤ ε) (hg : ∀ s, |g s - v s| ≤ ε)
    (ht : (∑ s, μ s * |t s - v s|) ≤ δ) :
    (∑ s, μ s * |f s - g s|) ≤ (∑ s, μ s) * (ε+ε) + δ := by
  refine le_trans ?_ (add_le_add le_rfl ht)
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hμ s)
  linarith only [abs_sub_le (f s) (t s) (g s),abs_sub_le (t s) (v s) (g s),
    abs_sub_comm (g s) (v s),hf s,hg s]

end

end FormalProof4FHE.LWE.GSWOneCircular.ClassRank
