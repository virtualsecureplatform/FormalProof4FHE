import FormalProof4FHE.LWE.GSWOneCircularReorderSummary

/-! # One binary LWE test for all summaries -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Summary
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView Direct.Complement

variable {q n d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (M+M)

variable (e : Fin d ⊕ Fin (n-d) ≃ Fin n)

local notation "P" => Equiv.Perm (Fin d)
open PairOrder

noncomputable def rms :=
  Real.sqrt (𝔼 s, 𝔼 π, (PairOrder.response χ g p D e s π)^2)

theorem rms_sq :
    (rms χ g p D e)^2 = 𝔼 s, 𝔼 π, (PairOrder.response χ g p D e s π)^2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)

theorem energy_bound :
    (rms χ g p D e)^2 ≤ 16*((d:ℝ)+1) *
      LearningWithErrors.realAdvantage (binary d (M+M) χ) (trial g p D e) := by
  have hb : (rms χ g p D e)^2 ≤ ((d:ℝ)+1) * 𝔼 s, mass χ g p D e s := by
    rw [rms_sq,Finset.mul_expect]
    refine Finset.expect_le_expect fun s _ ↦ ?_
    simp only [PairOrder.response,permuted]
    exact orbit_bound ((join e Bool).symm s).1
      (fun y ↦ (effect χ g p D s (fill e s y))^2) (fun _ ↦ sq_nonneg _)
  rw [advantage_eq_boolDistAdvantage]
  change _ ≤ _ * |delta _ _ (trial g p D e)|
  rw [Block.identity]
  refine hb.trans ?_
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left (le_abs_self ((𝔼 s, mass χ g p D e s) /16))
      (by positivity : (0:ℝ) ≤ 16*((d:ℝ)+1)))

noncomputable def magnitude (w : Bits n → P → ℝ) :=
  𝔼 s, 𝔼 π, w s π * |PairOrder.response χ g p D e s π|

theorem density (w : Bits n → P → ℝ) :
    (magnitude χ g p D e w)^2 ≤ (𝔼 s, 𝔼 π, (w s π)^2) * (rms χ g p D e)^2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : Bits n × P ↦ w x.1 x.2) (fun x ↦ |PairOrder.response χ g p D e x.1 x.2|)
  rw [rms_sq]
  simpa only [magnitude,← Finset.univ_product_univ,Finset.expect_product,sq_abs] using h

variable {C : Type} [DecidableEq C] (label : Bits n → C)

theorem nonneg (s : Bits n) (π : P) : 0 ≤ weight e label s π := by
  unfold weight
  exact mul_nonneg (by split <;> norm_num) (inv_nonneg.mpr (pos e label s).le)

noncomputable def change :=
  𝔼 s, 𝔼 π, weight e label s π *
    (PairOrder.response χ g p D e s 1 - PairOrder.response χ g p D e s π)

theorem gap_eq :
    score (real g n p χ) D - score (zero g n p χ) D =
      𝔼 s, PairOrder.response χ g p D e s 1 := by
  rw [← PairOrder.score_eq,accept,extend_one,Swap.acceptance]
  simp only [Swap.one]

theorem compare :
    |(score (real g n p χ) D - score (zero g n p χ) D) - change χ g p D e label| ≤
      magnitude χ g p D e (weight e label) := by
  rw [gap_eq,change,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  simp only [mul_sub,Finset.expect_sub_distrib]
  rw [← Finset.expect_mul,normalized,one_mul,sub_sub_cancel]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun π _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg (nonneg e label s π)]

variable [Fintype C]

theorem bound :
    (magnitude χ g p D e (weight e label))^2 ≤ (Fintype.card C:ℝ) * (rms χ g p D e)^2 :=
  (density χ g p D e _).trans (mul_le_mul_of_nonneg_right (cost e label) (sq_nonneg _))

theorem reduction :
    ((score (real g n p χ) D - score (zero g n p χ) D) - change χ g p D e label)^2 ≤
      (Fintype.card C:ℝ) * (16*((d:ℝ)+1) *
        LearningWithErrors.realAdvantage (binary d (M+M) χ) (trial g p D e)) := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (compare χ g p D e label) 2).trans
    ((bound χ g p D e label).trans
      (mul_le_mul_of_nonneg_left (energy_bound χ g p D e) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Summary
