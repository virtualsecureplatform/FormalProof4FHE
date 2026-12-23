import FormalProof4FHE.LWE.GSWOneCircularReorderPair

/-! # Subtracting the swap effect in a shuffled environment -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.PairOrder
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView Direct.Complement

variable {q n d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (M+M)


variable (e : Fin d ⊕ Fin (n-d) ≃ Fin n)


local notation "P" => Equiv.Perm (Fin d)

noncomputable def baseline (s : Bits n) (i j : Fin d) (σ : P) :=
  𝔼 ρ, swapGap χ g p D e s i j (keep i j ρ * σ)

noncomputable def interaction (s : Bits n) (i j : Fin d) (σ : P) :=
  swapGap χ g p D e s i j σ - baseline χ g p D e s i j σ

theorem vanishes (s : Bits n) (i j : Fin d) (σ : P)
    (h : s (e (.inl i)) = s (e (.inl j))) :
    interaction χ g p D e s i j σ = 0 := by
  simp [interaction,baseline,equal_bits χ g p D e s i j _ h]

noncomputable def remainder :=
  𝔼 π : P, 𝔼 i : Fin d, 𝔼 s : Bits n,
    interaction χ g p D e s i (Swap.path π i.val i) (Swap.path π i.val)

theorem score_eq (σ : P) :
    accept χ g p D e σ - score (zero g n p χ) D = 𝔼 s, response χ g p D e s σ := by
  rw [zero_score]
  simp_rw [accept,Swap.acceptance,real_score,score,probOutput_congr rfl (law χ g p _ D _)]
  rw [← Finset.expect_sub_distrib]
  rfl

theorem change_eq (i j : Fin d) (σ : P) :
    accept χ g p D e (Equiv.swap i j * σ) - accept χ g p D e σ =
      𝔼 s, swapGap χ g p D e s i j σ := by
  simp only [swapGap,Finset.expect_sub_distrib,← score_eq,sub_sub_sub_cancel_right]

theorem comparison [NeZero d] :
    |stepMean χ g p D e - remainder χ g p D e| ≤
      2 * (d:ℝ)^2 * averageWidth χ g p D e := by
  rw [stepMean,remainder,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun π _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_)
  rw [Swap.step,change_eq,← Finset.expect_sub_distrib]
  simp only [interaction,sub_sub_cancel]
  refine (Finset.abs_expect_le _ _).trans ?_
  rw [averageWidth,Finset.mul_expect]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  exact (Finset.abs_expect_le _ _).trans (shuffled χ g p D e s _ _ _)

theorem estimate [NeZero d] :
    |(score (real g n p χ) D - score (zero g n p χ) D) - (d:ℝ) * remainder χ g p D e| ≤
      (1 + 2 * (d:ℝ)^3) * averageWidth χ g p D e := by
  have hr : |residual χ g p D e| ≤ averageWidth χ g p D e :=
    (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _)
  have ha (a b c t : ℝ) : a - t*c = (a - t*b) + t*(b-c) := by ring
  rw [ha _ (stepMean χ g p D e),Block.split]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,Nat.abs_cast]
  refine (add_le_add hr (mul_le_mul_of_nonneg_left (comparison χ g p D e)
    (Nat.cast_nonneg _))).trans_eq ?_
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.PairOrder
