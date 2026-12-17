import FormalProof4FHE.LWE.GSWOneCircularReorder

/-! # Binary LWE controls the endpoint with uniformly permuted messages -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView Direct.Complement

variable {q n : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (M+M)

noncomputable def effect (s y : Bits n) :=
  score (Twin.fixed χ M s) (mark g p D y) - score (Twin.fixed χ M s) (liftObserver g n p D)

def tester : Prefix.Test q n (M+M) :=
  letI := Internal.Shuffle.permSampler n
  Color.mix fun j : Fin (n+1) ↦ Color.mix fun π : Equiv.Perm (Fin n) ↦
    Complement.test g p D (template j ∘ π)

noncomputable def energy :=
  𝔼 s : Bits n, 𝔼 j : Fin (n+1), 𝔼 π : Equiv.Perm (Fin n),
    (effect χ g p D s (template j ∘ π))^2

theorem identity :
    delta (LearningWithErrors.distr (binary n (M+M) χ))
      (LearningWithErrors.uniformDistr (binary n (M+M) χ)) (tester g p D) =
        energy χ g p D / 16 := by
  have h (s y : Bits n) : score (Twin.fixed χ (M+M) s) (Complement.test g p D y) =
      1/2 + (effect χ g p D s y)^2 / 16 := by
    obtain ⟨T,rfl⟩ := (guessAt s).surjective y
    exact exact_score χ g p D s T
  have hr : score (LearningWithErrors.distr (binary n (M+M) χ)) (tester g p D) =
      𝔼 s, score (Twin.fixed χ (M+M) s) (tester g p D) := by
    have hu : evalDist (LearningWithErrors.distr (binary n (M+M) χ) >>= tester g p D) =
        evalDist (do
          let s ← $ᵗ Bits n
          Twin.fixed χ (M+M) s >>= tester g p D) := by
      simp [LearningWithErrors.distr,binary,embeddedBatchProblem,Twin.fixed,monad_norm]
      rw [evalDist_bind_bind_swap]
    unfold score
    rw [probOutput_congr rfl hu,BlockBinary.probOutput_bind_uniform_fintype_toReal,
      Fintype.expect_eq_sum_div_card]
  rw [delta,hr,show LearningWithErrors.uniformDistr (binary n (M+M) χ) = ($ᵗ Raw) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  have hu (y : Bits n) : score ($ᵗ Raw) (Complement.test g p D y) = 1/2 :=
    Square.check_uniform _
  simp only [tester,Square.mix_score,h,hu,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty,add_sub_cancel_left,energy]
  simp only [Fintype.expect_eq_sum_div_card,← Finset.sum_div]
  ring

noncomputable def discrepancy :=
  𝔼 s : Bits n, 𝔼 π : Equiv.Perm (Fin n), |effect χ g p D s (s ∘ π)|

theorem bound :
    (discrepancy χ g p D)^2 ≤ 16*((n:ℝ)+1) *
      LearningWithErrors.realAdvantage (binary n (M+M) χ) (tester g p D) := by
  have hb : (discrepancy χ g p D)^2 ≤ ((n:ℝ)+1) * energy χ g p D := by
    rw [discrepancy,energy,Finset.mul_expect]
    refine (mean_square _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
    refine (mean_square _).trans ?_
    simp only [sq_abs]
    exact orbit_bound s (fun y ↦ (effect χ g p D s y)^2) (fun _ ↦ sq_nonneg _)
  rw [advantage_eq_boolDistAdvantage]
  change _ ≤ _ * |delta _ _ (tester g p D)|
  rw [identity]
  refine hb.trans ?_
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left (le_abs_self (energy χ g p D /16))
      (by positivity : (0:ℝ) ≤ 16*((n:ℝ)+1)))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder
