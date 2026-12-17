import FormalProof4FHE.LWE.GSWOneCircularDirectFamily

/-! # Squaring the direct stored-key comparison at fixed secret and fixed guesses -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Square
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate

variable {q n m : ℕ} [NeZero q] (χ : ProbComp (ZMod q))

section Split
local notation "Raw" => BatchTranscript (ZMod q) n m
variable (T : BatchTranscript (ZMod q) n m → ProbComp Bool)

theorem split (s : Bits n) :
    evalDist (Twin.fixed χ (m+m) s >>= Twin.check T) =
      evalDist (do
        let X ← Twin.fixed χ m s
        let Y ← Twin.fixed χ m s
        Twin.compare ($ᵗ Raw) T X Y) := by
  have hs := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (TwoBlock.split_real_evalDist n m m (pure s) binaryEmbed χ)
    (fun x ↦ Function.uncurry (Twin.compare ($ᵗ Raw) T) (TwoBlock.toTranscriptPair x))
  simp only [LearningWithErrors.distr, embeddedBatchProblem, TwoBlock.problem,
    TwoBlock.heterogeneousProblem, bind_assoc, pure_bind] at hs
  simp only [Twin.fixed, bind_assoc, pure_bind]
  refine hs.trans ?_
  rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product, ← evalDist_bind]
  simp only [bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  rfl

theorem check_real (s : Bits n) :
    score (Twin.fixed χ (m+m) s) (Twin.check T) =
      1/2 + (delta (Twin.fixed χ m s) ($ᵗ Raw) T)^2 / 4 := by
  unfold score
  rw [probOutput_congr rfl (split χ T s)]
  exact Twin.compare_score _ _ _

theorem check_uniform :
    score ($ᵗ BatchTranscript (ZMod q) n (m+m)) (Twin.check T) = 1/2 := by
  have hu := Twin.uniform (pure (0 : ZMod q)) (Twin.compare ($ᵗ Raw) T)
  unfold LearningWithErrors.randomExperiment at hu
  rw [show LearningWithErrors.uniformDistr (binary n (m+m) (pure (0 : ZMod q))) =
    ($ᵗ BatchTranscript (ZMod q) n (m+m)) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _] at hu
  unfold score Twin.check
  rw [probOutput_congr rfl hu, Twin.compare_score]
  simp [delta]

end Split

variable (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "K" => liftObserver g n p D

noncomputable def gap (s : Bits n) (S : Groups n) :=
  score (Twin.fixed χ M s) (observe g p D s S) - score (Twin.fixed χ M s) K

noncomputable def energy (S : Groups n) := 𝔼 s, (gap χ g p D s S)^2

def test (y : Bits n) := Twin.check (signed 0 (translate g p D y) K)

theorem exact_score (s : Bits n) (S : Groups n) :
    score (Twin.fixed χ (M+M) s) (test g p D (guessAt s S)) =
      1/2 + (gap χ g p D s S)^2 / 16 := by
  rw [test, check_real, delta_signed]
  unfold delta gap score
  rw [probOutput_congr rfl (real_law g p χ D s S),
    probOutput_congr rfl (uniform_law g p D (guessAt s S))]
  ring

theorem lower (S : Groups n) :
    (curve g p χ D S)^2 ≤ energy χ g p D S := mean_square (fun s ↦ gap χ g p D s S)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Square
