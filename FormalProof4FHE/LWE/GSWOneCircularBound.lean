import FormalProof4FHE.LWE.GSWOneCircularReduction
import FormalProof4FHE.LWE.GSWOneCircularParameters

/-! # Quantitative one-circular bound for the original stored keys -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular
open GSWSampling GSWStoredSecurityView GSWGadget Reduction GSWTranscriptCompiler

variable {q : ℕ} [NeZero q] (params : Parameters q) (n p : ℕ) {r : ℕ}
  (C : Compiler (ZMod q) n r (errorCount params n p))
  (χ : ProbComp (ZMod q)) (R rounds : ℕ)

def target : Target q n (errorCount params n p) :=
  fun bits ↦ vecMul (GSWSelfKey.binaryEmbed bits) (Layout.affine params n p) +
    Layout.cross params n p (GSWSelfKey.binaryEmbed bits)

theorem normalized_draw :
    evalDist (real params n p (UniformInterval.sample q R rounds)) =
    evalDist (do
      let bits ← $ᵗ (Fin n → Bool)
      let x ← draw (target params n p) R rounds bits 0
      pure (storeTranscript params x)) := by
  rw [real_normalized]
  refine evalDist_bind_congr' _ fun bits ↦ ?_
  have hs := Layout.signal_eq params n p bits
  unfold GSWMixedStoredView.shape GSWMixedStoredView.weight at hs
  simp only [fixedRealView, GSWBinaryRandomization.realView, draw, emit, zero_add, target,
    hs]

theorem zero_narrow {m B : ℕ} (hχ : ∀ x ∈ support χ,
    (LatticeCrypto.centeredRepr x).natAbs ≤ B)
    (D : BatchTranscript (ZMod q) n m → ProbComp Bool) :
    LearningWithErrors.realAdvantage (binary n m (UniformInterval.sample q R rounds)) D ≤
      LearningWithErrors.realAdvantage (binary n m χ)
        (NoiseFlooding.reduction (UniformInterval.sample q R rounds) D) + loss m R rounds B := by
  let wide := UniformInterval.sample q R rounds
  have h := NoiseFlooding.advantage_le_narrow n m
    (GSWSelfKey.binaryEmbed <$> ($ᵗ (Fin n → Bool))) χ wide wide
    (UniformInterval.sample_total _ _ _) D
  have he (η : ProbComp (ZMod q)) (A : BatchTranscript (ZMod q) n m → ProbComp Bool) :
      LearningWithErrors.realAdvantage (binary n m η) A =
      LearningWithErrors.realAdvantage
        (batchProblem n m (GSWSelfKey.binaryEmbed <$> ($ᵗ (Fin n → Bool))) η) A := by
    rw [advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
    simp [LearningWithErrors.realExperiment, LearningWithErrors.randomExperiment,
      LearningWithErrors.distr, LearningWithErrors.uniformDistr, batchProblem, binary,
      embeddedBatchProblem, monad_norm]
  rw [he, he]
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)))
  have ht : tvDist (NoiseFlooding.convolution χ wide) (χ >>= fun _ ↦ wide) ≤
      (B : ℝ) / (2 * R + 1) + 2 * (1 / 2 : ℝ) ^ rounds := by
    apply tvDist_bind_left_le_const
    intro x hx
    have hx' := hχ x hx
    have hi := UniformInterval.sample_shift_le_centered q R rounds x
    simp only [FiniteProduct.addShiftDistance, map_eq_bind_pure_comp, Function.comp_def] at hi
    refine hi.trans ?_
    gcongr
  have hc := SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero χ (by simp) wide
  unfold tvDist at ht ⊢
  rw [hc] at ht
  exact ht

/-- The only non-LWE security term beyond explicit flooding losses is the
probability that the public compiler fails on the shared helper transcript. -/
theorem circular_le (B E : ℕ) (hχ : ∀ x ∈ support χ,
    (LatticeCrypto.centeredRepr x).natAbs ≤ E) (D : Observer params n p) :
    advantage params n p (UniformInterval.sample q R rounds) D ≤
      (loss (errorCount params n p) R rounds B +
        Pr[bad C (target params n p) B | tapes χ n r (errorCount params n p)].toReal +
        LearningWithErrors.realAdvantage (binary n (r + errorCount params n p) χ)
          (reduce C R rounds (liftObserver params n p D))) +
      (LearningWithErrors.realAdvantage (binary n (errorCount params n p) χ)
        (NoiseFlooding.reduction (UniformInterval.sample q R rounds) (liftObserver params n p D)) +
          loss (errorCount params n p) R rounds E) := by
  refine (advantage_le params n p _ D).trans (add_le_add ?_ (zero_narrow n χ R rounds hχ _))
  have h := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (normalized_draw params n p R rounds) D
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl h]
  simpa [ProbComp.boolDistAdvantage, ideal, monad_norm] using!
    (Reduction.compare C (target params n p) χ R rounds B (liftObserver params n p D))

end FormalProof4FHE.LWE.GSWOneCircular
