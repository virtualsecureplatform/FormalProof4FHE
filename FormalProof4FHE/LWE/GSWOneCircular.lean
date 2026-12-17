import FormalProof4FHE.LWE.GSWMixedStoredView
import FormalProof4FHE.LWE.GSWTranscriptCompiler

/-! # Fresh GSW one-circular security
The zero view is one batch of homogeneous rows, reshaped into the same stored
public key and controls. No secret, errors or auxiliary coins reach the observer. -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular

open GSWStoredSecurityView GSWSampling GSWGadget
namespace Layout
open GSWQuadraticPreimageGSW

variable {q : ℕ} [NeZero q] (params : Parameters q) (n p : ℕ)

/-- Flatten the public and control columns in the operational order. -/
def unpack : BatchTranscript (ZMod q) n (errorCount params n p) ≃ MaskingView params n p :=
  (GSWQuadraticPreimage.splitEquiv _ n p (columns params n)).trans (viewEquiv params n p)

omit [NeZero q] in
theorem store_eq (x : BatchTranscript (ZMod q) n (errorCount params n p)) :
    storeTranscript params x = storeView params (unpack params n p x) := by
  rfl

def affine : Matrix (Fin n) (Fin (errorCount params n p)) (ZMod q) :=
  fun i ↦ Fin.addCases (fun _ ↦ 0) (linear params n i)

def cross (s : Fin n → ZMod q) : Fin (errorCount params n p) → ZMod q :=
  Fin.addCases (fun _ ↦ 0) fun j ↦ dotProduct s ((quadratic params n j).mulVec s)

theorem signal_eq (bits : Fin n → Bool) :
    GSWBinaryRandomization.signal (GSWMixedStoredView.shape params n p)
      (GSWMixedStoredView.weight params n p) (GSWSelfKey.binaryEmbed bits) =
    vecMul (GSWSelfKey.binaryEmbed bits) (affine params n p) +
      cross params n p (GSWSelfKey.binaryEmbed bits) := by
  unfold affine cross errorCount
  funext j
  unfold GSWMixedStoredView.shape GSWMixedStoredView.weight
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · rw [GSWMixedRandomization.jointSignal_public]
    simp [vecMul, dotProduct]
  · rw [GSWMixedRandomization.jointSignal_control]
    simpa only [Pi.add_apply, Fin.addCases_right, vecMul, fullLayout] using!
      (target_eq_phaseMessage params (GSWSelfKey.binaryEmbed bits)
        (GSWSelfKey.binaryEmbed_idempotent bits) i).symm

end Layout

variable {q : ℕ} [NeZero q] (params : Parameters q) (n p : ℕ)
    (noise : ProbComp (ZMod q))

abbrev binary (m : ℕ) (χ : ProbComp (ZMod q)) :=
  embeddedBatchProblem n m ($ᵗ (Fin n → Bool)) GSWSelfKey.binaryEmbed χ

def real : ProbComp (StoredView params n p) :=
  publicView <$> generateKeys params n p noise

def zero : ProbComp (StoredView params n p) :=
  storeTranscript params <$> LearningWithErrors.distr
    (binary n (errorCount params n p) noise)

abbrev Observer := StoredView params n p → ProbComp Bool

noncomputable def advantage (D : Observer params n p) : ℝ :=
  (real params n p noise >>= D).boolDistAdvantage (zero params n p noise >>= D)

theorem real_normalized :
    evalDist (real params n p noise) = evalDist (do
      let bits ← $ᵗ (Fin n → Bool)
      let x ← fixedRealView (n := n) (p := p) params noise bits
      pure (storeTranscript params x)) := by
  have h := evalDist_map_eq_of_evalDist_eq
    (keygen_realView_evalDist (n := n) (p := p) params noise) Prod.fst
  simpa [real, keygen, monad_norm] using h

def liftObserver (D : Observer params n p)
    (x : BatchTranscript (ZMod q) n (errorCount params n p)) := D (storeTranscript params x)

def ideal : ProbComp (StoredView params n p) :=
  storeTranscript params <$> ($ᵗ BatchTranscript (ZMod q) n (errorCount params n p))

theorem zero_advantage (D : Observer params n p) :
    (zero params n p noise >>= D).boolDistAdvantage (ideal params n p >>= D) =
      LearningWithErrors.realAdvantage (binary n (errorCount params n p) noise)
        (liftObserver params n p D) := by
  rw [advantage_eq_boolDistAdvantage]
  unfold LearningWithErrors.randomExperiment
  rw [show LearningWithErrors.uniformDistr (binary n (errorCount params n p) noise) =
    ($ᵗ BatchTranscript (ZMod q) n (errorCount params n p)) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  simp [zero, ideal, LearningWithErrors.realExperiment, liftObserver, monad_norm]

theorem advantage_le (D : Observer params n p) :
    advantage params n p noise D ≤
      (real params n p noise >>= D).boolDistAdvantage (ideal params n p >>= D) +
      LearningWithErrors.realAdvantage (binary n (errorCount params n p) noise)
        (liftObserver params n p D) := by
  rw [← zero_advantage]
  unfold advantage ProbComp.boolDistAdvantage
  rw [abs_sub_comm (Pr[= true | zero params n p noise >>= D]).toReal]
  exact abs_sub_le _ _ _

open GSWQuadraticPreimageGSW in
def challenge (A : StoredAdversary params n p) : Observer params n p :=
  fun v ↦ GSWMasking.game params (pure (maskingView params v)) A

open GSWQuadraticPreimageGSW in
theorem operational_eq (A : StoredAdversary params n p) :
    evalDist (GSWMasking.operationalGame params noise A) =
      evalDist (real params n p noise >>= challenge params n p A) := by
  rw [GSWMasking.evalDist_operationalGame_eq_game]
  simp [GSWMasking.game, GSWMasking.operationalView, real, challenge, maskingView,
    GSWStoredSecurityView.publicView, monad_norm]

open GSWQuadraticPreimageGSW in
theorem ideal_bound (A : StoredAdversary params n p) :
    |(Pr[= true | ideal params n p >>= challenge params n p A]).toReal - 1 / 2| ≤
      ((n + 1) * params.levels) * (Real.sqrt ((q : ℝ) ^ (n + 1) / (2 : ℝ) ^ p) / 2) := by
  have h := evalDist_map_bijective_uniform_cross (α := BatchTranscript (ZMod q) n (errorCount params n p)) (Layout.unpack params n p)
    (Layout.unpack params n p).bijective
  have he := FormalProof4FHE.SharedRandomness.evalDist_bind_eq_of_evalDist_eq h
    (fun v ↦ observe params (liftStoredAdversary params A) v)
  have he' : evalDist (ideal params n p >>= challenge params n p A) =
      evalDist (GSWMasking.game params ($ᵗ MaskingView params n p)
        (liftStoredAdversary params A)) := by
    simpa [ideal, challenge, Layout.store_eq, maskingView, storeView, GSWMasking.game,
      observe, liftStoredAdversary, monad_norm] using he
  rw [probOutput_congr (rfl : true = true) he']
  exact ideal_game_abs_advantage_le params _

open GSWQuadraticPreimageGSW in
theorem indCPA_le (A : StoredAdversary params n p) :
    |(Pr[= true | GSWMasking.operationalGame params noise A]).toReal - 1 / 2| ≤
      advantage params n p noise (challenge params n p A) +
      LearningWithErrors.realAdvantage (binary n (errorCount params n p) noise)
        (liftObserver params n p (challenge params n p A)) +
      ((n + 1) * params.levels) * (Real.sqrt ((q : ℝ) ^ (n + 1) / (2 : ℝ) ^ p) / 2) := by
  rw [probOutput_congr (rfl : true = true) (operational_eq params n p noise A),
    ← zero_advantage]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (ProbComp.boolDistAdvantage_triangle _ _ _) (ideal_bound params n p A))

end FormalProof4FHE.LWE.GSWOneCircular
