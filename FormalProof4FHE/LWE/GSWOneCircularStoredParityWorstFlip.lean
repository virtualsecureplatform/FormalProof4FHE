import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeUncovered

/-! # Conditional recovery on a single fresh stored key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "φ" => shape (native k) N (publicSamples k)
local notation "ω" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "blind" => ($ᵗ Secret k)
local notation "idealErr" => UniformInterval.draw (modulus k) (wideRadius k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)
variable (f : Guess k) (s b : Secret k)

noncomputable def chance (χ : ProbComp R) :=
  (Pr[= s | (fun x ↦ f (save x)) <$> fixedKey χ s]).toReal

noncomputable def score := chance k f s (fresh k)

theorem bounds : 0 ≤ score k f s ∧ score k f s ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩

theorem mean_score :
    wins k f = expectation blind (score k f) := by
  rw [wins,success,expectation_congr_evalDist
    (keygen_realView_evalDist (n := N) (p := publicSamples k) (native k) (fresh k))]
  simp only [Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext t
  rw [score,chance,← RandomCheck.indicator,expectation_map]
  apply congrArg (expectation _)
  funext a
  by_cases h : t = f (save a) <;> simp [h,eq_comm]

def retarget : Guess k := fun v ↦ GSWBinaryRandomization.flip b (f (save (transformTranscript φ ω b (read v))))

theorem inverse_flip (t : Secret k) : GSWBinaryRandomization.flip b (GSWBinaryRandomization.flip b t) = t := by
  funext j
  unfold GSWBinaryRandomization.flip
  cases b j <;> cases t j <;> rfl

theorem flip_chance :
    chance k (retarget k f b) s idealErr = chance k f (GSWBinaryRandomization.flip b s) idealErr := by
  have hs : evalDist ((fun x ↦ -x) <$> idealErr) = evalDist idealErr :=
    Tangent.Clique.Direct.Flip.symmetry (wideRadius k) (some ((0 : Fin 1), (0 : R)))
  have ht : evalDist (transformTranscript φ ω b <$> fixedKey idealErr s) =
      evalDist (fixedKey idealErr (GSWBinaryRandomization.flip b s)) :=
    GSWBinaryRandomization.transformTranscript_realView_evalDist φ ω b
      (ProbComp.sampleIID M idealErr) s
      (GSWBinaryRandomization.transformError_sampleIID_evalDist φ b idealErr hs)
  unfold chance
  rw [← RandomCheck.indicator,← RandomCheck.indicator,expectation_map,expectation_map,
    ← expectation_congr_evalDist ht,expectation_map]
  apply congrArg (expectation _)
  funext x
  simp only [retarget,unpack,readView_storeTranscript]
  refine if_congr ⟨fun h ↦ ?_,fun h ↦ ?_⟩ rfl rfl
  · rw [← h,inverse_flip]
  · rw [h,inverse_flip]

noncomputable def loss := 2 * ((M:ℝ) * (1/2:ℝ)^retries k)

theorem sampled : |score k f s - chance k f s idealErr| ≤ (M:ℝ) * (1/2:ℝ)^retries k := by
  unfold score chance fresh count
  rw [← Circuit.hit,← Circuit.hit]
  unfold Sketch.accept
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans ?_
  refine (tvDist_map_le (fun t ↦ decide (t = s)) _ _).trans ?_
  refine (tvDist_map_le (fun x ↦ f (save x)) _ _).trans ?_
  exact WeakCompiler.ticket (native k) (n := N) (publicSamples k) (wideRadius k) (retries k) s

theorem retarget_bound :
    score k f (GSWBinaryRandomization.flip b s) ≤ score k (retarget k f b) s + loss k := by
  have h := (abs_le.mp (sampled k (retarget k f b) s)).1
  rw [flip_chance] at h
  unfold loss
  linarith [(abs_le.mp (sampled k f (GSWBinaryRandomization.flip b s))).2]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
