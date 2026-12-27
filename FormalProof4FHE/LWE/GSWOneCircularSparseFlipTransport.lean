import FormalProof4FHE.LWE.GSWOneCircularShortCliqueSecurity
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFlip
import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverGates
import FormalProof4FHE.LWE.GSWOneCircularPairRefresh

/-! # Fresh GSW observations after a public change of secret -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.SparseFlip

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)


open GSWBinaryRandomization (transformTranscript)
open IntervalCover.Circuit.Gates.Decode (unpack)
open HiddenPositions (Choices reachNear Enough)
open PrecisionGates (twoWidths twoWidths_fits)
open StoredParity.Circuit.Correction.Worst (loss inverse_flip)

/-! ## Changing the support of the binary secret in a fresh key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "fix" => observe k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "obs" => HelperEntropy.Observation k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "φ" => shape (native k) N (publicSamples k)
local notation "ω" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "readRaw" => unpack (native k) (publicSamples k) (n:=N)
local notation "idealErr" => UniformInterval.draw (modulus k) (wideRadius k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (replaceMessage signal_product observe_blank message product)

def indicator {n : ℕ} (U : Finset (Fin n)) : Bits n := fun i ↦ decide (i ∈ U)

theorem flipped {n : ℕ} (t : Bits n) (U : Finset (Fin n)) :
    GSWBinaryRandomization.flip t (indicator U) = FreshSphere.flip t U := by
  funext i
  by_cases h : i ∈ U <;> cases ht : t i <;>
    simp [GSWBinaryRandomization.flip,MultiKeyAffine.maskedBit,indicator,h,FreshSphere.flip,ht]

def applyRaw (f : obs → obs) (D : offer) : offer := fun v ↦ D (save (f (readRaw v)))

def rotate (t : Ks) : offer → offer := applyRaw k (transformTranscript φ ω t)

def shift (t : Ks) : offer → offer := applyRaw k (Pair.Refresh.change t)

def randomize (D : offer) : offer := fun v ↦ ($ᵗ Ks) >>= fun t ↦ rotate k t D v

noncomputable def atNoise (χ : ProbComp Q) (D : offer) (x : Ks) :=
  score (fixedKey χ x) (fun a ↦ D (save a))

theorem genuine (D : offer) (x : Ks) :
    fix D x x = atNoise k (fresh k) D x := by
  unfold StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.observe atNoise
  have hx (a : obs) : replaceMessage k x x a = a := by
    rw [replaceMessage,← signal_product,show message k x x = product k x from rfl,sub_add_cancel]
  simp only [hx]

theorem map_score {X Y' : ProbComp obs} (f : obs → obs) (D : offer)
    (h : evalDist (f <$> X) = evalDist Y') :
    score X (fun a ↦ applyRaw k f D (save a)) = score Y' (fun a ↦ D (save a)) := by
  unfold score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  rw [← SharedRandomness.evalDist_bind_eq_of_evalDist_eq h]
  simp only [applyRaw,unpack,readView_storeTranscript,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc]
  rfl

theorem uniform (s : GSWBinaryRandomization.Shape N (count k)) (v : Y) (t : Ks) (D : offer) :
    score fair (applyRaw k (transformTranscript s v t) D) = score fair D := by
  simp only [GSWOneCircular.ideal,score,map_eq_bind_pure_comp,Function.comp_def,bind_assoc]
  exact map_score k _ D (GSWBinaryRandomization.transformTranscript_uniform_evalDist s v t)

theorem blank_shift (t : Ks) (D : offer) (x : Ks) :
    fix (shift k t D) x (blank k) = fix D (GSWBinaryRandomization.flip t x) (blank k) := by
  rw [observe_blank,observe_blank]
  exact map_score k _ D (Pair.Refresh.fixed t x (fresh k))

theorem interval (t : Ks) (D : offer) (x : Ks) :
    atNoise k idealErr (rotate k t D) x =
      atNoise k idealErr D (GSWBinaryRandomization.flip t x) := by
  have hs : evalDist ((fun z ↦ -z) <$> idealErr) = evalDist idealErr :=
    Tangent.Clique.Direct.Flip.symmetry (wideRadius k) (some ((0 : Fin 1), (0 : Q)))
  exact map_score k _ D
    (GSWBinaryRandomization.transformTranscript_realView_evalDist φ ω t
      (ProbComp.sampleIID (count k) idealErr) x
      (GSWBinaryRandomization.transformError_sampleIID_evalDist φ t idealErr hs))

theorem retries_bound (D : offer) (x : Ks) :
    |fix D x x - atNoise k idealErr D x| ≤ (count k:ℝ) * (1/2:ℝ)^retries k := by
  rw [genuine]
  unfold atNoise score
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans ?_
  refine (tvDist_bind_right_le (fun a ↦ D (save a)) _ _).trans ?_
  exact WeakCompiler.ticket (native k) (n := N) Pub (wideRadius k) (retries k) x

theorem rotated (t : Ks) (D : offer) (x : Ks) :
    |fix (rotate k t D) x x -
      fix D (GSWBinaryRandomization.flip t x) (GSWBinaryRandomization.flip t x)| ≤ loss k := by
  have h := retries_bound k (rotate k t D) x
  rw [interval] at h
  have hj := retries_bound k D (GSWBinaryRandomization.flip t x)
  rw [abs_sub_comm] at hj
  unfold loss
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h hj)

end

/-! ## A uniform mask sampled by the observer -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "fix" => observe k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)

theorem averaged (X : ProbComp View) (D : offer) :
    score X (randomize k D) = 𝔼 t, score X (rotate k t D) := by
  unfold score randomize
  rw [← StoredParity.average]
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  rw [evalDist_bind_bind_swap]

theorem fair_rotation (D : offer) : score fair (randomize k D) = score fair D := by
  rw [averaged]
  simp only [rotate,uniform,Finset.expect_const Finset.univ_nonempty]

theorem mean_score (D : offer) (x : Ks) :
    fix (randomize k D) x x = 𝔼 t, fix (rotate k t D) x x := by
  simp only [genuine,atNoise]
  have h := averaged k (save <$> fixedKey (fresh k) x) D
  simp only [score,map_eq_bind_pure_comp,Function.comp_def,bind_assoc] at h
  exact h

theorem flip_average (x : Ks) (f : Ks → ℝ) :
    (𝔼 t, f (GSWBinaryRandomization.flip t x)) = 𝔼 s, f s := by
  have h := expectation_congr_evalDist (GSWBinaryRandomization.flip_uniform_evalDist x) f
  rw [expectation_map] at h
  simp only [SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card] at h
  exact h

theorem real_bound (D : offer) (x : Ks) :
    |fix (randomize k D) x x - 𝔼 s, fix D s s| ≤ loss k := by
  rw [mean_score,← flip_average k x (fun s ↦ fix D s s)]
  exact PlantedMasks.uniform_bound (fun t ↦ rotated k t D x)

theorem small_loss : negligible (fun i ↦ ENNReal.ofReal (loss i)) := by
  refine negligible_of_le ?_ StoredParity.Circuit.Correction.Worst.error_small
  intro i
  apply ENNReal.ofReal_le_ofReal
  unfold StoredParity.Circuit.Correction.Worst.error
  exact le_add_of_nonneg_left (by positivity)

end

end FormalProof4FHE.LWE.GSWOneCircular.SparseFlip
