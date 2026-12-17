import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixPeerVector
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingDoubleFamily

/-! # Ordinary narrow LWE search in the unmodified native batch -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

open IntervalCover.Circuit.Gates.Validation (checkPoly check_eval)
open IntervalCover.Circuit.Gates.Decode (unpack)

noncomputable def ordinary (g : Batch k → Secret k) :=
  Plain.score (narrow k) (native k) r₀
    (fun x ↦ pure (g (unpack (native k) r₀ x)))

def testOrdinary (g : Batch k → Secret k) :=
  Plain.validate (native k) r₀ (wideRadius k)
    (fun x ↦ pure (g (unpack (native k) r₀ x)))

theorem ordinary_gates (J : Polynomial ℕ) (g : Batch k → Secret k)
    (hg : ∀ i, Builds raw {fun x ↦ g x i} (J.eval k)) :
    Mixture raw (liftObserver (native k) N r₀ (testOrdinary k g)) ((checkPoly J).eval k) := by
  let F := fun x : V ↦ g (unpack (native k) r₀ x)
  have hf (i) : Builds S {fun x ↦ F x i} (J.eval k) := by
    simpa only [pull,Set.image_singleton] using! (hg i).subst (unpack (native k) r₀)
  rw [check_eval]
  refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ x ↦ Plain.check (native k) r₀
    (wideRadius k) x (g x),fun _ ↦ zero_le_one,by simp,fun _ ↦ ?_,?_⟩
  · have h := (Plain.deterministic (native k) r₀
      (show modulus k = 2^W by unfold modulus; rfl) (wideRadius k) hf).subst save
    simpa only [wires,StoredParity.Circuit.wires,stored,pull,Set.image_image,Set.image_singleton,
      Function.comp_def,F,unpack,readView_storeTranscript,Set.image_id'] using! h
  intro x
  simp [liftObserver,testOrdinary,Plain.validate,unpack,readView_storeTranscript]

theorem ordinary_secure (hl : Hard dimension) (J : Polynomial ℕ) (G : ∀ i, Batch i → Secret i)
    (hg : ∀ i o, Builds (batch (modulus i) (dimension i) (count i) (width i))
      {fun x ↦ G i x o} (J.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (ordinary i (G i))) := by
  choose f hf hu using fun i ↦ Correction.Affine.Lossy.Gates.padded (narrow i) _
    (ordinary_gates i J (G i) (hg i))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (hl (checkPoly J) f hf)
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [eventually_ge_atTop 11] with i hi'
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (add_le_add (hu i) le_rfl)
  rw [← zero_advantage]
  have hr : narrowPrecision i ≤ wideRadius i := by
    refine le_trans ?_ (Disclosure.Selective.Counts.peer_radius i hi')
    have hn : 0 < dimension i := by change 0 < 2*(i+1)^5*1; positivity
    exact (Nat.le_mul_of_pos_left _ hn).trans (Nat.le_mul_of_pos_left _ (by decide))
  refine (Plain.real_le (narrow i) (native i) (publicSamples i) (wideRadius i)
    (fun x ↦ pure (G i (unpack (native i) (publicSamples i) x)))
    (fun x hx ↦ (narrow_support_bound i x hx).trans hr)).trans ?_
  refine le_trans ?_ (add_le_add le_rfl ((Plain.false_positive (native i) (publicSamples i)
    (wideRadius i) (fun x ↦ pure (G i (unpack (native i) (publicSamples i) x)))).trans
      (StoredParity.margin i (by omega))))
  unfold ProbComp.boolDistAdvantage
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
