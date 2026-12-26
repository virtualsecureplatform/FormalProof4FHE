import FormalProof4FHE.LWE.GSWOneCircularWalshProductFamily
import FormalProof4FHE.LWE.GSWOneCircularWalshProductMeasurements
import FormalProof4FHE.LWE.GSWOneCircularOrientationRankBound

/-! # Almost n binary linear measurements chosen by the normalized key -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshProduct

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open LeftoverHash (binarySubsetSum)

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters BoundedMoment StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe observe_blank blank)
open NativeBias (pay uniform_average pattern)
open Extrapolate (score)

open NativeOrientation (act select pack_present present)
open Tangent.Clique.Direct.Complement (applyTo publicMap real_score)
open NativeDisclosure (restored)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub

/-- Acceptance at a fixed normalized view, as a function of the restored orientations. -/
noncomputable def row (d : offer) (X : Obs) : K → ℝ :=
  OrientationRank.table k (restored k d) X

def family (d : offer) : Family := fun s ↦ applyTo g pub d (pattern s)

theorem row_pay (d : offer) (X : Obs) :
    pay k (family k d) X = fun s ↦ row k d X (combine (select k X) s) := by
  funext s
  have he : combine (select k X) s = combine s (select k X) := by
    funext i
    simp only [combine,Bool.xor_comm]
  simp only [he,pay,family,applyTo,publicMap,readView_storeTranscript]
  change Pr[= true | d (save (act k s X))].toReal =
    Pr[= true | d (NativeOrientation.pack k (present k s X))].toReal
  rw [pack_present]

theorem translate {n r : ℕ} {f : Bits n → ℝ} (hf : Omits r f) (u : Bits n) :
    Omits r (fun s ↦ f (combine u s)) := by
  obtain ⟨I,hi,h⟩ := hf
  have he : spectrum (fun s ↦ f (combine u s)) ⊆ spectrum f := by
    intro w hw
    simp only [spectrum,Finset.mem_filter,Finset.mem_univ,true_and,
      NativeBias.shift_coefficient] at hw ⊢
    exact right_ne_zero_of_mul hw
  exact ⟨I,hi,fun w hw v hv ↦ h w (he hw) v (he hv)⟩

theorem covered (d : offer) {r : ℕ} (h : ∀ X, Omits r (row k d X)) :
    Covered k r (family k d) := by
  intro X
  rw [row_pay]
  exact translate (h X) _

attribute [local irreducible] score observe

theorem real_bound (d : offer) : NativeProtocol.realGap k d ≤
    NativeFlip.retryCost k + meanGap k (family k d) (blank k) := by
  have he : (𝔼 s, score uniformView (family k d s)) = score uniformView d := by
    simp only [family,NativeFlip.ideal_apply,Finset.expect_const Finset.univ_nonempty]
  rw [NativeProtocol.realGap,real_score,meanGap,he]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl)
  refine uniform_average _ _ (fun s ↦ ?_)
  rw [observe_blank]
  have heq : liftObserver g N pub (family k d s) =
      fun X ↦ d (save (act k s X)) := by
    funext X
    simp only [family,liftObserver,applyTo,publicMap,readView_storeTranscript,act]
  rw [heq]
  exact NativeOrientation.fresh_bound k d s

theorem security (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, ∀ X, Omits (reserve i) (row i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  obtain ⟨ε,he,hx⟩ := family_bound hl (NativeFlip.cost P)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add NativeFlip.retry_small he) (NativeFlip.zero_to_ideal hl P d hd))
  filter_upwards [h,hx] with i hi ht
  have hf := ht (family i (d i)) (fun s ↦
    NativeFlip.public_gates i P _ (hd i) (pattern s)) (covered i _ hi) (blank i)
  exact ENNReal.ofReal_le_ofReal ((NativeProtocol.original_gap i (d i)).trans
    (add_le_add ((real_bound i _).trans (add_le_add le_rfl hf)) le_rfl))

/-- The normalized view chooses the whole list of parities. The
acceptance probability can be any function of the resulting bits. -/
theorem measurements (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (m : ℕ → ℕ)
    (hm : ∀ᶠ i in atTop, m i + reserve i ≤ dimension i)
    (h : ∀ᶠ i in atTop, ∀ X, Reads (m i) (row i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  refine security hl P d hd ?_
  filter_upwards [hm,h] with i hi hi'
  exact fun X ↦ of_reads hi (hi' X)

/-- The allowed number of answers divided by n tends to one. -/
def available (i : ℕ) := dimension i - reserve i

theorem almost_all (a : ℕ) :
    ∀ᶠ i in atTop, a * (dimension i - available i) ≤ dimension i := by
  filter_upwards [vanishing a] with i hi
  exact (Nat.mul_le_mul_left _ (show dimension i - available i ≤ reserve i by
    unfold available; omega)).trans hi

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, ∀ X, Reads (available i) (row i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  refine measurements hl P d hd available ?_ h
  filter_upwards [vanishing 1] with i hi
  unfold available
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshProduct
