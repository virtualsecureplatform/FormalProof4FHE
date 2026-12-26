import FormalProof4FHE.LWE.GSWOneCircularWalshBandNative
import FormalProof4FHE.LWE.GSWOneCircularPairedAverageSecurity

/-! # An equivalent condition on the intermediate Walsh coefficients -/

open scoped BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshBand

open Prediction
open Parity (walsh combine)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters BoundedMoment StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe observe_blank blank)
open NativeBias (pay uniform_average pattern)
open Extrapolate (score)

open NativeOrientation (act)
open Tangent.Clique.Direct.Complement (applyTo publicMap real_score)

/-! ## The exact remaining comparison for unrestricted stored observers -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "realView" => GSWOneCircular.real g N pub (fresh k)
local notation "zeroView" => GSWOneCircular.zero g N pub (fresh k)
local notation "full" => advantage g N pub (fresh k)

theorem advantage_eq (d : offer) :
    full d = |score realView d - score zeroView d| := rfl

attribute [local irreducible] score observe signed term

noncomputable def contribution (d : offer) : ℝ :=
  if hk : atRoot k ≤ k then |term k hk (family k d)| else 0

theorem signed_close (d : offer) :
    |(score realView d - score zeroView d) - signed k (family k d)| ≤
      NativeFlip.retryCost k + |score zeroView d - score uniformView d| := by
  have he : (𝔼 s, score uniformView (family k d s)) = score uniformView d := by
    simp only [family,NativeFlip.ideal_apply,Finset.expect_const Finset.univ_nonempty]
  rw [signed,he,real_score]
  refine (four_point _ _ _ _).trans (add_le_add ?_ le_rfl)
  refine uniform_average _ _ (fun s ↦ ?_)
  rw [observe_blank]
  have heq : liftObserver g N pub (family k d s) =
      fun X ↦ d (save (act k s X)) := by
    funext X
    simp only [family,liftObserver,applyTo,publicMap,readView_storeTranscript,act]
  rw [heq]
  exact NativeOrientation.fresh_bound k d s

theorem close (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal
      |advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i) -
        contribution i (d i)|) := by
  obtain ⟨ε,he,hx⟩ := transfer hl (NativeFlip.cost P)
  have ht := negligible_ofReal_add NativeFlip.retry_small (NativeFlip.zero_to_ideal hl P d hd)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht he)
  filter_upwards [hx,smaller] with i hi hk
  apply ENNReal.ofReal_le_ofReal
  rw [contribution,dite_eq_left hk,advantage_eq]
  have hf := hi hk (family i (d i)) (fun s ↦
    NativeFlip.public_gates i P _ (hd i) (pattern s))
  have hg := (abs_sub_le _ (signed i (family i (d i))) _).trans
    (add_le_add (signed_close i (d i)) hf)
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans hg

theorem observer_iff (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) ↔
      negligible (fun i ↦ ENNReal.ofReal (contribution i (d i))) :=
  PairedAverage.equivalent (close hl P d hd)

/-- Only the signed middle contribution remains for arbitrary circuits. -/
theorem circular_iff (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal (contribution i (d i))) :=
  ⟨fun h P d hd ↦ (observer_iff hl P d hd).mp (h P d hd),
    fun h P d hd ↦ (observer_iff hl P d hd).mpr (h P d hd)⟩

end

/-! ## An exception for one arbitrary frequency -/

section

variable {n r : ℕ}
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ

theorem absolute_shift (f : Fn) (t w : K) :
    |coefficient (fun s ↦ f (combine t s)) w| = |coefficient f w| := by
  rw [NativeBias.shift_coefficient,abs_mul]
  rcases Parity.unit w t with ht|ht <;> simp [ht]

theorem translate (f : Fn) (t : K) :
    band (fun s ↦ f (combine t s)) = band f := by
  ext w
  simp only [band_iff,absolute_shift]

theorem shift_fits {f : Fn} (h : Fits r f) (t : K) :
    Fits r (fun s ↦ f (combine t s)) := by
  unfold Fits
  rw [translate]
  exact h

/-- Allow an arbitrary full spectrum if all but one of its entries
avoid the intermediate interval. -/
def Outside (f : Fn) :=
  ∃ z, ∀ w : K, w ≠ z → cutoff n ^ 2 * |coefficient f w| ≤ 1 ∨ 1 ≤ cutoff n * |coefficient f w|

theorem fits_outside {f : Fn} (hr : r ≤ n) (h : Outside f) : Fits r f := by
  obtain ⟨z,hz⟩ := h
  have he (w) (hw : w ∈ band f) : w = z := by
    by_contra hn
    obtain ⟨ht,hu⟩ := (band_iff f w).mp hw
    exact (hz w hn).elim (not_le_of_gt hu) (not_le_of_gt ht)
  exact ⟨Finset.univ,by simpa,fun u hu v hv _ ↦ (he u hu).trans (he v hv).symm⟩

theorem fits_empty {f : Fn} (hr : r ≤ n) (h : band f = ∅) : Fits r f := by
  exact ⟨Finset.univ,by simpa,fun _ hu ↦ by simp [h] at hu⟩

end

section

variable (k : ℕ)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

theorem selected (d : offer) (h : ∀ X, Fits (reserve k) (row k d X)) (X : Obs) :
    Fits (reserve k) (pay k (family k d) X) := by
  rw [row_pay]
  exact shift_fits (h X) _

theorem security (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, ∀ X, Fits (reserve i) (row i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  refine (observer_iff hl P d hd).mpr
    (negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [h,ready,smaller] with i hi hr hk
  rw [contribution,dite_eq_left hk]
  exact ENNReal.ofReal_le_ofReal (term_bound i hk hr _ (selected i _ hi))

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, ∀ X, Outside (row i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  refine security hl P d hd ?_
  filter_upwards [h,vanishing 1] with i hi hr
  exact fun X ↦ fits_outside (by simpa using hr) (hi X)

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshBand
