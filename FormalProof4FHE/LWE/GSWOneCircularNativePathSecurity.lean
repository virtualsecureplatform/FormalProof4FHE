import FormalProof4FHE.LWE.GSWOneCircularNativePathFactors

/-! # Fresh GSW security from the average variation after projection -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePath
open Prediction
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open HelperEntropy NativeHints
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank)
open NativeSpan (processed sampleGiven Factored factored_bound)
open NativeShift (Correct shifted shifted_gates)
open Mini.Remix (smaller atRoot)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k

variable {l : ℕ}
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ
local notation "ScaleOK" => (atRoot k ≤ k)
local notation "Wide" => ((k+1)^5 ≤ remaining k)
local notation "quota" => (NativeHints.budget k:ℝ)

theorem values (D : offer) (Z : Move) (X : Obs) (s : Ks) :
    NativeShift.table k D Z X s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩

theorem change_bound (hk : ScaleOK) (p : Path N l) (J : Scores) {L : ℝ}
    (h : ∀ X, variation (fun i ↦ J X (p.atStep i)) (2^l) ≤ L) :
    amount p (processed k hk J) ≤ L := by
  refine Finset.expect_le Finset.univ_nonempty fun T _ ↦
    Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_
  exact (average_variation (sampleGiven k hk T z) (fun X i ↦ J X (p.atStep i)) _).trans
    ((Span.mono_E _ h).trans (expectation_const _ L).le)

theorem factor_center (hk : ScaleOK) (hs : Wide) (J : Scores) {r : ℝ}
    (hf : Factored (processed k hk J) r) (hr : r ≤ quota) :
    NativeProtocol.centered k hk J ≤ NativeHints.loss k := by
  apply Real.le_sqrt (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) (by positivity) |>.mpr
  exact (factored_bound _ hf).trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)) (by positivity)).trans (budget_le k hs))

theorem cost_center (hk : ScaleOK) (hs : Wide) (D : offer) (Z : Move) (p : Path N l)
    (h : price l (amount p (processed k hk (NativeShift.table k D Z))) ≤ quota) :
    NativeProtocol.centered k hk (NativeShift.table k D Z) ≤ NativeHints.loss k := by
  exact factor_center k hk hs _ (via_changes p _ (fun s T z ↦
    average_mem (sampleGiven k hk T z) _ (fun X ↦ values k D Z X s))) h

theorem price_mono {x y : ℝ} (h : x ≤ y) : price l x ≤ price l y := by
  unfold price
  gcongr

open GSWQuadraticPreimageGSW Tangent

theorem blank_shift (D : offer) (Z : Move) :
    NativeProtocol.table k (fun s ↦ shifted k D (Z s)) (blank k) = NativeShift.table k D Z := by
  have hz : stamp (native k) pub (blank k) = 0 := by
    have hu : jointMessages (p := pub) (native k) (blank k) = 0 := by
      funext j
      unfold errorCount at j
      refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;>
        simp [jointMessages,selfKeyMessages,binaryEmbed,blank] <;> rfl
    rw [stamp,hu]
    apply Prod.ext
    · ext i j; simp [maskShift]
    ext j; simp [bodyShift]
  funext X s
  simp only [NativeProtocol.table,hz,add_zero,NativeProtocol.test,NativeShift.shifted,
    IntervalCover.Circuit.Gates.Decode.unpack,readView_storeTranscript,NativeShift.table]

end

/-! ## Security from the variation of acceptance probabilities -/

section

variable (k : ℕ)

variable {l : ℕ}

theorem centered_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (h : ∀ᶠ i in atTop, ∀ hi : atRoot i ≤ i, (i+1)^5 ≤ remaining i → ∃ Z,
      Correct i Z ∧
        NativeProtocol.centered i hi (NativeShift.table i (D i) Z) ≤ NativeHints.loss i) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,hε,ht⟩ := NativeProtocol.reduction hl (queryPoly P)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add hε NativeHints.loss_small) (NativeFlip.zero_to_ideal hl P D hd))
  filter_upwards [h,ht,smaller,HelperEntropy.space] with i hi hh hk hs
  obtain ⟨Z,hz,ha⟩ := hi hk hs
  have hx := hh hk (fun s ↦ shifted i (D i) (Z s))
    (fun s ↦ shifted_gates i P _ (hd i) (Z s)) (blank i)
  rw [blank_shift] at hx
  apply ENNReal.ofReal_le_ofReal
  exact (NativeProtocol.original_gap i (D i)).trans (add_le_add
    ((NativeShift.real_bound i _ Z hz).trans (hx.trans (add_le_add le_rfl ha))) le_rfl)

theorem energy_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (h : ∀ᶠ i in atTop, ∀ hi : atRoot i ≤ i, ∃ Z l, ∃ (p : Path (dimension i) l),
      Correct i Z ∧ energy p (processed i hi (NativeShift.table i (D i) Z)) *
        ((l:ℝ)+1) ≤ NativeHints.budget i) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply centered_secure hl P D hd
  filter_upwards [h] with i hi hk hs
  obtain ⟨Z,l,p,hz,ha⟩ := hi hk
  exact ⟨Z,hz,factor_center i hk hs _ (factor p _) ha⟩

theorem average_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (h : ∀ᶠ i in atTop, ∀ hi : atRoot i ≤ i, ∃ Z l, ∃ (p : Path (dimension i) l),
      Correct i Z ∧ price l (amount p (processed i hi (NativeShift.table i (D i) Z))) ≤
        NativeHints.budget i) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply centered_secure hl P D hd
  filter_upwards [h] with i hi hk hs
  obtain ⟨Z,l,p,hz,ha⟩ := hi hk
  exact ⟨Z,hz,cost_center i hk hs _ Z p ha⟩

theorem path_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (h : ∀ᶠ i in atTop, ∃ Z l, ∃ (p : Path (dimension i) l), ∃ L,
      Correct i Z ∧ price l L ≤ NativeHints.budget i ∧
      ∀ X, variation (fun j ↦ NativeShift.table i (D i) Z X (p.atStep j)) (2^l) ≤ L) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply average_secure hl P D hd
  filter_upwards [h] with i hi hk
  obtain ⟨Z,l,p,L,hz,ha,hv⟩ := hi
  exact ⟨Z,l,p,hz,(price_mono (change_bound i hk p _ hv)).trans ha⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePath
