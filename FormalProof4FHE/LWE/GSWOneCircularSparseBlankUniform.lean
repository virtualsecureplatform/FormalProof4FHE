import FormalProof4FHE.LWE.GSWOneCircularSparseFlipCost

/-! # Sparse fresh zero keys including the public rows -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.SparseBlank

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

open SparseFlip (indicator flipped shift shift_gates randomize random_gates real_bound)
open HiddenPositions (key risk)
open ProjectionTest (label)

/-! ## A zero key on a hidden support with arbitrary short advice -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "fix" => observe k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

local notation "set" => Finset (Fin (dimension k))

local notation "tiny" => (1/2:ℝ)^k

variable {S J : Type} [Fintype S] [Nonempty S] [Fintype J]
variable {d j : ℕ} {ε : ℝ}

noncomputable def error (D : offer) (x : Ks) :=
  |fix D x (blank k) - score fair D|

theorem change (t : Ks) (D : offer) (U : set) :
    error k (shift k t D) (FreshSphere.flip t U) = error k D (indicator U) := by
  rw [error,error,SparseFlip.blank_shift,← flipped,inverse_flip]
  have h : score fair (shift k t D) = score fair D :=
    SparseFlip.uniform k (fun _ ↦ .zero) 0 t D
  rw [h]

noncomputable def price (d : ℕ) (ε : ℝ) := FreshEntropy.loss k * (ε + risk k d + tiny)

theorem finite {g : ℕ} (h : Close k d g ε)
    (U : S → (set)) (hu : ∀ x, (U x).card ≤ j) (hi : Function.Injective U)
    (a : Ks × S → J) (hs : Enough k d j (Fintype.card S) (Fintype.card J))
    (D : Ks × J → offer) (hD : ∀ l, Mixture wire (D l) g) :
    (𝔼 t, 𝔼 x, error k (D (t,a (t,x))) (FreshSphere.flip t (U x))) ≤ price k d ε := by
  have he := HiddenPositions.energy k U hu hi a hs
  have ht := ProjectionTest.translated_bound k _ _ he D (fun l ↦ h _ (hD l))
    (fun _ ↦ stamp (native k) Pub (blank k))
  rw [← Finset.univ_product_univ,Finset.expect_product] at ht
  simp only [error,as_message,price,add_assoc,add_comm (risk k d)]
  exact ht

theorem sparse (P : Polynomial ℕ) (h : Close k d ((SparseFlip.budget P).eval k) ε)
    (U : S → (set)) (hu : ∀ x, (U x).card ≤ j) (hi : Function.Injective U)
    (a : S → J) (hs : Enough k d j (Fintype.card S) (Fintype.card J))
    (D : J → offer) (hD : ∀ l, Mixture wire (D l) (P.eval k)) :
    (𝔼 x, error k (D (a x)) (indicator (U x))) ≤ price k d ε := by
  have ht := finite k h U hu hi (fun p ↦ a p.2) hs (fun l ↦ shift k l.1 (D l.2))
    (fun l ↦ shift_gates k l.1 P _ (hD _))
  simp only [change,Finset.expect_const Finset.univ_nonempty] at ht
  exact ht

theorem ordinary (P : Polynomial ℕ) (h : Close k d (P.eval k) ε)
    (U : S → (set)) (hu : ∀ x, (U x).card ≤ j) (hi : Function.Injective U)
    (hs : Enough k d j (Fintype.card S) 1)
    (D : offer) (hD : Mixture wire D (P.eval k)) :
    (𝔼 s, error k D s) ≤ price k d ε := by
  have ht := finite k h U hu hi (fun _ ↦ ()) (by simpa only [Fintype.card_unit] using hs)
    (fun _ ↦ D) (fun _ ↦ hD)
  rw [Finset.expect_comm] at ht
  simp only [← flipped,SparseFlip.flip_average k _ (error k D),
    Finset.expect_const Finset.univ_nonempty] at ht
  exact ht

end

/-! ## Sparse zero against uniform at all admissible weights -/

section

variable (k : ℕ)
local notation "N" => dimension k

open HiddenPositions (advice)

theorem price_small {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (price i (twoWidths (atRoot i)) (ε i))) :=
  FreshEntropy.small (negligible_ofReal_add he
    (HiddenPositions.risk_small _ (LocalReserve.sizes twoWidths twoWidths_fits)))

theorem weaken {d j c : ℕ} (h : Enough k d j ((dimension k).choose j) (2^advice k))
    (hc : c ≤ 2^advice k) :
    Enough k d j (Fintype.card (Choices N j)) c := by
  rw [HiddenPositions.volume,Enough]
  exact (Nat.mul_le_mul_right _ hc).trans h

theorem exists_support {j : ℕ} (hj : j ≤ N) : Nonempty (Choices N j) :=
  Fintype.card_pos_iff.mp (by rw [HiddenPositions.volume]; exact Nat.choose_pos hj)

theorem weight (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (J : Type) [Fintype J] (j : ℕ)
        (a : Choices (dimension i) j → J) (D : J → ViewObserver i),
        reachNear i ≤ j → j ≤ dimension i / 2 → Fintype.card J ≤ 2^advice i →
        (∀ r, Mixture (StoredParity.Circuit.wires i) (D r) (P.eval i)) →
        (𝔼 x, error i (D (a x)) (indicator x.val)) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := BinaryAux.transfer twoWidths twoWidths_fits hl (SparseFlip.budget P)
  refine ⟨_,price_small he,?_⟩
  filter_upwards [h,HiddenPositions.room] with i hi hr
  intro J _ j a D hj ht hc hD
  have := exists_support i (j := j) (by omega)
  exact sparse i P hi Subtype.val (fun x ↦ (HiddenPositions.size x).le) Subtype.val_injective
    a (weaken i (hr.2 j hj ht) hc) D hD

theorem full (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (D : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        (𝔼 s, error i D s) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := BinaryAux.transfer twoWidths twoWidths_fits hl P
  refine ⟨_,price_small he,?_⟩
  filter_upwards [h,HiddenPositions.room] with i hi hr
  intro D hD
  have ht := hr.1
  have := exists_support i (j := reachNear i) (by omega)
  exact ordinary i P hi (S := Choices (dimension i) (reachNear i))
    Subtype.val (fun x ↦ (HiddenPositions.size x).le) Subtype.val_injective
    (weaken i (hr.2 _ le_rfl (by omega)) (by exact Nat.one_le_two_pow)) D hD

end

end FormalProof4FHE.LWE.GSWOneCircular.SparseBlank
