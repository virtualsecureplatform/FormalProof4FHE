import FormalProof4FHE.LWE.GSWOneCircularBlockPivotsLayout

/-! # Bounding the change of the decision by a pair of efficient tests -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ShiftBounds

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

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

open SparseClique (few supports center encode identity changeGap shift translate)
open HiddenPositions (Choices Enough risk reachNear reachFar)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (order)

open BlockChoice (countAt cells hint support secret Draw)
open MarkedCells (capacity covers picked hit Pairs)
open SparseFlip (indicator)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow gadgetBlock signal_product)
open SparseClique (slope direction cross)

open PairRecord (active trim)
open NativeMarks (keep)

open NativeRecord (Records effect put)

open Sketch (accept)
open NativeHints (proxy_body erase_lower)

open NativeBlock (Price Apart)
open AdaptiveOmission (Stable flag)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

open NativeHints (upper_pair upper_public upper_elsewhere internal)
open OmissionTests (Criterion eligible chance)
open ReadGates (work)
open NativeAdaptive (counter)

open OmissionTests (Public)
open AdaptiveOmission (sample rate moved)

/-! ## Bracketing the change of a decision at a translated mask -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "adj" => observeBody k
local notation "obs" => HelperEntropy.Observation k

def Holds (D L U : offer) (s : Ks) (v : Y) :=
  ∃ B : Mask, binaryEmbed s ᵥ* B = v ∧ ∀ X : obs,
    test k L X ≤ test k D X ∧ test k D X ≤ test k U X ∧
      test k L X ≤ test k D (X-(B,0)) ∧ test k D (X-(B,0)) ≤ test k U X

theorem fixed {D L U : offer} {s : Ks} {v : Y} (h : Holds k D L U s v) (u : Y) :
    |rate k D s (u+v) - rate k D s u| ≤ rate k U s u - rate k L s u := by
  obtain ⟨B,hb,he⟩ := h
  let f := fun A ↦ test k D (sample k s (u+v) A)
  have hr : rate k D s (u+v) = 𝔼 A, f (A-B) :=
    (Fintype.expect_equiv (Equiv.subRight B) _ f (fun _ ↦ rfl)).symm
  rw [hr]
  unfold AdaptiveOmission.rate f
  rw [← Finset.expect_sub_distrib,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun A _ ↦ ?_)
  rw [moved k s u v A B hb]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he (sample k s u A)
  exact abs_sub_le_iff.mpr ⟨sub_le_sub h₄ h₁,sub_le_sub h₂ h₃⟩

theorem price {D L U : offer} {s : Ks} {v : Y} (h : Holds k D L U s v) (u : Y) :
    |adj D s (u+v) - adj D s u| ≤ adj U s u - adj L s u := by
  simp only [AdaptiveOmission.average,expectation]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,add_right_comm u v x]
  exact mul_le_mul_of_nonneg_left (fixed k h _) ENNReal.toReal_nonneg

end

/-! ## Two independent LWE comparisons for the lower and upper bounds -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "adj" => observeBody k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

local notation "set" => Finset (Fin (dimension k))

local notation "Probe" => Bits (dimension k) → ViewObserver k
local notation "high" => NativeHints.upperPart k

def Check (T : set) (d b : ℕ) (F : Probe) :=
  ∃ A ⊆ T, d ≤ A.card ∧ Public k A F ∧ ∀ s, Mixture wire (F s) b

noncomputable def spread (L U : Probe) :=
  𝔼 s, (score fair (U s) - score fair (L s))

/-- At a fixed key, the same efficient bounds must bracket the observation
at the original and the translated mask. The translation may be chosen
mathematically using all bits of the key. -/
def Enclosed (D : offer) (d b : ℕ) (η : ℝ) :=
  ∃ (T : set) (L U : Probe), Check k T d b L ∧ Check k T d b U ∧
    (∀ s, Holds k D (L s) (U s) s (high T s)) ∧ spread k L U ≤ η

variable (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
  (hp : Price k (fresh k) d ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
include hp hδ

theorem compare {T : set} {F : Probe} {b : ℕ} (hf : Check k T d b F) (hb : b ≤ P.eval k) :
    (𝔼 s, |adj (F s) s (body k T s) - score fair (F s)|) ≤ δ := by
  obtain ⟨A,ha,ht,hu,hg⟩ := hf
  simp_rw [proxy_body]
  exact OmissionTests.compare k P hp hδ ht _ _ (fun s ↦ ReadGates.increase k (hg s) hb) hu
    (OmissionTests.outside k ha)

theorem interval {T : set} {L U : Probe} {b : ℕ} {η : ℝ}
    (hl : Check k T d b L) (hu : Check k T d b U) (hb : b ≤ P.eval k)
    (he : spread k L U ≤ η) :
    (𝔼 s, (adj (U s) s (body k T s) - adj (L s) s (body k T s))) ≤ δ + η + δ := by
  refine le_trans ?_ (add_le_add (add_le_add (compare k P hp hδ hu hb) he)
    (compare k P hp hδ hl hb))
  unfold spread
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  linarith only [le_abs_self (adj (U s) s (body k T s) - score fair (U s)),
    neg_le_abs (adj (L s) s (body k T s) - score fair (L s))]

theorem finite {b : ℕ} {η : ℝ} {D : offer} (hd : Mixture wire D (P.eval k))
    (hc : Enclosed k D d b η) (hb : b ≤ P.eval k) :
    ReadFilter.gap k D ≤ penalty k + (δ + η + δ) + (δ + δ) := by
  obtain ⟨T,L,U,hl,hu,hs,he⟩ := hc
  have ht : d ≤ T.card := by
    obtain ⟨A,ha,ha',_⟩ := hl
    exact ha'.trans (Finset.card_le_card ha)
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (interval k P hp hδ hl hu hb he))
    (OmissionTests.baseline k P hp hδ ht hd))
  rw [← Finset.expect_const Finset.univ_nonempty (penalty k) (ι := Ks),
    ← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  refine (abs_sub_le _ (adj D s (body k T s)) _).trans (add_le_add ?_ le_rfl)
  exact (abs_sub_le _ (adj D s (body k T s + high T s)) _).trans
    (add_le_add (erase_lower k D T s) (price k (hs s) _))

end

/-! ## Full stored observations with an efficient interval around the shifted score -/

section

theorem uniform (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P B : Polynomial ℕ) {η : ℕ → ℝ} (hη : negligible (fun i ↦ ENNReal.ofReal (η i))) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D : ViewObserver i, Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        Enclosed i D (dims (atRoot i)) (B.eval i) (η i) → ReadFilter.gap i D ≤ ε i := by
  obtain ⟨δ,hδ,hp⟩ := NativeScale.pricing dims hd hl (queryPoly (P+B)) 1
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add NativeHints.penalty_small
    (negligible_ofReal_add (negligible_ofReal_add hδ hη) hδ)) (negligible_ofReal_add hδ hδ),?_⟩
  filter_upwards [hp] with i hp'
  intro D hD he
  rw [Polynomial.eval_one] at hp'
  refine finite i (P+B) hp'.2 hp'.1 (ReadGates.increase i hD ?_) he ?_ <;>
    rw [Polynomial.eval_add] <;> omega

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P B : Polynomial ℕ) {η : ℕ → ℝ} (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, Enclosed i (D i) (dims (atRoot i)) (B.eval i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,he,hε⟩ := uniform dims hd hl P B hη
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hε,hc] with i hi hi'
  exact ENNReal.ofReal_le_ofReal ((ReadFilter.advantage_le i _).trans (hi _ (hD i) hi'))

end

end FormalProof4FHE.LWE.GSWOneCircular.ShiftBounds
