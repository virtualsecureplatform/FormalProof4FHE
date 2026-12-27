import FormalProof4FHE.LWE.GSWOneCircularStableChangesMixtures

/-! # Comparing a full stored key for a family of usable blocks -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StableKey
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open NativeHints (response body upperPart record observeBody)
open NativeFixedBody (uniform)
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

open FieldBlocks (Design allowance)
open FreshBlockMean (shift move)
open PairCertificates (Admits Reads)
open FieldBlocks (edges)
open PairPacking (Packing)
open SummaryPairs (reaction)

open PackedBlocks (free away chunk Determines Randomized)
open FreshBlockMean (coeff)

open StableChanges (Records fee)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "χ" => fresh k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

local notation "Table" => Fin (dimension k) × Fin (dimension k) → ZMod (modulus k)

local notation "realKey" => GSWOneCircular.real (native k) N pub χ
local notation "zeroKey" => GSWOneCircular.zero (native k) N pub χ

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

local notation "ViewK" => StoredParity.Circuit.View k

variable {I : Type} [Fintype I] [Nonempty I] (H : I → Finset (Fin (dimension k)))

def Covered (q B δ : ℝ) := ∀ x : ViewK, StableChanges.Mixture (move k H) q B δ (reaction k F x)

variable {q B δ ε R : ℝ}

theorem average (h : Covered k F H q B δ) (hR : 0 < R) (hr : 2*q*R < 1) (t : ℕ)
    (μ : ProbComp ViewK) :
    Bound (move k H) t (fee q B δ R t) (fun v ↦ score μ (F v)) := by
  have he (v : Y) : score μ (F v) = expectation μ (fun x ↦ reaction k F x v) :=
    PartialSearch.event _ _
  simp only [he]
  exact LocalChanges.fixed _ μ fun x ↦ StableChanges.power _ hR hr (h x) t

theorem mixture (he : ∀ i v, |RareShift.step (shift k (H i)) (gap k F) v| ≤ ε)
    (v : Y) : |RareShift.step (move k H) (gap k F) v| ≤ ε := by
  unfold RareShift.step move
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun i _ ↦ he i v)

theorem estimate (h : Covered k F H q B δ)
    (he : ∀ i v, |RareShift.step (shift k (H i)) (gap k F) v| ≤ ε)
    (hR : 0 < R) (hr : 2*q*R < 1) (t : ℕ) :
    adv (F 0) ≤ (2^t-1)*ε + (fee q B δ R t + fee q B δ R t) :=
  LocalChanges.estimate _ (SummaryPairs.subtract _
    (average k F H h hR hr t realKey) (average k F H h hR hr t zeroKey)) (mixture k F H he) 0

def Access {J V : Type} [Fintype J] (E : Y → Y → Prop) (a : Y → J → V)
    (S : J → Set (I × Table)) (q : ℝ) :=
  ∀ x : ViewK, ∃ U : Y → Finset J, Records E a (reaction k F x) U ∧
    ∀ v, reaction k F x v ≠ 0 → RareShift.chance (StableChanges.hit S (U v)) ≤ q

omit [Nonempty I] in
theorem covered {J V : Type} [Fintype J] {E : Y → Y → Prop} {a : Y → J → V}
    {S : J → Set (I × Table)} (hd : Admits E a S (move k H)) (hq : 0 ≤ q)
    (h : Access k F (I := I) E a S q) : Covered k F H q 1 0 := by
  intro x
  obtain ⟨U,hu,hv⟩ := h x
  exact StableChanges.exact_sum _ (StableChanges.budget _ _ _ _ hd hu hq hv (SummaryPairs.unit k F x))

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Prog" k:arg => Correction.Affine.Body k → ViewObserver k
local notation "Build" i:arg F:arg p:arg => Mixture (StoredParity.Circuit.wires i) F p

local notation "Sets" i:arg => Finset (Fin (dimension i))

def Extends (i d p m : ℕ) (D : ViewObserver i) (F : Prog i) {I : Type} (H : I → Sets i) :=
  F 0 = D ∧ (∀ v, Build i (F v) p) ∧
    ∀ j, d ≤ (H j).card ∧ LabelledBlock.Short i F (H j) m

def Uses (i d p m : ℕ) (D : ViewObserver i) (q B δ : ℝ) :=
  ∃ (F : Prog i) (I : Type) (_ : Fintype I) (_ : Nonempty I) (H : I → Sets i),
    Extends i d p m D F H ∧ Covered i F H q B δ

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J B : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    {q : ℝ} (hq : q < 1/2) {δ : ℕ → ℝ} (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (hf : ∀ᶠ i in atTop, Uses i (d (atRoot i)) (P.eval i) (J.eval i) (D i) q ↑(B.eval i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨ε,he,ht⟩ := LabelledBlock.bounds d hd hl P J
  refine StableChanges.negligible_bound hq B he hδ (fun _ ↦ abs_nonneg _) ?_
  filter_upwards [ht,hf] with i hi hu
  obtain ⟨F,I,hI,hne,H,⟨h0,hg,hs⟩,hc⟩ := hu
  rw [← h0]
  intro R hR hr t
  refine estimate i F H hc ?_ hR hr t
  intro j v
  rw [← LabelledBlock.pooled]
  exact hi _ (NativeTag.onMasks i _ (LabelledBlock.gates i F _ hg v))
    _ (hs j).1 (LabelledBlock.few i F _ (hs j).2 v)

theorem exact_security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) (D : ∀ i, ViewObserver i) {q : ℝ} (hq : q < 1/2)
    (hf : ∀ᶠ i in atTop, Uses i (d (atRoot i)) (P.eval i) (J.eval i) (D i) q 1 0) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  have hn : negligible (fun _ : ℕ ↦ ENNReal.ofReal 0) := by
    simp only [ENNReal.ofReal_zero]
    exact negligible_zero
  exact security d hd hl P J 1 D hq hn (by simpa using hf)

end

end FormalProof4FHE.LWE.GSWOneCircular.StableKey
