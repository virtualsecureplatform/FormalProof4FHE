import FormalProof4FHE.LWE.GSWOneCircularPackedSecurityLabels

/-! # Access to every block label and selected whole blocks -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PackedSecurity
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

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Prog" k:arg => Correction.Affine.Body k → ViewObserver k
local notation "Build" i:arg F:arg p:arg => Mixture (StoredParity.Circuit.wires i) F p

def Uses (d : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ P J : Polynomial ℕ, ∀ᶠ i in atTop, ∃ (F : Prog i) (B : Design (dimension i) (d (atRoot i)) (band i)),
    F 0 = D i ∧ (∀ v, Build i (F v) (P.eval i)) ∧
    (∀ j, LabelledBlock.Short i F (B.blocks j) (J.eval i)) ∧ Randomized i F B.blocks

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (D : ∀ i, ViewObserver i) (h : Uses d D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨P,J,h⟩ := h
  obtain ⟨ε,he,ht⟩ := LabelledBlock.bounds d hd hl P J
  have hb := PairCertificates.tail_small
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (PairMass.penalty he) (negligible_ofReal_add hb hb))
  filter_upwards [h,ht] with i hi hu
  obtain ⟨F,B,h0,hg,hs,hr⟩ := hi
  have : 0 < 2 * band i := by unfold band; positivity
  let : NeZero B.size := ⟨(this.trans_le B.plenty).ne'⟩
  rw [← h0]
  apply ENNReal.ofReal_le_ofReal
  apply PackedBlocks.estimate i F B.blocks B.packed hr
  intro j v
  rw [← LabelledBlock.pooled]
  exact hu _ (NativeTag.onMasks i _ (LabelledBlock.gates i F _ hg v))
    _ (B.packed.1 j).ge (LabelledBlock.few i F _ (hs j) v)

def ReadsBlocks (D : ∀ i, ViewObserver i) :=
  ∃ P J : Polynomial ℕ, ∀ᶠ i in atTop, ∃ (F : Prog i) (B : FieldBlocks.Native i),
    F 0 = D i ∧ (∀ v, Build i (F v) (P.eval i)) ∧
    Summaries i F B.blocks (J.eval i) ∧ Determines i F B.blocks

theorem uses (D : ∀ i, ViewObserver i) (h : ReadsBlocks D) : Uses twoWidths D := by
  obtain ⟨P,J,h⟩ := h
  refine ⟨P,J,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨F,B,h0,hg,hs,hr⟩ := hi
  exact ⟨F,B,h0,hg,short i F _ B.packed hs,
    PackedBlocks.randomized i F _ (PackedBlocks.certified i F _ hr)⟩

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ D : ∀ i, ViewObserver i, ReadsBlocks D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,fun D h ↦ security twoWidths twoWidths_fits hl D (uses D h)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PackedSecurity
