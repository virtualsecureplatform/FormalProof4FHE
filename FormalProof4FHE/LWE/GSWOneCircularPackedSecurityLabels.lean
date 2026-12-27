import FormalProof4FHE.LWE.GSWOneCircularPackedBlocksComparison

/-! # One label per block of GSW pairs -/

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

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable {s m : ℕ} (H : Fin s → Finset (Fin (dimension k)))

/-- There is one label per block. The label may depend on all free data
and changes only when its own block changes. The observer sees the
entire vector of labels together with the mask and a translated copy. -/
def Summaries (r : ℕ) :=
  ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ r ∧
    ∃ K : Y → Fin s → L,
      (∀ x y, free k H x y → ∀ i, chunk k H x i = chunk k H y i → K x i = K y i) ∧
      ∀ x y, free k H x y → K x = K y →
        ∀ v w, x + v = y + w → ∀ A, response k (F v) A x = response k (F w) A y

theorem aligned (b : Y) (i : Fin s) (x y : Ks) :
    free k H (b+upperPart k (H i) x) (b+upperPart k (H i) y) := by
  refine ⟨LabelledBlock.aligned k _ b x y,?_⟩
  intro p hp
  rw [FreshBlockMean.upper, FreshBlockMean.upper,
    PackedBlocks.off k H b i _ p hp,PackedBlocks.off k H b i _ p hp]

theorem equal (hp : Packing H m) {L : Type} {K : Y → Fin s → L}
    (hk : ∀ x y, free k H x y → ∀ i, chunk k H x i = chunk k H y i → K x i = K y i)
    (b : Y) (i : Fin s) (x y : Ks)
    (hi : K (b+upperPart k (H i) x) i = K (b+upperPart k (H i) y) i) :
    K (b+upperPart k (H i) x) = K (b+upperPart k (H i) y) := by
  funext j
  by_cases h : i = j
  · subst j
    exact hi
  apply hk _ _ (aligned k H b i x y)
  rw [FreshBlockMean.upper,FreshBlockMean.upper,
    PackedBlocks.constant_elsewhere k H hp b j i h,
    PackedBlocks.constant_elsewhere k H hp b j i h]

theorem short (hp : Packing H m) {r : ℕ} (h : Summaries k F H r) (i : Fin s) :
    LabelledBlock.Short k F (H i) r := by
  obtain ⟨L,hL,hc,K,hk,he⟩ := h
  intro b
  refine ⟨L,hL,hc,fun x ↦ K (b+upperPart k (H i) x) i,?_⟩
  intro x y _ hx v
  have hw := he _ _ (aligned k H b i x y) (equal k H hp hk b i x y hx)
    v (v+(upperPart k (H i) x-upperPart k (H i) y)) (by abel)
  funext A
  simp only [centered,NativeFixedBody.uniform,hw]

end

end FormalProof4FHE.LWE.GSWOneCircular.PackedSecurity
