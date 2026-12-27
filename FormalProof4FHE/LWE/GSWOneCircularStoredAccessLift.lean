import FormalProof4FHE.LWE.GSWOneCircularStableKeyBlocks

/-! # Gate bound for translating the stored response -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredAccess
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

open IntervalCover.Circuit.Gates.Decode (unpack)
open StableKey (Covered Extends)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

local notation "out" => PairBalance.test k

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

local notation "ViewK" => StoredParity.Circuit.View k

variable {I : Type} [Fintype I] [Nonempty I] (H : I → Finset (Fin (dimension k)))

local notation "readViewK" => unpack (native k) (publicSamples k) (n := N)
variable (D : ViewObserver k)

def translated (v : Y) : O := NativeShift.shifted k D (0,v)

theorem gates (P : Polynomial ℕ) (h : Mixture wire D (P.eval k)) (v : Y) :
    Mixture wire (translated k D v) ((queryPoly P).eval k) :=
  NativeShift.shifted_gates k P D h _

theorem shifted (x : ViewK) (v : Y) :
    reaction k (translated k D) x v = out D ((readViewK x).1,(readViewK x).2+v) := by
  change out D ((readViewK x).1+0,(readViewK x).2+v) = _
  rw [add_zero]

theorem response_eq (A : Mask) (b v : Y) :
    response k (translated k D v) A b = response k D A (b+v) := by
  simpa only [unpack,readView_storeTranscript] using! shifted k D (save (A,b)) v

theorem score_eq : adv (translated k D 0) = adv D := by
  rw [StoredDifferences.original,StoredDifferences.original]
  simp only [StoredDifferences.profile,IntervalDepth.response_eq,response_eq,add_zero]

theorem summary : LabelledBlock.Summary k (translated k D) 1 := by
  refine ⟨Unit,inferInstance,le_of_eq Fintype.card_unit,fun _ ↦ (),?_⟩
  intro x y _ _ v w h A
  rw [response_eq,response_eq,h]

omit [Fintype I] [Nonempty I] in
theorem extends_of_size (P : Polynomial ℕ) (h : Mixture wire D (P.eval k))
    {m : ℕ} (hm : ∀ j, m ≤ (H j).card) :
    Extends k m ((queryPoly P).eval k) 1 (translated k D 0) (translated k D) H :=
  ⟨rfl,gates k D P h,fun j ↦ ⟨hm j,LabelledBlock.short k _ _ (summary k D)⟩⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredAccess
