module
public import FormalProof4FHE.HasteBoots.RectangularPBSComparisonStage
public import FormalProof4FHE.HasteBoots.RectangularSourceGeometry
public import FormalProof4FHE.HasteBoots.RadixComparisonParameters
@[expose] public section

/-! The native digit comparator uses the same retained original-source decoder
as reconstruction. Public slots, tables and active ranges are fixed before the
private request sampler; adaptive helper and opening callbacks remain explicit. -/
namespace FormalProof4FHE.HasteBoots.BlindSourceComparisonStage
open OracleSpec OracleComp
open NativeRootMessage (Digest)
open scoped BigOperators
open PaddedMixedWidthLookupOpeningFamily MixedWidthSharedLookupPCSAlgebra
open InteractiveAuthenticatedOpening RectangularVariableWidthOpening
noncomputable section

/-- Fix the original-source registration before any adaptive helper work. -/
def fixed_sources {Cfg Input Memory Helper Result : Type} {digits : ℕ} (tag : Cfg)
    (raw : PackedPBSComparisonStage.Scheme Cfg Input Memory Helper Result digits) :=
  {raw with sourceTag := fun _ => tag}

theorem fixed_source_tag {Cfg Input Memory Helper Result : Type} {digits : ℕ} (tag : Cfg)
    (raw : PackedPBSComparisonStage.Scheme Cfg Input Memory Helper Result digits) (source : Fin (2*digits+1)) :
    (fixed_sources tag raw).sourceTag source = tag := rfl

/-- Fixing registration preserves all helper and continuation computations. -/
theorem fixed_callbacks {Cfg Input Memory Helper Result : Type} {digits : ℕ} (tag : Cfg)
    (raw : PackedPBSComparisonStage.Scheme Cfg Input Memory Helper Result digits) :
    (fixed_sources tag raw).helperRequests = raw.helperRequests ∧
      (fixed_sources tag raw).helperCommit = raw.helperCommit ∧
      (fixed_sources tag raw).next = raw.next := ⟨rfl,rfl,rfl⟩

variable {q e padding helperPadding symbols c digits radix sourceQueries helperQueries : ℕ} [Fact q.Prime]
  {K Message Memory Cfg Input Response HelperMemory : Type}
  [Field K] [Algebra (ZMod q) K]
  {H : Cfg → ℕ} {repetitions : Fin digits → ℕ} {mode : Mode}
  (p : RecordedPaddedSource.Parameters (ZMod q) Cfg H (e+padding))
  (h : RecordedRectangularSource.Parameters (ZMod q) Cfg H (e+helperPadding) symbols)
  (fits : c+(p.front+p.suffix) ≤ h.front+h.suffix)

/-- The source decoder used by this actual comparison is the original
allocation's complete descriptor, independently of helper geometry or memory. -/
theorem source_parameters (source : Fin (2*digits+1)) :
    RectangularLookupSourceInterpretation.squareParameters (d := e) (padding := padding)
      (g := (RectangularSourceGeometry.geometry (count := 2*digits+1) (repetitions := ∑ i, repetitions i) p h fits sourceQueries helperQueries)) (tag := (RectangularSourceGeometry.tag (count := 2*digits+1) (repetitions := ∑ i, repetitions i) p.tag h.tag)) (symbolWidth := (RectangularSourceGeometry.symbolWidth (count := 2*digits+1) (repetitions := ∑ i, repetitions i) (e+padding) symbols))
      (RectangularSourceGeometry.domain p h)
      (RectangularSourceGeometry.capacity p h fits sourceQueries helperQueries)
      (RectangularSourceGeometry.radius p.radius h.radius)
      (RectangularSourceGeometry.source_symbols (repetitions := ∑ i, repetitions i)) source = p := rfl

variable [DecidableEq Digest] [Fintype K] [DecidableEq K] [SampleableType K]
  [SampleableType (Fin 1 → K)] [SampleableType (Fin (c+(p.front+p.suffix)) → K)]
  [∀ root, SampleableType (TestMatrix (ZMod q) (2^(layout (RectangularSourceGeometry.geometry (count := 2*digits+1) (repetitions := ∑ i, repetitions i) p h fits sourceQueries helperQueries) root).front) (packedWidth (e+padding) (e+helperPadding) root))]
  [∀ root, SampleableType (Fin (layout (RectangularSourceGeometry.geometry (count := 2*digits+1) (repetitions := ∑ i, repetitions i) p h fits sourceQueries helperQueries) root).queries → Fin (2^H ((RectangularSourceGeometry.tag (count := 2*digits+1) (repetitions := ∑ i, repetitions i) p.tag h.tag) root)))]

variable (enc : MerkleOracle.Encoding Input Digest (List (ZMod q)))
  (raw : RectangularRequestLookup.Parameters (ZMod q) K Message Memory Cfg Input Digest Memory HelperMemory
    e padding c (p.front+p.suffix) (2*digits+1) digits (fun _ => 3) (fun _ => radix*2) repetitions mode)
  (characteristic : ℕ) [CharP K characteristic] (small : 2*1 ≤ characteristic)
  (fallback : Packet (ZMod q) K (e+padding) (2*digits+1) (c+(p.front+p.suffix)) (∑ i, repetitions i))
  (behavior : RectangularStagedSharedLookup.Emission (2*digits+1) (∑ i, repetitions i) Digest Memory
      (RequestLookupPairMiddle.Memory K HelperMemory repetitions) →
    RectangularSharedLookupPCS.Selection (ZMod q) K Memory (e+padding) (2*digits+1) (∑ i, repetitions i) (c+(p.front+p.suffix)) →
    (root : Root (2*digits+1) (∑ i, repetitions i)) →
      Protocol (ZMod q) Input Digest Cfg Response Memory (packedWidth (e+padding) (e+helperPadding)) (RectangularSourceGeometry.symbolWidth (count := 2*digits+1) (repetitions := ∑ i, repetitions i) (e+padding) symbols) H (RectangularSourceGeometry.tag (count := 2*digits+1) (repetitions := ∑ i, repetitions i) p.tag h.tag) (layout (RectangularSourceGeometry.geometry (count := 2*digits+1) (repetitions := ∑ i, repetitions i) p h fits sourceQueries helperQueries)) root)
  (pairEnough : ∀ _ : Fin digits, radix*2+1 < Fintype.card K)
  (build : RectangularStagedSharedLookup.SourceEmission (2*digits+1) Digest Memory → RequestLookupPairs.Vector K repetitions →
    OracleComp (SharedSequence.Shared Cfg Input Digest) (RectangularStagedSharedLookup.HelperEmission (∑ i, repetitions i) Digest HelperMemory))

/-- The literal private-pair comparison, with retained source/helper layouts
and trusted native digit/borrow data installed in the request parameters. -/
def scheme :=
  RectangularPBSComparisonStage.scheme (helperPadding := helperPadding) (g := (RectangularSourceGeometry.geometry (count := 2*digits+1) (repetitions := ∑ i, repetitions i) p h fits sourceQueries helperQueries)) (heights := H)
    (tag := (RectangularSourceGeometry.tag (count := 2*digits+1) (repetitions := ∑ i, repetitions i) p.tag h.tag)) (symbolWidth := (RectangularSourceGeometry.symbolWidth (count := 2*digits+1) (repetitions := ∑ i, repetitions i) (e+padding) symbols)) enc (RadixComparisonParameters.configure raw) characteristic small
    (RectangularSourceGeometry.domain p h) fallback behavior pairEnough build

theorem heights : (scheme p h fits enc raw characteristic small fallback behavior pairEnough build).heights = H := rfl

/-- Source tags are fixed by the same retained descriptor as reconstruction. -/
theorem source_tag (source : Fin (2*digits+1)) :
    (scheme p h fits enc raw characteristic small fallback behavior pairEnough build).sourceTag source = p.tag := rfl

/-- The native comparison already registers precisely the fixed source tag. -/
theorem fixed_scheme :
    fixed_sources p.tag (scheme p h fits enc raw characteristic small fallback behavior pairEnough build) =
      scheme p h fits enc raw characteristic small fallback behavior pairEnough build := rfl

end
end FormalProof4FHE.HasteBoots.BlindSourceComparisonStage
