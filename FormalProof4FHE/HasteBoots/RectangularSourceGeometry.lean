module
public import FormalProof4FHE.HasteBoots.RectangularLookupSourceInterpretation
public import FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters
@[expose] public section

/-! Construct original-source and rectangular helper lookup layouts from their
retained descriptors. Source decoders match the reconstruction allocation;
helper packing and code-symbol widths remain independent. -/
namespace FormalProof4FHE.HasteBoots.RectangularSourceGeometry
open PaddedMixedWidthLookupOpeningFamily
noncomputable section

section Geometry
variable {F Cfg : Type} [Field F] {H : Cfg → ℕ}
  {e padding helperPadding symbols c count repetitions : ℕ}
  (p : RecordedPaddedSource.Parameters F Cfg H (e+padding))
  (h : RecordedRectangularSource.Parameters F Cfg H (e+helperPadding) symbols)
  (fits : c+(p.front+p.suffix) ≤ h.front+h.suffix)

/-- Logical source arity is exact; only helpers can need high-zero padding. -/
def geometry (sourceQueries helperQueries : ℕ) : Geometry c (p.front+p.suffix) count repetitions where
  front := fun root => match root with | .inl _ => p.front | .inr _ => h.front
  suffix := fun root => match root with | .inl _ => p.suffix | .inr _ => h.suffix
  m := fun root => match root with | .inl _ => p.degree | .inr _ => h.degree
  queries := fun root => match root with | .inl _ => sourceQueries | .inr _ => helperQueries
  extra := fun root => match root with | .inl _ => 0 | .inr _ => h.front+h.suffix-(c+(p.front+p.suffix))
  sourceArity := fun _ => Nat.zero_add _
  helperArity := fun _ => Nat.sub_add_cancel fits

def tag (sourceTag helperTag : Cfg) : Root count repetitions → Cfg
  | .inl _ => sourceTag
  | .inr _ => helperTag

def symbolWidth (sourceWidth helperWidth : ℕ) : Root count repetitions → ℕ
  | .inl _ => sourceWidth
  | .inr _ => helperWidth

def domain : (root : Root count repetitions) → Fin (2^H (tag p.tag h.tag root)) ↪ F
  | .inl _ => p.domain
  | .inr _ => h.domain

theorem capacity (sourceQueries helperQueries : ℕ) :
    ∀ root : Root count repetitions, 2^(geometry p h fits sourceQueries helperQueries).suffix root ≤
      (geometry p h fits sourceQueries helperQueries).m root * symbolWidth (e+padding) symbols root
  | .inl _ => p.capacity
  | .inr _ => h.capacity

def radius (sourceRadius helperRadius : ℕ) : Root count repetitions → ℕ
  | .inl _ => sourceRadius
  | .inr _ => helperRadius

theorem source_symbols (source : Fin count) :
    symbolWidth (repetitions := repetitions) (e+padding) symbols (.inl source) = e+padding := rfl

/-- The original lookup decoder is the same complete retained descriptor. -/
theorem square_parameters (sourceQueries helperQueries : ℕ) (source : Fin count) :
    RectangularLookupSourceInterpretation.squareParameters (d := e) (padding := padding)
      (g := geometry p h fits sourceQueries helperQueries) (tag := tag p.tag h.tag)
      (symbolWidth := symbolWidth (e+padding) symbols)
      (domain p h) (capacity p h fits sourceQueries helperQueries) (radius p.radius h.radius)
      (source_symbols (repetitions := repetitions)) source = p := rfl

/-- Original-source routing has no dependence on helper rows or private memory. -/
theorem source_tag (source : Fin count) :
    tag (repetitions := repetitions) p.tag h.tag (.inl source) = p.tag := rfl

/-- Rectangular helper code width is retained literally; it is never replaced
by the helper's packed test width. -/
theorem helper_symbols (job : Fin repetitions) :
    symbolWidth (count := count) (e+padding) symbols (.inr job) = symbols := rfl
end Geometry

section Reconstruction
open NativeRootMessage (Digest)
open scoped BigOperators
variable {q e padding helperPadding symbols c d repetitions queries : ℕ} [Fact q.Prime]
  {Cfg Input Response Memory CommitMemory RetainedMemory Result : Type} {repeats : Fin d → ℕ}
  (comparison : PackedPBSComparisonStage.Scheme Cfg Input Memory
    ((Fin (∑ i, repeats i) → Digest) × RetainedMemory) Result d)
  (p : RecordedPaddedSource.Parameters (ZMod q) Cfg comparison.heights (e+padding))
  (h : RecordedRectangularSource.Parameters (ZMod q) Cfg comparison.heights (e+helperPadding) symbols)
  (fits : c+(p.front+p.suffix) ≤ h.front+h.suffix)
  (sourceQueries helperQueries : ℕ)
  (enc : MerkleOracle.Encoding Input Digest (List (ZMod q)))
  (family : PackedPBSOriginalReferences.Family (2*d)) (inputs : PackedPBSDecompositionReferences.Inputs)
  (nodesEnough : 2*(e+padding) ≤ q) (radix : ZMod q)
  (rawLinear : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2*d+2) (e+padding) p.front p.suffix p.degree queries (comparison.heights p.tag))

/-- The first lookup's original source slots are routed to the actual
transported reconstruction family, with no descriptor-association premise. -/
theorem transported_routing (half : Bool) (memory : Memory)
    (emission : AuthenticatedLinear.Prefix (Cfg := Cfg) (height := comparison.heights p.tag)
      (Input := Input) (Digest := Digest) (CommitMemory := CommitMemory) (count := 2*d+2))
    (source : Fin (2*d+1)) :
    RectangularLookupSourceInterpretation.squareParameters (d := e) (padding := padding)
      (g := geometry p h fits sourceQueries helperQueries) (tag := tag p.tag h.tag)
      (symbolWidth := symbolWidth (e+padding) symbols)
      (domain p h) (capacity p h fits sourceQueries helperQueries) (radius p.radius h.radius)
      (source_symbols (repetitions := repetitions)) source =
    (ExecutedTransportedRectangularRadix.family comparison
      (PackedPBSFirstReconstruction.reconstruction family inputs nodesEnough radix
        (PackedPBSBlindSourceParameters.linearBase p enc rawLinear) half memory)
      p.capacity p.radius (fun _ => rfl) emission).parameters (PackedPBSComparisonReferences.linearSlot source) := by
  rw [square_parameters,PackedPBSBlindSourceParameters.transported_family_parameters]

/-- The second lookup uses the identical routing on its actual ambient owners. -/
theorem ambient_routing (half : Bool) (memory : Memory)
    (emission : AmbientLinear.Prefix comparison.heights (Input := Input) (Digest := Digest)
      (CommitMemory := CommitMemory) (count := 2*d+2)) (source : Fin (2*d+1)) :
    RectangularLookupSourceInterpretation.squareParameters (d := e) (padding := padding)
      (g := geometry p h fits sourceQueries helperQueries) (tag := tag p.tag h.tag)
      (symbolWidth := symbolWidth (e+padding) symbols)
      (domain p h) (capacity p h fits sourceQueries helperQueries) (radius p.radius h.radius)
      (source_symbols (repetitions := repetitions)) source =
    (ExecutedAmbientRectangularRadix.family comparison
      (PackedPBSFirstReconstruction.reconstruction family inputs nodesEnough radix
        (PackedPBSBlindSourceParameters.linearBase p enc rawLinear) half memory)
      p.capacity p.radius (fun _ => rfl) emission).parameters (PackedPBSComparisonReferences.linearSlot source) := by
  rw [square_parameters,PackedPBSBlindSourceParameters.ambient_family_parameters]
end Reconstruction

end
end FormalProof4FHE.HasteBoots.RectangularSourceGeometry
