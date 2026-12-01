module
public import FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters
public import FormalProof4FHE.HasteBoots.PackedPBSDecompositionAccumulatorInputs
public import FormalProof4FHE.HasteBoots.PackedPBSDifferenceDigitNTT
public import FormalProof4FHE.HasteBoots.PackedPBSResultAccumulatorSource
@[expose] public section

/-! Retained source metadata at the actually selected native reconstruction
and accumulator memories. All owners and selected NTT entries come from one
supported execution; descriptor association is derived from the factories. -/
namespace FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations
open OracleSpec OracleComp
open NativeRootMessage (Digest)
open scoped BigOperators
noncomputable section
attribute [local irreducible] MonadAttach.support
variable {q cells lanes rows d c r k n queries accQueries : ℕ} [Fact q.Prime]
  {Input Cfg Response Memory CommitMemory FirstMessage Message AccResponse : Type}
  {FirstRetained Selection FirstRoot Data SecondRetained SecondSelection SecondRoot SecondData : Type}
  {firstRepetitions secondRepetitions : Fin d → ℕ}
  [DecidableEq Input] [DecidableEq Digest] [SampleableType Digest]
  (first : PackedPBSComparisonStage.Scheme Cfg Input Memory ((Fin (∑ i, firstRepetitions i) → Digest) × FirstRetained)
    (Selection × ShortCircuitSequence.Outcome FirstRoot Data Memory) d)
  (second : PackedPBSComparisonStage.Scheme Cfg Input Memory ((Fin (∑ i, secondRepetitions i) → Digest) × SecondRetained)
    (SecondSelection × ShortCircuitSequence.Outcome SecondRoot SecondData Memory) d)
  (p : RecordedPaddedSource.Parameters (ZMod q) Cfg first.heights (2^lanes))
  [SampleableType (Fin k → Fin r → ZMod q)] [SampleableType (Fin (2^lanes) → ZMod q)]
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^p.front) (2^lanes))]
  [SampleableType (Fin queries → Fin (2^first.heights p.tag))]
  [SampleableType (Fin accQueries → Fin (2^first.heights p.tag))]
  [SampleableType (PackedZeroReduction.Points (ZMod q) n (2^lanes))]
  [SampleableType (Fin (2^lanes) → Fin (2^lanes) → ZMod q)]
  (enc : MerkleOracle.Encoding Input Digest (List (ZMod q)))
  (length : 2^c*(2^lanes) = 2^(cells+lanes)) (psi : ZMod q)
  (primitive : IsPrimitiveRoot psi (2^((cells+lanes)+1)))
  (family : PackedPBSOriginalReferences.Family (2*d)) (inputs : PackedPBSDecompositionReferences.Inputs)
  (rawNTT : Fin (2*d+1) → Memory → AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2^lanes) c r k p.front p.suffix p.degree queries (first.heights p.tag))
  (rawHadamard : AuthenticatedZeroCheck.Scheme (ZMod q) (PBSHadamard.Factor (2*d)) (PBSHadamard.Term (2*d))
    FirstMessage Message Input Digest Cfg Response Memory CommitMemory
    (2^lanes) n p.front p.suffix p.degree queries (first.heights p.tag))
  (nodesEnough : 2*(2^lanes) ≤ q) (radix : ℕ)
  (rawFirst rawSecond : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2*d+2) (2^lanes) p.front p.suffix p.degree queries (first.heights p.tag))
  (dummy : Digest) (accumulators : Fin 4 → NativeGoldParameterStore.Reference)
  (traceRounds : PackedAccumulatorTrace.Rounds rows)
  (publicInitial claimed : NativeBlindRotation.Cipher q (2^(cells+lanes)))
  (rawAccumulator : Memory → AmbientAccumulator.Scheme (ZMod q) Input Digest Cfg AccResponse Memory Memory
    (2^lanes) cells rows p.front p.suffix p.degree accQueries (first.heights p.tag))
  (initial : CheckpointExecution.State (Input := Input) (Digest := Digest) (RecordedSourceCoherence.Shape Cfg (first.heights p.tag)))
  (before : PackedPBSAccumulator.BeforeAccumulator (q := q) (Input := Input) (Cfg := Cfg) (Response := Response)
    (Memory := Memory) (CommitMemory := CommitMemory) (b := 2^lanes) (c := c) (r := r) (k := k) (n := n)
    (front := p.front) (suffix := p.suffix) (queries := queries) (height := first.heights p.tag) first second)
  (outcome : PackedPBSAccumulator.AccumulatorOutcome (q := q) (Input := Input) (Cfg := Cfg)
    (Memory := Memory) (AccResponse := AccResponse) (accB := 2^lanes) (accC := cells) (accR := rows)
    (accFront := p.front) (accQueries := accQueries) (accHeight := first.heights p.tag) first.heights)
  (supported : (before,some outcome) ∈ support (PackedPBSAccumulator.witness length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial))

/-- The runtime-selected reconstruction retains the trusted encoding. -/
theorem first_encoding  :
    (PackedPBSDecompositionAccumulatorInputs.firstLinearScheme length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported).encoding = enc := rfl

/-- The actually selected private memory cannot change the source height. -/
theorem first_geometry (factor : Fin (2*d+2)) :
    first.heights ((PackedPBSDecompositionAccumulatorInputs.firstLinearScheme length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported).tag factor) = first.heights p.tag := rfl

/-- Every original reconstruction owner uses the retained descriptor. -/
theorem first_parameters (factor : Fin (2*d+2)) :
    (PackedPBSDecompositionAccumulatorInputs.firstFamily length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported p.capacity p.radius (fun _ => rfl)).parameters factor = p := AmbientSourceGeometry.parameters p

/-- The actual accumulator input and reconstruction input have one decoder. -/
theorem first_input_associated  :
    ExecutedAccumulatorInputs.parameters first.heights (PackedPBSDecompositionAccumulatorInputs.accumulatorScheme length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported) p.capacity p.radius (fun _ => rfl) (PackedPBSAccumulatorReferences.inputSlot false) =
      (PackedPBSDecompositionAccumulatorInputs.firstFamily length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported p.capacity p.radius (fun _ => rfl)).parameters DecompositionLinear.input := rfl

/-- The digit entry selected from the actual original NTT loop has the reconstruction decoder. -/
theorem first_digit_associated (level : Fin d) :
    TransportedOriginalNTTSource.parameters (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (PackedPBSDifferenceDigitNTT.digitEntry length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported false level) first.heights p.capacity p.radius (fun _ => rfl) false =
      (PackedPBSDecompositionAccumulatorInputs.firstFamily length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported p.capacity p.radius (fun _ => rfl)).parameters (DecompositionLinear.digit level) := rfl

/-- The runtime-selected reconstruction retains the trusted encoding. -/
theorem second_encoding  :
    (PackedPBSDecompositionAccumulatorInputs.secondLinearScheme length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported).encoding = enc := rfl

/-- The actually selected private memory cannot change the source height. -/
theorem second_geometry (factor : Fin (2*d+2)) :
    first.heights ((PackedPBSDecompositionAccumulatorInputs.secondLinearScheme length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported).tag factor) = first.heights p.tag := rfl

/-- Every original reconstruction owner uses the retained descriptor. -/
theorem second_parameters (factor : Fin (2*d+2)) :
    (PackedPBSDecompositionAccumulatorInputs.secondFamily length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported p.capacity p.radius (fun _ => rfl)).parameters factor = p := AmbientSourceGeometry.parameters p

/-- The actual accumulator input and reconstruction input have one decoder. -/
theorem second_input_associated  :
    ExecutedAccumulatorInputs.parameters first.heights (PackedPBSDecompositionAccumulatorInputs.accumulatorScheme length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported) p.capacity p.radius (fun _ => rfl) (PackedPBSAccumulatorReferences.inputSlot true) =
      (PackedPBSDecompositionAccumulatorInputs.secondFamily length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported p.capacity p.radius (fun _ => rfl)).parameters DecompositionLinear.input := rfl

/-- The digit entry selected from the actual original NTT loop has the reconstruction decoder. -/
theorem second_digit_associated (level : Fin d) :
    TransportedOriginalNTTSource.parameters (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (PackedPBSDifferenceDigitNTT.digitEntry length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported true level) first.heights p.capacity p.radius (fun _ => rfl) false =
      (PackedPBSDecompositionAccumulatorInputs.secondFamily length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported p.capacity p.radius (fun _ => rfl)).parameters (DecompositionLinear.digit level) := rfl

/-- The borrowed-root accumulator keeps the retained source height. -/
theorem accumulator_geometry (factor : Fin 7) :
    first.heights ((PackedPBSDecompositionAccumulatorInputs.accumulatorScheme length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported).tag factor) = first.heights p.tag := rfl

/-- All actual accumulator slots retain the complete original-source decoder. -/
theorem accumulator_parameters (factor : Fin 7) :
    ExecutedAccumulatorInputs.parameters first.heights (PackedPBSDecompositionAccumulatorInputs.accumulatorScheme length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported) p.capacity p.radius (fun _ => rfl) factor = p := AmbientSourceGeometry.parameters p

/-- The selected original result coefficient and actual external-product slot share one decoder. -/
theorem result_associated  :
    TransportedOriginalNTTSource.parameters (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (PackedPBSResultAccumulatorSource.resultEntry length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported) first.heights p.capacity p.radius (fun _ => rfl) false =
      PackedPBSResultAccumulatorSource.externalParameters length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) initial before outcome supported p.capacity p.radius (fun _ => rfl) := rfl

end
end FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations
