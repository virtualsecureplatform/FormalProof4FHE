module
public import FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters
public import FormalProof4FHE.HasteBoots.PackedPBSDecompositionAccumulatorInputs
public import FormalProof4FHE.HasteBoots.PackedPBSDifferenceDigitNTT
public import FormalProof4FHE.HasteBoots.PackedPBSAccumulatorRotationCoverage
@[expose] public section

/-! Decoder associations at the actual supported monomial product prefix.
The selected NTT children and accumulator are recovered from that execution;
all coefficient/evaluation associations follow from retained source factories. -/
namespace FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations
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

variable {MonoResponse MonoCommitMemory ZeroResponse ZeroCommitMemory : Type}
  {monoK monoQueries zeroQueries : ℕ}
  [SampleableType (Fin monoK → Fin (rows+1) → ZMod q)]
  [SampleableType (Fin monoQueries → Fin (2^first.heights p.tag))]
  [SampleableType (Fin zeroQueries → Fin (2^first.heights p.tag))]
  [SampleableType (PackedZeroReduction.Points (ZMod q) (cells+rows) (2^lanes))]
  (evaluations : PackedPBSMonomialReferences.Evaluations)
  (rawMonomial : Bool → Memory → AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg MonoResponse Memory MonoCommitMemory
    (2^lanes) cells (rows+1) monoK p.front p.suffix p.degree monoQueries (first.heights p.tag))
  (firstSmall : (2*(2^lanes)-1)*2+1 ≤ q) (roundSmall : (2*(2^lanes)-1)*3+1 ≤ q)
  (zeroNodesEnough : 2*(2^lanes) ≤ (2*(2^lanes)-1)*2+1)
  (rotations : Fin traceRounds.count → Fin (2*(2^(cells+lanes))))
  (rawProduct : Memory → AuthenticatedPublicZeroCheck.Scheme (ZMod q) Bool Unit Bool
    (Fin (2^lanes) → Fin ((2*(2^lanes)-1)*2+1) → ZMod q) (Fin ((2*(2^lanes)-1)*3+1) → ZMod q)
    Input Digest Cfg ZeroResponse Memory ZeroCommitMemory (2^lanes) (cells+rows)
    p.front p.suffix p.degree zeroQueries (first.heights p.tag))
  (before : PackedPBSMonomialNTT.AfterAccumulator (q := q) (Input := Input) (Cfg := Cfg) (Response := Response)
    (Memory := Memory) (CommitMemory := CommitMemory) (b := 2^lanes) (c := c) (r := r) (k := k) (n := n) (d := d)
    (front := p.front) (suffix := p.suffix) (queries := queries) (height := first.heights p.tag) (AccResponse := AccResponse)
    (accB := 2^lanes) (accC := cells) (accR := rows) (accFront := p.front) (accQueries := accQueries) (accHeight := first.heights p.tag)
    first second)
  (ntts : PackedPBSMonomialNTT.MonomialOutcome (q := q) (Input := Input) (Cfg := Cfg)
    (Memory := Memory) (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (monoB := 2^lanes)
    (monoC := cells) (monoR := rows+1) (monoK := monoK) (monoFront := p.front) (monoQueries := monoQueries)
    (monoHeight := first.heights p.tag) first.heights)
  (product : PackedPBSMonomialProduct.ProductOutcome (q := q) (Input := Input) (Cfg := Cfg) (Memory := Memory)
    (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (lanes := lanes) (cells := cells) (rows := rows)
    (zeroFront := p.front) (zeroQueries := zeroQueries) (zeroHeight := first.heights p.tag) first.heights)
  (supported : ((before,some ntts),some product) ∈ support (PackedPBSMonomialProduct.witness length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) (Nat.pow_add 2 cells lanes).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) initial))

/-- The actual coefficient reader recovers the retained original-source descriptor. -/
theorem coefficient_parameters (side : Bool) :
    PackedPBSAccumulatorRotationCoverage.coefficientParameters length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) initial before ntts firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) product supported p.capacity (fun _ => p.radius) (fun _ _ => rfl) side = p := AmbientSourceGeometry.parameters p

/-- The actual accumulator reader recovers the retained original-source descriptor. -/
theorem accumulator_parameters (side : Bool) :
    PackedPBSAccumulatorRotationCoverage.accumulatorParameters length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) initial before ntts firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) product supported p.capacity p.radius (fun _ => rfl) side = p := AmbientSourceGeometry.parameters p

/-- The actual evaluation reader recovers the retained original-source descriptor. -/
theorem evaluation_parameters (side : Bool) :
    PackedPBSAccumulatorRotationCoverage.evaluationParameters length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) initial before ntts firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) product supported p.capacity (fun _ => p.radius) (fun _ _ => rfl) side = p := AmbientSourceGeometry.parameters p

omit [DecidableEq Input] [DecidableEq Digest] [SampleableType Digest]
  [SampleableType (Fin (2^lanes) → ZMod q)]
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^p.front) (2^lanes))]
  [SampleableType (Fin (2^lanes) → Fin (2^lanes) → ZMod q)]
  [SampleableType (Fin monoK → Fin (rows+1) → ZMod q)]
  [SampleableType (Fin monoQueries → Fin (2^first.heights p.tag))]
  [SampleableType (Fin zeroQueries → Fin (2^first.heights p.tag))]
  [SampleableType (PackedZeroReduction.Points (ZMod q) (cells+rows) (2^lanes))] in
/-- The actual product reader recovers the retained original-source descriptor. -/
theorem product_parameters (side : Bool) :
    PackedPBSAccumulatorRotationCoverage.productParameters (zeroBase := (PackedPBSBlindSourceParameters.productBase p enc rawProduct)) (first := first) (ntts := ntts) p.capacity p.radius (fun _ _ => rfl) side = p := AmbientSourceGeometry.parameters p

/-- Selected coefficient and accumulator owners have identical decoder metadata. -/
theorem coefficient_associated (side : Bool) :
    PackedPBSAccumulatorRotationCoverage.coefficientParameters length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) initial before ntts firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) product supported p.capacity (fun _ => p.radius) (fun _ _ => rfl) side =
      PackedPBSAccumulatorRotationCoverage.accumulatorParameters length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) initial before ntts firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) product supported p.capacity p.radius (fun _ => rfl) side := rfl

/-- The selected monomial evaluation and actual product use the same decoder. -/
theorem evaluation_associated (side : Bool) :
    PackedPBSAccumulatorRotationCoverage.evaluationParameters length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy first second (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) initial before ntts firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) product supported p.capacity (fun _ => p.radius) (fun _ _ => rfl) side =
      PackedPBSAccumulatorRotationCoverage.productParameters (zeroBase := (PackedPBSBlindSourceParameters.productBase p enc rawProduct)) (first := first) (ntts := ntts) p.capacity p.radius (fun _ _ => rfl) side := rfl

end
end FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations
