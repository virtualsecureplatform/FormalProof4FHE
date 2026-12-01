module
public import FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters
public import FormalProof4FHE.HasteBoots.PackedPBSDecompositionAccumulatorInputs
public import FormalProof4FHE.HasteBoots.PackedPBSDifferenceDigitNTT
public import FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationOperationalRisk
public import FormalProof4FHE.HasteBoots.BlindSourceComparisonStage
public import FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations
public import FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations
@[expose] public section

/-! A safe incorrect public blind-rotation claim yields the actual bounded
arithmetic event when the original-source factories share one retained decoder.
Runtime source/encoding/lookup associations are derived from those constructors;
both honest setups and the literal supported prefix remain in the interface. -/
namespace FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryOperationalRisk
open OracleSpec OracleComp
open NativeRootMessage (Digest)
open scoped BigOperators
noncomputable section
attribute [local irreducible] MonadAttach.support
variable {q cells rows d c r k n queries accQueries : ℕ} [Fact q.Prime]
  {Input Cfg Response Memory CommitMemory FirstMessage Message AccResponse : Type}
  {FirstRetained Selection FirstRoot Data SecondRetained SecondSelection SecondRoot SecondData : Type}
  {firstRepetitions secondRepetitions : Fin d → ℕ}
  [DecidableEq Input] [DecidableEq Digest] [SampleableType Digest]
  (first : PackedPBSComparisonStage.Scheme Cfg Input Memory ((Fin (∑ i, firstRepetitions i) → Digest) × FirstRetained)
    (Selection × ShortCircuitSequence.Outcome FirstRoot Data Memory) d)
  (second : PackedPBSComparisonStage.Scheme Cfg Input Memory ((Fin (∑ i, secondRepetitions i) → Digest) × SecondRetained)
    (SecondSelection × ShortCircuitSequence.Outcome SecondRoot SecondData Memory) d)
  (p : RecordedPaddedSource.Parameters (ZMod q) Cfg first.heights (2^2))
  [SampleableType (Fin k → Fin r → ZMod q)] [SampleableType (Fin (2^2) → ZMod q)]
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^p.front) (2^2))]
  [SampleableType (PackedZeroReduction.Points (ZMod q) n (2^2))]
  [SampleableType (Fin (2^2) → Fin (2^2) → ZMod q)]
  (enc : MerkleOracle.Encoding Input Digest (List (ZMod q)))
  (length : 2^c*(2^2) = 2^(cells+2)) (psi : ZMod q)
  (primitive : IsPrimitiveRoot psi (2^((cells+2)+1)))
  (family : PackedPBSOriginalReferences.Family (2*d)) (inputs : PackedPBSDecompositionReferences.Inputs)
  (rawNTT : Fin (2*d+1) → Memory → AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2^2) c r k p.front p.suffix p.degree queries ((BlindSourceComparisonStage.fixed_sources p.tag first).heights p.tag))
  (rawHadamard : AuthenticatedZeroCheck.Scheme (ZMod q) (PBSHadamard.Factor (2*d)) (PBSHadamard.Term (2*d))
    FirstMessage Message Input Digest Cfg Response Memory CommitMemory
    (2^2) n p.front p.suffix p.degree queries ((BlindSourceComparisonStage.fixed_sources p.tag first).heights p.tag))
  (nodesEnough : 2*(2^2) ≤ q) (radix : ℕ)
  (rawFirst rawSecond : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2*d+2) (2^2) p.front p.suffix p.degree queries ((BlindSourceComparisonStage.fixed_sources p.tag first).heights p.tag))
  (dummy : Digest) (accumulators : Fin 4 → NativeGoldParameterStore.Reference)
  (traceRounds : PackedAccumulatorTrace.Rounds rows)
  (publicInitial claimed : NativeBlindRotation.Cipher q (2^(cells+2)))
  (rawAccumulator : Memory → AmbientAccumulator.Scheme (ZMod q) Input Digest Cfg AccResponse Memory Memory
    (2^2) cells rows p.front p.suffix p.degree accQueries ((BlindSourceComparisonStage.fixed_sources p.tag first).heights p.tag))
  (initial : CheckpointExecution.State (Input := Input) (Digest := Digest) (RecordedSourceCoherence.Shape Cfg ((BlindSourceComparisonStage.fixed_sources p.tag first).heights p.tag)))

variable {MonoResponse MonoCommitMemory ZeroResponse ZeroCommitMemory : Type}
  {monoK monoQueries zeroQueries : ℕ}
  [SampleableType (Fin monoK → Fin (rows+1) → ZMod q)]
  [SampleableType (PackedZeroReduction.Points (ZMod q) (cells+rows) (2^2))]
  (evaluations : PackedPBSMonomialReferences.Evaluations)
  (rawMonomial : Bool → Memory → AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg MonoResponse Memory MonoCommitMemory
    (2^2) cells (rows+1) monoK p.front p.suffix p.degree monoQueries ((BlindSourceComparisonStage.fixed_sources p.tag first).heights p.tag))
  (firstSmall : (2*(2^2)-1)*2+1 ≤ q) (roundSmall : (2*(2^2)-1)*3+1 ≤ q)
  (zeroNodesEnough : 2*(2^2) ≤ (2*(2^2)-1)*2+1)
  (rotations : Fin traceRounds.count → Fin (2*(2^(cells+2))))
  (rawProduct : Memory → AuthenticatedPublicZeroCheck.Scheme (ZMod q) Bool Unit Bool
    (Fin (2^2) → Fin ((2*(2^2)-1)*2+1) → ZMod q) (Fin ((2*(2^2)-1)*3+1) → ZMod q)
    Input Digest Cfg ZeroResponse Memory ZeroCommitMemory (2^2) (cells+rows)
    p.front p.suffix p.degree zeroQueries ((BlindSourceComparisonStage.fixed_sources p.tag first).heights p.tag))
  (before : PackedPBSMonomialNTT.AfterAccumulator (q := q) (Input := Input) (Cfg := Cfg) (Response := Response)
    (Memory := Memory) (CommitMemory := CommitMemory) (b := 2^2) (c := c) (r := r) (k := k) (n := n) (d := d)
    (front := p.front) (suffix := p.suffix) (queries := queries) (height := (BlindSourceComparisonStage.fixed_sources p.tag first).heights p.tag) (AccResponse := AccResponse)
    (accB := 2^2) (accC := cells) (accR := rows) (accFront := p.front) (accQueries := accQueries) (accHeight := (BlindSourceComparisonStage.fixed_sources p.tag first).heights p.tag)
    (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second))
  (ntts : PackedPBSMonomialNTT.MonomialOutcome (q := q) (Input := Input) (Cfg := Cfg)
    (Memory := Memory) (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (monoB := 2^2)
    (monoC := cells) (monoR := rows+1) (monoK := monoK) (monoFront := p.front) (monoQueries := monoQueries)
    (monoHeight := (BlindSourceComparisonStage.fixed_sources p.tag first).heights p.tag) (BlindSourceComparisonStage.fixed_sources p.tag first).heights)
  (product : PackedPBSMonomialProduct.ProductOutcome (q := q) (Input := Input) (Cfg := Cfg) (Memory := Memory)
    (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (lanes := 2) (cells := cells) (rows := rows)
    (zeroFront := p.front) (zeroQueries := zeroQueries) (zeroHeight := (BlindSourceComparisonStage.fixed_sources p.tag first).heights p.tag) (BlindSourceComparisonStage.fixed_sources p.tag first).heights)
  (supported : ((before,some ntts),some product) ∈ support (PackedPBSMonomialProduct.witness length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) initial))

variable {FirstK SecondK FirstLookupMessage SecondLookupMessage FirstLookupMemory SecondLookupMemory
    FirstConfigHelperMemory SecondConfigHelperMemory : Type}
  [Field FirstK] [Algebra (ZMod q) FirstK] [Field SecondK] [Algebra (ZMod q) SecondK]
  {firstMode secondMode : MixedWidthSharedLookupPCSAlgebra.Mode}
  {firstHelperQueries secondHelperQueries : ℕ}
  (firstHelper secondHelper : RecordedRectangularSource.Parameters (ZMod q) Cfg first.heights 3 4)
  (firstFits : 2+(p.front+p.suffix) ≤ firstHelper.front+firstHelper.suffix)
  (secondFits : 2+(p.front+p.suffix) ≤ secondHelper.front+secondHelper.suffix)
  (rawFirstConfig : RectangularRequestLookup.Parameters (ZMod q) FirstK FirstLookupMessage FirstLookupMemory Cfg Input Digest Memory FirstConfigHelperMemory
    3 1 2 (p.front+p.suffix) (2*d+1) d (fun _ => 3) (fun _ => radix*2) firstRepetitions firstMode)
  (rawSecondConfig : RectangularRequestLookup.Parameters (ZMod q) SecondK SecondLookupMessage SecondLookupMemory Cfg Input Digest Memory SecondConfigHelperMemory
    3 1 2 (p.front+p.suffix) (2*d+1) d (fun _ => 3) (fun _ => radix*2) secondRepetitions secondMode)

include supported in
/-- All original-source associations are constructor-derived at the actual
selected memories. The remaining premises concern arithmetic dimensions,
public controls, honest setup support, decoder admission and recording scope. -/
theorem risk_of_safe_public_claim
    (coefficients : c = cells) (rounds : r = rows+1) (dimensions : (rows+1)+cells = n+1)
    (radixLarge : 1 < radix) (radixSmall : radix < q) (enough : q-1 < radix^d)
    (bits : ℕ) (radix_eq : radix = 2^bits)
    (controls : HonestControlKeyTable.Controls (q := q) (cells := cells) (lanes := 2) (rows := rows) (levels := d))
    {keyC keyLevels : ℕ}
    (original : NativeKeySwitch.Key q (2^(keyC+2)) keyLevels)
    (setupParameters : Fin keyLevels → RecordedPaddedSource.Parameters (ZMod q) Cfg first.heights 4)
    (built : HonestJointKeySetup.Result (levels := d) (keyLevels := keyLevels) (Input := Input) (Digest := Digest)
      (RecordedSourceCoherence.Shape Cfg (first.heights p.tag)))
    (setupSupported : built ∈ support (HonestJointKeySetup.witness (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)) setupParameters enc psi controls original
      (QueryImpl.ofLift unifSpec ProbComp) dummy (RecordedSourceCoherence.Shape Cfg (first.heights p.tag))))
    (initial_eq : initial = built.2.2) (controlRoots : family.keys = built.1.1)
    (keyEnough : p.degree ≤ 2^first.heights p.tag)
    (keyMargin : 2*p.radius < Code.minDist (BlockCode.code p.domain p.degree 4 :
      Set (Fin (2^first.heights p.tag) → Fin 4 → ZMod q)))
    (restricted : CheckpointRecordScope.Scoped
      (fun tag => RecordedSourceCoherence.Shape Cfg (first.heights p.tag) tag = BinaryTree.Skeleton.perfect (first.heights tag))
      (PackedPBSFirstReconstruction.program length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst)))
    (productPassed : AmbientPublicZeroCheck.accepted product.2.1 = true)
    {dimension publicKeyLevels : ℕ} (count : traceRounds.count = dimension) (stride : ℕ)
    (publicKey : NativePBS.PublicKey q (2^(cells+2)) dimension d publicKeyLevels)
    (publicInput : NativePBS.Inputs q dimension)
    (controls_eq : controls = PublicBlindRotationLog.publicControls rfl publicKey)
    (rotations_eq : rotations = PublicBlindRotationLog.publicRotations rfl traceRounds count stride publicInput)
    (publicInitial_eq : publicInitial = NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2))
    (incorrect : claimed ≠ NativeBlindRotation.run bits
      (NativePBS.controls publicKey (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2))
      (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)))
    (clear : ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights) product.2.2) :
    PackedPBSMonomialRiskTransport.Risk length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst)
      dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds publicInitial claimed rawAccumulator) evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) traceRounds firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct)
      p.capacity p.radius p.capacity p.radius p.capacity (fun _ => p.radius) p.capacity p.radius
      (RectangularOwnedRequestSources.OriginalFalse enc dummy (RadixComparisonParameters.configure rawFirstConfig) (RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) p firstHelper) (RectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) p firstHelper firstFits queries firstHelperQueries) (RectangularSourceGeometry.radius p.radius firstHelper.radius))
      (RectangularOwnedRequestSources.OriginalFalse enc dummy (RadixComparisonParameters.configure rawSecondConfig) (RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) p secondHelper) (RectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) p secondHelper secondFits queries secondHelperQueries) (RectangularSourceGeometry.radius p.radius secondHelper.radius))
      ((before,some ntts),some product) := by
  apply PackedPBSPublicBlindRotationOperationalRisk.risk_of_safe_public_claim
    (sameLog := rfl)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (base := (PackedPBSBlindSourceParameters.nttBase p enc rawNTT))
    (hs := (AmbientSourceGeometry.zero p enc rawHadamard))
    (nodesEnough := nodesEnough)
    (radix := radix)
    (linearBase := (PackedPBSBlindSourceParameters.linearBase p enc rawFirst))
    (dummy := dummy)
    (first := (BlindSourceComparisonStage.fixed_sources p.tag first))
    (second := (BlindSourceComparisonStage.fixed_sources p.tag second))
    (secondBase := (PackedPBSBlindSourceParameters.linearBase p enc rawSecond))
    (accumulators := accumulators)
    (behavior := (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory)))
    (traceRounds := traceRounds)
    (publicInitial := publicInitial)
    (claimed := claimed)
    (evaluations := evaluations)
    (monoBase := (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial))
    (initial := initial)
    (before := before)
    (ntts := ntts)
    (firstSmall := firstSmall)
    (roundSmall := roundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (zeroBase := (PackedPBSBlindSourceParameters.productBase p enc rawProduct))
    (product := product)
    (supported := supported)
    (firstConfig := (RadixComparisonParameters.configure rawFirstConfig))
    (firstDomain := (RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) p firstHelper))
    (firstLookupCapacity := (RectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) p firstHelper firstFits queries firstHelperQueries))
    (firstLookupRadius := (RectangularSourceGeometry.radius p.radius firstHelper.radius))
    (firstSourceSymbols := fun _ => rfl)
    (firstWidth := rfl)
    (secondConfig := (RadixComparisonParameters.configure rawSecondConfig))
    (secondDomain := (RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) p secondHelper))
    (secondLookupCapacity := (RectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) p secondHelper secondFits queries secondHelperQueries))
    (secondLookupRadius := (RectangularSourceGeometry.radius p.radius secondHelper.radius))
    (secondSourceSymbols := fun _ => rfl)
    (secondWidth := rfl)
    (coefficients := coefficients)
    (rounds := rounds)
    (dimensions := dimensions)
    (linearEncoding := rfl)
    (nativeCapacity := p.capacity)
    (nativeRadius := p.radius)
    (hadamardGeometry := fun _ => rfl)
    (nttGeometry := fun _ _ _ => rfl)
    (nttEncoding := fun _ _ => rfl)
    (evaluationAssociated := fun _ _ => rfl)
    (firstGeometry := fun _ => rfl)
    (firstComparisonTags := fun _ => rfl)
    (firstRouting := fun _ => rfl)
    (firstSlotOrder := rfl)
    (firstPublicTables := rfl)
    (firstFull := fun _ => rfl)
    (secondGeometry := fun _ => rfl)
    (secondComparisonTags := fun _ => rfl)
    (secondRouting := fun _ => rfl)
    (secondSlotOrder := rfl)
    (secondPublicTables := rfl)
    (secondFull := fun _ => rfl)
    (accCapacity := p.capacity)
    (accRadius := p.radius)
    (accGeometry := fun _ => rfl)
    (firstInputAssociated := rfl)
    (secondInputAssociated := rfl)
    (firstDigitAssociated := fun _ => rfl)
    (secondDigitAssociated := fun _ => rfl)
    (resultAssociated := rfl)
    (radixLarge := radixLarge)
    (radixSmall := radixSmall)
    (enough := enough)
    (bits := bits)
    (radix_eq := radix_eq)
    (controls := controls)
    (original := original)
    (setupParameters := setupParameters)
    (built := built)
    (setupSupported := setupSupported)
    (initial_eq := initial_eq)
    (controlRoots := controlRoots)
    (keyEnough := fun _ => keyEnough)
    (keyMargin := fun _ => keyMargin)
    (monoCapacity := p.capacity)
    (monoRadius := fun _ => p.radius)
    (zeroCapacity := p.capacity)
    (zeroRadius := p.radius)
    (monoGeometry := fun _ _ _ => rfl)
    (zeroGeometry := fun _ _ => rfl)
    (monomialCoefficientAssociated := fun _ => rfl)
    (monomialEvaluationAssociated := fun _ => rfl)
    (restricted := restricted)
    (productPassed := productPassed)
    (count := count)
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (controls_eq := controls_eq)
    (rotations_eq := rotations_eq)
    (publicInitial_eq := publicInitial_eq)
    (incorrect := incorrect)
    (clear := clear)

end
end FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryOperationalRisk
