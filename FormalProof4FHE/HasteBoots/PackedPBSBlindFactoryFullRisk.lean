module
public import FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters
public import FormalProof4FHE.HasteBoots.PackedPBSDecompositionAccumulatorInputs
public import FormalProof4FHE.HasteBoots.PackedPBSDifferenceDigitNTT
public import FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationOperationalRisk
public import FormalProof4FHE.HasteBoots.BlindSourceComparisonStage
public import FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryAssociations
public import FormalProof4FHE.HasteBoots.PackedPBSBlindMonomialAssociations
public import FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryOperationalRisk
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicBlindPrefix
@[expose] public section

/-! A safe incorrect public blind-rotation claim on the literal complete
verifier return implies the same bounded native arithmetic event. Both actual
honest setups supply the start state and generated control roots; all later
key-switch and extraction continuations remain part of the experiment. -/
namespace FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryFullRisk
open OracleSpec OracleComp
open NativeRootMessage (Digest)
open scoped BigOperators
noncomputable section
attribute [local irreducible] MonadAttach.support
variable {q cells bits rows d c r k n queries accQueries : ℕ} [Fact q.Prime]
  {Input Cfg Response Memory CommitMemory FirstMessage Message AccResponse : Type}
  {FirstRetained Selection FirstRoot Data SecondRetained SecondSelection SecondRoot SecondData : Type}
  {firstRepetitions secondRepetitions : Fin d → ℕ}
  [DecidableEq Input] [DecidableEq Digest] [SampleableType Digest]
  (first : PackedPBSComparisonStage.Scheme Cfg Input Memory ((Fin (∑ i, firstRepetitions i) → Digest) × FirstRetained)
    (Selection × ShortCircuitSequence.Outcome FirstRoot Data Memory) d)
  (second : PackedPBSComparisonStage.Scheme Cfg Input Memory ((Fin (∑ i, secondRepetitions i) → Digest) × SecondRetained)
    (SecondSelection × ShortCircuitSequence.Outcome SecondRoot SecondData Memory) d)
  (p : RecordedPaddedSource.Parameters (ZMod q) Cfg first.heights (2^2))
  [SampleableType (Fin k → Fin r → ZMod q)]
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^p.front) (2^2))]
  [SampleableType (PackedZeroReduction.Points (ZMod q) n (2^2))]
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
  (claimed : NativeBlindRotation.Cipher q (2^(cells+2)))
  (rawAccumulator : Memory → AmbientAccumulator.Scheme (ZMod q) Input Digest Cfg AccResponse Memory Memory
    (2^2) cells rows p.front p.suffix p.degree accQueries ((BlindSourceComparisonStage.fixed_sources p.tag first).heights p.tag))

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

variable {InputResponse InputCommitMemory : Type} {inputFront inputSuffix inputM inputQueries inputHeight : ℕ}

  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^inputFront) 4)]
  [SampleableType (Fin inputQueries → Fin (2^inputHeight))]

variable {FinalResponse FinalCommitMemory : Type} {finalD : ℕ}
  [SampleableType (Fin 4 → Fin 1 → ZMod q)] [SampleableType (Fin 4 → ZMod q)]

variable {ProductResponse ProductCommitMemory : Type}
  [SampleableType (PackedZeroReduction.Points (ZMod q) cells 4)]
  [SampleableType (Fin 4 → Fin 4 → ZMod q)]

variable {ReconstructionResponse ReconstructionCommitMemory : Type}

variable {RetainedMemory FinalSelectionValue FinalRootValue FinalDataValue : Type}
  {repetitions : Fin finalD → ℕ}

variable {dimension : ℕ} {ExtractionResponse ExtractionCommitMemory : Type}


variable (brBits stride : ℕ)
  (publicKey : NativePBS.PublicKey q (2^(cells+2)) dimension d finalD)
  (publicInput : NativePBS.Inputs q dimension)
     (inputReference : NativeGoldParameterStore.Reference)
    (inputLength : 2^cells*4 = 2^(cells+2)) (inputSmall : 2*4 ≤ q) (inputBase : Memory → (AmbientKnownInput.Scheme (ZMod q) Input Digest Cfg InputResponse Memory InputCommitMemory
  4 (1+cells) inputFront inputSuffix inputM inputQueries inputHeight))
    (finalFamily : PackedPBSOriginalReferences.Family finalD) (finalNodes : 2*4 ≤ q)
    (finalLength : 2^cells*4 = 2^(cells+2))
    (finalBase : Fin (finalD+1) → Memory → PaddedNTT.Scheme (ZMod q) Input Digest Cfg FinalResponse Memory FinalCommitMemory first.heights 4 cells 1 4)
    [∀ index memory side, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((finalBase index memory).code side).front) 4)]
    (productFirstSmall : (2*4-1)*2+1 ≤ q) (productRoundSmall : (2*4-1)*3+1 ≤ q)
    (productNodes : 2*4 ≤ (2*4-1)*2+1)
    (productBase : Memory → KeySwitchPaddedProduct.Scheme (q := q) (d := finalD) (b := 4) (n := cells)
      (Input := Input) (Cfg := Cfg) (Response := ProductResponse) (Memory := Memory) (CommitMemory := ProductCommitMemory) (heights := first.heights))
    [∀ memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((productBase memory).code factor).front) 4)]
    (reconstructionBase : Memory → PaddedLinear.Scheme (ZMod q) Input Digest Cfg ReconstructionResponse Memory ReconstructionCommitMemory first.heights (2*finalD+2) 4 (1+cells))
    [∀ memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((reconstructionBase memory).code factor).front) 4)]
    (comparisonBase : (memory : Memory) → PackedPBSComparisonStage.Scheme Cfg Input Memory ((fun (_ : Memory) => (Fin (∑ i, repetitions i) → Digest) × RetainedMemory) memory) ((fun memory => (fun (_ : Memory) => FinalSelectionValue) memory × ShortCircuitSequence.Outcome ((fun (_ : Memory) => FinalRootValue) memory) ((fun (_ : Memory) => FinalDataValue) memory) Memory) memory) finalD)
    (extractionLog : cells+2 = (cells+2)) (positive : 0 < dimension)
    (output : NativePublic.Ciphertext q dimension)
    (extractionFirstSmall : (2*(2^2)-1)*2+1 ≤ q)
    (extractionRoundSmall : (2*(2^2)-1)*3+1 ≤ q)
    (extractionNodes : 2*(2^2) ≤ (2*(2^2)-1)*2+1)
    (extractionBase : Memory → KeySwitchPaddedExtraction.Scheme (q := q) (c := cells) (lanes := 2)
      (Input := Input) (Cfg := Cfg) (Response := ExtractionResponse) (Memory := Memory)
      (CommitMemory := ExtractionCommitMemory) (heights := first.heights))
    [extractionTestSampler : ∀ memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((extractionBase memory).code factor).front) (2^2))]


variable (setupParameters : Fin finalD → RecordedPaddedSource.Parameters (ZMod q) Cfg first.heights 4)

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

/-- The complete return retains the literal monomial arithmetic event.
No earlier failure subset or component probability premise is supplied. -/
theorem risk_of_safe_public_claim
    (coefficients : c = cells) (nttRows : r = rows+1) (dimensions : (rows+1)+cells = n+1)
    (radixLarge : 1 < radix) (radixSmall : radix < q) (enough : q-1 < radix^d)
    (radix_eq : radix = 2^brBits) (count : traceRounds.count = dimension)
    (keyEnough : p.degree ≤ 2^first.heights p.tag)
    (keyMargin : 2*p.radius < Code.minDist (BlockCode.code p.domain p.degree 4 :
      Set (Fin (2^first.heights p.tag) → Fin 4 → ZMod q)))
    (restricted : ∀ keys : Fin (2*d) → Digest, CheckpointRecordScope.Scoped
      (fun tag => RecordedSourceCoherence.Shape Cfg (first.heights p.tag) tag = BinaryTree.Skeleton.perfect (first.heights tag))
      (PackedPBSFirstReconstruction.program length psi primitive (HonestControlKeySetup.withKeys family keys) inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst)))
    (rotations_eq : rotations = PublicBlindRotationLog.publicRotations (cells := cells) (lanes := 2) rfl traceRounds count stride publicInput)
    (returned : PackedPBSJointSetupIncrement.ExecutionResult (PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)) (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey)))
    (supported : returned ∈ support (PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)) (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey)))
    (event : (PackedPBSJointSetupPublicOutput.wrongClaim (brBits := brBits) (q := q) (finalC := cells) (bits := bits) (d := d) (b := (2^2)) (c := c) (r := r) (k := k) (n := n) (front := p.front) (suffix := p.suffix) (m := p.degree) (queries := queries) (height := (first.heights p.tag)) (Input := Input) (Cfg := Cfg) (Response := Response) (Memory := Memory) (CommitMemory := CommitMemory) (FirstMessage := FirstMessage) (Message := Message) (length := length) (psi := psi) (primitive := primitive) (family := family) (inputs := inputs) (base := (PackedPBSBlindSourceParameters.nttBase p enc rawNTT)) (hs := (AmbientSourceGeometry.zero p enc rawHadamard)) (nodesEnough := nodesEnough) (radix := (radix : ZMod q)) (linearBase := (PackedPBSBlindSourceParameters.linearBase p enc rawFirst)) (Helper := ((Fin (∑ i, firstRepetitions i) → Digest) × FirstRetained)) (Selection := Selection) (Root := FirstRoot) (Data := Data) (SecondHelper := ((Fin (∑ i, secondRepetitions i) → Digest) × SecondRetained)) (SecondSelection := SecondSelection) (SecondRoot := SecondRoot) (SecondData := SecondData) (lanes := 2) (cells := cells) (rows := rows) (rounds := traceRounds.count) (AccResponse := AccResponse) (accFront := p.front) (accSuffix := p.suffix) (accM := p.degree) (accQueries := accQueries) (accHeight := (first.heights p.tag)) (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (monoK := monoK) (monoFront := p.front) (monoSuffix := p.suffix) (monoM := p.degree) (monoQueries := monoQueries) (monoHeight := (first.heights p.tag)) (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (zeroFront := p.front) (zeroSuffix := p.suffix) (zeroM := p.degree) (zeroQueries := zeroQueries) (zeroHeight := (first.heights p.tag)) (InputResponse := InputResponse) (InputCommitMemory := InputCommitMemory) (inputFront := inputFront) (inputSuffix := inputSuffix) (inputM := inputM) (inputQueries := inputQueries) (inputHeight := inputHeight) (FinalResponse := FinalResponse) (FinalCommitMemory := FinalCommitMemory) (finalD := finalD) (ProductResponse := ProductResponse) (ProductCommitMemory := ProductCommitMemory) (ReconstructionResponse := ReconstructionResponse) (ReconstructionCommitMemory := ReconstructionCommitMemory) (RetainedMemory := RetainedMemory) (FinalSelectionValue := FinalSelectionValue) (FinalRootValue := FinalRootValue) (FinalDataValue := FinalDataValue) (repetitions := repetitions) (dimension := dimension) (ExtractionResponse := ExtractionResponse) (ExtractionCommitMemory := ExtractionCommitMemory) (dummy := dummy) (first := (BlindSourceComparisonStage.fixed_sources p.tag first)) (second := (BlindSourceComparisonStage.fixed_sources p.tag second)) (secondBase := (PackedPBSBlindSourceParameters.linearBase p enc rawSecond)) (accumulators := accumulators) (accLength := (Nat.pow_add 2 cells 2).symm) (traceRounds := traceRounds) (stride := stride) (publicKey := publicKey) (publicInput := publicInput) (claimed := claimed) (behavior := (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (monoLength := (Nat.pow_add 2 cells 2).symm) (evaluations := evaluations) (monoBase := (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial)) (firstSmall := firstSmall) (roundSmall := roundSmall) (zeroNodesEnough := zeroNodesEnough) (rotations := rotations) (zeroBase := (PackedPBSBlindSourceParameters.productBase p enc rawProduct)) (inputReference := inputReference) (inputLength := inputLength) (inputSmall := inputSmall) (inputBase := inputBase) (finalFamily := finalFamily) (finalNodes := finalNodes) (finalLength := finalLength) (finalBase := finalBase) (productFirstSmall := productFirstSmall) (productRoundSmall := productRoundSmall) (productNodes := productNodes) (productBase := productBase) (reconstructionBase := reconstructionBase) (comparisonBase := comparisonBase) (extractionLog := extractionLog) (positive := positive) (output := output) (extractionFirstSmall := extractionFirstSmall) (extractionRoundSmall := extractionRoundSmall) (extractionNodes := extractionNodes) (extractionBase := extractionBase) (setupParameters := setupParameters) (controlParameters := (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl))) (controls := (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey)) (returned := returned)))
    (clear : ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape (BlindSourceComparisonStage.fixed_sources p.tag first).heights) (PackedPBSJointSetupExtraction.finalState (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase returned)) :
    PackedPBSMonomialRiskTransport.Risk length psi primitive (HonestControlKeySetup.withKeys family returned.1.1.1.1) inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst)
      dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed rawAccumulator) evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) traceRounds firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct)
      p.capacity p.radius p.capacity p.radius p.capacity (fun _ => p.radius) p.capacity p.radius
      (RectangularOwnedRequestSources.OriginalFalse enc dummy (RadixComparisonParameters.configure rawFirstConfig) (RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) p firstHelper) (RectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) p firstHelper firstFits queries firstHelperQueries) (RectangularSourceGeometry.radius p.radius firstHelper.radius))
      (RectangularOwnedRequestSources.OriginalFalse enc dummy (RadixComparisonParameters.configure rawSecondConfig) (RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) p secondHelper) (RectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) p secondHelper secondFits queries secondHelperQueries) (RectangularSourceGeometry.radius p.radius secondHelper.radius))
      returned.1.2.1.1.1.1.1 := by
  obtain ⟨ntts,product,nttPresent,productPresent,productPassed,prefixSupported,prefixClear,incorrect⟩ :=
    PackedPBSJointSetupPublicBlindPrefix.wrong_claim_safe_reached (bits := bits)
      (brBits := brBits)
      (length := length)
      (psi := psi)
      (primitive := primitive)
      (family := family)
      (inputs := inputs)
      (base := (PackedPBSBlindSourceParameters.nttBase p enc rawNTT))
      (hs := (AmbientSourceGeometry.zero p enc rawHadamard))
      (nodesEnough := nodesEnough)
      (radix := (radix : ZMod q))
      (linearBase := (PackedPBSBlindSourceParameters.linearBase p enc rawFirst))
      (dummy := dummy)
      (first := (BlindSourceComparisonStage.fixed_sources p.tag first))
      (second := (BlindSourceComparisonStage.fixed_sources p.tag second))
      (secondBase := (PackedPBSBlindSourceParameters.linearBase p enc rawSecond))
      (accumulators := accumulators)
      (accLength := (Nat.pow_add 2 cells 2).symm)
      (traceRounds := traceRounds)
      (stride := stride)
      (publicKey := publicKey)
      (publicInput := publicInput)
      (claimed := claimed)
      (behavior := (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory)))
      (monoLength := (Nat.pow_add 2 cells 2).symm)
      (evaluations := evaluations)
      (monoBase := (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial))
      (firstSmall := firstSmall)
      (roundSmall := roundSmall)
      (zeroNodesEnough := zeroNodesEnough)
      (rotations := rotations)
      (zeroBase := (PackedPBSBlindSourceParameters.productBase p enc rawProduct))
      (inputReference := inputReference)
      (inputLength := inputLength)
      (inputSmall := inputSmall)
      (inputBase := inputBase)
      (finalFamily := finalFamily)
      (finalNodes := finalNodes)
      (finalLength := finalLength)
      (finalBase := finalBase)
      (productFirstSmall := productFirstSmall)
      (productRoundSmall := productRoundSmall)
      (productNodes := productNodes)
      (productBase := productBase)
      (reconstructionBase := reconstructionBase)
      (comparisonBase := comparisonBase)
      (extractionLog := extractionLog)
      (positive := positive)
      (output := output)
      (extractionFirstSmall := extractionFirstSmall)
      (extractionRoundSmall := extractionRoundSmall)
      (extractionNodes := extractionNodes)
      (extractionBase := extractionBase)
      (setupParameters := setupParameters)
      (controlParameters := (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)))
      (controls := (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey))
      returned supported event clear
  obtain ⟨child,present,_⟩ := event.1
  have same : returned = (returned.1,some child) := Prod.ext rfl present
  have actual : (returned.1,some child) ∈ support (PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)) (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey)) := by
    simpa only [←same] using supported
  have setupSupported := PackedPBSJointSetupExtractionAssembly.setup_supported (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)) (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey) returned.1 child actual
  have bounded := PackedPBSBlindFactoryOperationalRisk.risk_of_safe_public_claim
    (firstHelperQueries := firstHelperQueries) (secondHelperQueries := secondHelperQueries)
    (first := first)
    (second := second)
    (p := p)
    (enc := enc)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := HonestControlKeySetup.withKeys family returned.1.1.1.1)
    (inputs := inputs)
    (rawNTT := rawNTT)
    (rawHadamard := rawHadamard)
    (nodesEnough := nodesEnough)
    (radix := radix)
    (rawFirst := rawFirst)
    (rawSecond := rawSecond)
    (dummy := dummy)
    (accumulators := accumulators)
    (traceRounds := traceRounds)
    (publicInitial := (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)))
    (claimed := claimed)
    (rawAccumulator := rawAccumulator)
    (initial := returned.1.1.2.2)
    (evaluations := evaluations)
    (rawMonomial := rawMonomial)
    (firstSmall := firstSmall)
    (roundSmall := roundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (rawProduct := rawProduct)
    (before := returned.1.2.1.1.1.1.1.1.1)
    (ntts := ntts)
    (product := product)
    (supported := prefixSupported)
    (firstHelper := firstHelper)
    (secondHelper := secondHelper)
    (firstFits := firstFits)
    (secondFits := secondFits)
    (rawFirstConfig := rawFirstConfig)
    (rawSecondConfig := rawSecondConfig)
    (coefficients := coefficients)
    (rounds := nttRows)
    (dimensions := dimensions)
    (radixLarge := radixLarge)
    (radixSmall := radixSmall)
    (enough := enough)
    (bits := brBits)
    (radix_eq := radix_eq)
    (controls := (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey))
    (original := publicKey.switching)
    (setupParameters := setupParameters)
    (built := returned.1.1)
    (setupSupported := setupSupported)
    (initial_eq := rfl)
    (controlRoots := rfl)
    (keyEnough := keyEnough)
    (keyMargin := keyMargin)
    (restricted := restricted _)
    (productPassed := productPassed)
    (count := count)
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (controls_eq := rfl)
    (rotations_eq := rotations_eq)
    (publicInitial_eq := rfl)
    (incorrect := incorrect)
    (clear := prefixClear)
  have samePrefix : returned.1.2.1.1.1.1.1 = ((returned.1.2.1.1.1.1.1.1.1,some ntts),some product) :=
    Prod.ext (Prod.ext rfl nttPresent) productPresent
  rw [samePrefix]
  exact bounded

/-- Safe incorrect public claims are bounded by the actual full-return
arithmetic event, with the same final authentication exclusion on both sides. -/
theorem safe_probability_le
    (coefficients : c = cells) (nttRows : r = rows+1) (dimensions : (rows+1)+cells = n+1)
    (radixLarge : 1 < radix) (radixSmall : radix < q) (enough : q-1 < radix^d)
    (radix_eq : radix = 2^brBits) (count : traceRounds.count = dimension)
    (keyEnough : p.degree ≤ 2^first.heights p.tag)
    (keyMargin : 2*p.radius < Code.minDist (BlockCode.code p.domain p.degree 4 :
      Set (Fin (2^first.heights p.tag) → Fin 4 → ZMod q)))
    (restricted : ∀ keys : Fin (2*d) → Digest, CheckpointRecordScope.Scoped
      (fun tag => RecordedSourceCoherence.Shape Cfg (first.heights p.tag) tag = BinaryTree.Skeleton.perfect (first.heights tag))
      (PackedPBSFirstReconstruction.program length psi primitive (HonestControlKeySetup.withKeys family keys) inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst)))
    (rotations_eq : rotations = PublicBlindRotationLog.publicRotations (cells := cells) (lanes := 2) rfl traceRounds count stride publicInput)
    : Pr{let returned ← (PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)) (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey))}[
      (PackedPBSJointSetupPublicOutput.wrongClaim (brBits := brBits) (q := q) (finalC := cells) (bits := bits) (d := d) (b := (2^2)) (c := c) (r := r) (k := k) (n := n) (front := p.front) (suffix := p.suffix) (m := p.degree) (queries := queries) (height := (first.heights p.tag)) (Input := Input) (Cfg := Cfg) (Response := Response) (Memory := Memory) (CommitMemory := CommitMemory) (FirstMessage := FirstMessage) (Message := Message) (length := length) (psi := psi) (primitive := primitive) (family := family) (inputs := inputs) (base := (PackedPBSBlindSourceParameters.nttBase p enc rawNTT)) (hs := (AmbientSourceGeometry.zero p enc rawHadamard)) (nodesEnough := nodesEnough) (radix := (radix : ZMod q)) (linearBase := (PackedPBSBlindSourceParameters.linearBase p enc rawFirst)) (Helper := ((Fin (∑ i, firstRepetitions i) → Digest) × FirstRetained)) (Selection := Selection) (Root := FirstRoot) (Data := Data) (SecondHelper := ((Fin (∑ i, secondRepetitions i) → Digest) × SecondRetained)) (SecondSelection := SecondSelection) (SecondRoot := SecondRoot) (SecondData := SecondData) (lanes := 2) (cells := cells) (rows := rows) (rounds := traceRounds.count) (AccResponse := AccResponse) (accFront := p.front) (accSuffix := p.suffix) (accM := p.degree) (accQueries := accQueries) (accHeight := (first.heights p.tag)) (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (monoK := monoK) (monoFront := p.front) (monoSuffix := p.suffix) (monoM := p.degree) (monoQueries := monoQueries) (monoHeight := (first.heights p.tag)) (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (zeroFront := p.front) (zeroSuffix := p.suffix) (zeroM := p.degree) (zeroQueries := zeroQueries) (zeroHeight := (first.heights p.tag)) (InputResponse := InputResponse) (InputCommitMemory := InputCommitMemory) (inputFront := inputFront) (inputSuffix := inputSuffix) (inputM := inputM) (inputQueries := inputQueries) (inputHeight := inputHeight) (FinalResponse := FinalResponse) (FinalCommitMemory := FinalCommitMemory) (finalD := finalD) (ProductResponse := ProductResponse) (ProductCommitMemory := ProductCommitMemory) (ReconstructionResponse := ReconstructionResponse) (ReconstructionCommitMemory := ReconstructionCommitMemory) (RetainedMemory := RetainedMemory) (FinalSelectionValue := FinalSelectionValue) (FinalRootValue := FinalRootValue) (FinalDataValue := FinalDataValue) (repetitions := repetitions) (dimension := dimension) (ExtractionResponse := ExtractionResponse) (ExtractionCommitMemory := ExtractionCommitMemory) (dummy := dummy) (first := (BlindSourceComparisonStage.fixed_sources p.tag first)) (second := (BlindSourceComparisonStage.fixed_sources p.tag second)) (secondBase := (PackedPBSBlindSourceParameters.linearBase p enc rawSecond)) (accumulators := accumulators) (accLength := (Nat.pow_add 2 cells 2).symm) (traceRounds := traceRounds) (stride := stride) (publicKey := publicKey) (publicInput := publicInput) (claimed := claimed) (behavior := (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (monoLength := (Nat.pow_add 2 cells 2).symm) (evaluations := evaluations) (monoBase := (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial)) (firstSmall := firstSmall) (roundSmall := roundSmall) (zeroNodesEnough := zeroNodesEnough) (rotations := rotations) (zeroBase := (PackedPBSBlindSourceParameters.productBase p enc rawProduct)) (inputReference := inputReference) (inputLength := inputLength) (inputSmall := inputSmall) (inputBase := inputBase) (finalFamily := finalFamily) (finalNodes := finalNodes) (finalLength := finalLength) (finalBase := finalBase) (productFirstSmall := productFirstSmall) (productRoundSmall := productRoundSmall) (productNodes := productNodes) (productBase := productBase) (reconstructionBase := reconstructionBase) (comparisonBase := comparisonBase) (extractionLog := extractionLog) (positive := positive) (output := output) (extractionFirstSmall := extractionFirstSmall) (extractionRoundSmall := extractionRoundSmall) (extractionNodes := extractionNodes) (extractionBase := extractionBase) (setupParameters := setupParameters) (controlParameters := (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl))) (controls := (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey)) (returned := returned)) ∧ ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape (BlindSourceComparisonStage.fixed_sources p.tag first).heights) (PackedPBSJointSetupExtraction.finalState (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase returned)] ≤
      Pr{let returned ← (PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)) (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey))}[
        PackedPBSMonomialRiskTransport.Risk length psi primitive (HonestControlKeySetup.withKeys family returned.1.1.1.1) inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst)
      dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed rawAccumulator) evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) traceRounds firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct)
      p.capacity p.radius p.capacity p.radius p.capacity (fun _ => p.radius) p.capacity p.radius
      (RectangularOwnedRequestSources.OriginalFalse enc dummy (RadixComparisonParameters.configure rawFirstConfig) (RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) p firstHelper) (RectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) p firstHelper firstFits queries firstHelperQueries) (RectangularSourceGeometry.radius p.radius firstHelper.radius))
      (RectangularOwnedRequestSources.OriginalFalse enc dummy (RadixComparisonParameters.configure rawSecondConfig) (RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) p secondHelper) (RectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) p secondHelper secondFits queries secondHelperQueries) (RectangularSourceGeometry.radius p.radius secondHelper.radius))
      returned.1.2.1.1.1.1.1 ∧ ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape (BlindSourceComparisonStage.fixed_sources p.tag first).heights) (PackedPBSJointSetupExtraction.finalState (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase returned)] := by
  apply prEvent_mono_of_support
  intro returned supported event
  refine ⟨?_,event.2⟩
  exact risk_of_safe_public_claim
    (first := first)
    (second := second)
    (p := p)
    (enc := enc)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (rawNTT := rawNTT)
    (rawHadamard := rawHadamard)
    (nodesEnough := nodesEnough)
    (radix := radix)
    (rawFirst := rawFirst)
    (rawSecond := rawSecond)
    (dummy := dummy)
    (accumulators := accumulators)
    (traceRounds := traceRounds)
    (claimed := claimed)
    (rawAccumulator := rawAccumulator)
    (evaluations := evaluations)
    (rawMonomial := rawMonomial)
    (firstSmall := firstSmall)
    (roundSmall := roundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (rawProduct := rawProduct)
    (brBits := brBits)
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (inputReference := inputReference)
    (inputLength := inputLength)
    (inputSmall := inputSmall)
    (inputBase := inputBase)
    (finalFamily := finalFamily)
    (finalNodes := finalNodes)
    (finalLength := finalLength)
    (finalBase := finalBase)
    (productFirstSmall := productFirstSmall)
    (productRoundSmall := productRoundSmall)
    (productNodes := productNodes)
    (productBase := productBase)
    (reconstructionBase := reconstructionBase)
    (comparisonBase := comparisonBase)
    (extractionLog := extractionLog)
    (positive := positive)
    (output := output)
    (extractionFirstSmall := extractionFirstSmall)
    (extractionRoundSmall := extractionRoundSmall)
    (extractionNodes := extractionNodes)
    (extractionBase := extractionBase)
    (setupParameters := setupParameters)
    (firstHelperQueries := firstHelperQueries)
    (secondHelperQueries := secondHelperQueries)
    (firstHelper := firstHelper)
    (secondHelper := secondHelper)
    (firstFits := firstFits)
    (secondFits := secondFits)
    (rawFirstConfig := rawFirstConfig)
    (rawSecondConfig := rawSecondConfig)
    (coefficients := coefficients)
    (nttRows := nttRows)
    (dimensions := dimensions)
    (radixLarge := radixLarge)
    (radixSmall := radixSmall)
    (enough := enough)
    (radix_eq := radix_eq)
    (count := count)
    (keyEnough := keyEnough)
    (keyMargin := keyMargin)
    (restricted := restricted)
    (rotations_eq := rotations_eq)
    (returned := returned)
    (supported := supported)
    (event := event.1) (clear := event.2)


/-- The caller-visible canonical PBS output reduces to the original native
arithmetic event and the existing canonical switching/extraction failure. -/
theorem safe_output_probability_le
    (coefficients : c = cells) (nttRows : r = rows+1) (dimensions : (rows+1)+cells = n+1)
    (radixLarge : 1 < radix) (radixSmall : radix < q) (enough : q-1 < radix^d)
    (radix_eq : radix = 2^brBits) (count : traceRounds.count = dimension)
    (keyEnough : p.degree ≤ 2^first.heights p.tag)
    (keyMargin : 2*p.radius < Code.minDist (BlockCode.code p.domain p.degree 4 :
      Set (Fin (2^first.heights p.tag) → Fin 4 → ZMod q)))
    (restricted : ∀ keys : Fin (2*d) → Digest, CheckpointRecordScope.Scoped
      (fun tag => RecordedSourceCoherence.Shape Cfg (first.heights p.tag) tag = BinaryTree.Skeleton.perfect (first.heights tag))
      (PackedPBSFirstReconstruction.program length psi primitive (HonestControlKeySetup.withKeys family keys) inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst)))
    (rotations_eq : rotations = PublicBlindRotationLog.publicRotations (cells := cells) (lanes := 2) rfl traceRounds count stride publicInput)
    (shape : dimension ≤ 2^(cells+2)) :
    Pr{let returned ← (PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)) (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey))}[(PackedPBSJointSetupPublicOutput.wrong (q := q) (finalC := cells) (bits := bits) (d := d) (b := (2^2)) (c := c) (r := r) (k := k) (n := n) (front := p.front) (suffix := p.suffix) (m := p.degree) (queries := queries) (height := (first.heights p.tag)) (Input := Input) (Cfg := Cfg) (Response := Response) (Memory := Memory) (CommitMemory := CommitMemory) (FirstMessage := FirstMessage) (Message := Message) (length := length) (psi := psi) (primitive := primitive) (family := family) (inputs := inputs) (base := (PackedPBSBlindSourceParameters.nttBase p enc rawNTT)) (hs := (AmbientSourceGeometry.zero p enc rawHadamard)) (nodesEnough := nodesEnough) (radix := (radix : ZMod q)) (linearBase := (PackedPBSBlindSourceParameters.linearBase p enc rawFirst)) (Helper := ((Fin (∑ i, firstRepetitions i) → Digest) × FirstRetained)) (Selection := Selection) (Root := FirstRoot) (Data := Data) (SecondHelper := ((Fin (∑ i, secondRepetitions i) → Digest) × SecondRetained)) (SecondSelection := SecondSelection) (SecondRoot := SecondRoot) (SecondData := SecondData) (lanes := 2) (cells := cells) (rows := rows) (rounds := traceRounds.count) (AccResponse := AccResponse) (accFront := p.front) (accSuffix := p.suffix) (accM := p.degree) (accQueries := accQueries) (accHeight := (first.heights p.tag)) (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (monoK := monoK) (monoFront := p.front) (monoSuffix := p.suffix) (monoM := p.degree) (monoQueries := monoQueries) (monoHeight := (first.heights p.tag)) (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (zeroFront := p.front) (zeroSuffix := p.suffix) (zeroM := p.degree) (zeroQueries := zeroQueries) (zeroHeight := (first.heights p.tag)) (InputResponse := InputResponse) (InputCommitMemory := InputCommitMemory) (inputFront := inputFront) (inputSuffix := inputSuffix) (inputM := inputM) (inputQueries := inputQueries) (inputHeight := inputHeight) (FinalResponse := FinalResponse) (FinalCommitMemory := FinalCommitMemory) (finalD := finalD) (ProductResponse := ProductResponse) (ProductCommitMemory := ProductCommitMemory) (ReconstructionResponse := ReconstructionResponse) (ReconstructionCommitMemory := ReconstructionCommitMemory) (RetainedMemory := RetainedMemory) (FinalSelectionValue := FinalSelectionValue) (FinalRootValue := FinalRootValue) (FinalDataValue := FinalDataValue) (repetitions := repetitions) (dimension := dimension) (ExtractionResponse := ExtractionResponse) (ExtractionCommitMemory := ExtractionCommitMemory) (dummy := dummy) (first := (BlindSourceComparisonStage.fixed_sources p.tag first)) (second := (BlindSourceComparisonStage.fixed_sources p.tag second)) (secondBase := (PackedPBSBlindSourceParameters.linearBase p enc rawSecond)) (accumulators := accumulators) (accLength := (Nat.pow_add 2 cells 2).symm) (traceRounds := traceRounds) (stride := stride) (publicKey := publicKey) (publicInput := publicInput) (claimed := claimed) (behavior := (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (monoLength := (Nat.pow_add 2 cells 2).symm) (evaluations := evaluations) (monoBase := (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial)) (firstSmall := firstSmall) (roundSmall := roundSmall) (zeroNodesEnough := zeroNodesEnough) (rotations := rotations) (zeroBase := (PackedPBSBlindSourceParameters.productBase p enc rawProduct)) (inputReference := inputReference) (inputLength := inputLength) (inputSmall := inputSmall) (inputBase := inputBase) (finalFamily := finalFamily) (finalNodes := finalNodes) (finalLength := finalLength) (finalBase := finalBase) (productFirstSmall := productFirstSmall) (productRoundSmall := productRoundSmall) (productNodes := productNodes) (productBase := productBase) (reconstructionBase := reconstructionBase) (comparisonBase := comparisonBase) (extractionLog := extractionLog) (positive := positive) (output := output) (extractionFirstSmall := extractionFirstSmall) (extractionRoundSmall := extractionRoundSmall) (extractionNodes := extractionNodes) (extractionBase := extractionBase) (setupParameters := setupParameters) (controlParameters := (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl))) (controls := (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey)) (brBits := brBits) (shape := shape)) returned ∧ ¬(fun returned => CheckpointCollision.Bad (AmbientMatrixSource.Shape (BlindSourceComparisonStage.fixed_sources p.tag first).heights) ((PackedPBSJointSetupExtraction.finalState (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase) returned)) returned] ≤
      Pr{let returned ← (PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)) (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey))}[(PackedPBSMonomialRiskTransport.Risk length psi primitive (HonestControlKeySetup.withKeys family returned.1.1.1.1) inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst)
      dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed rawAccumulator) evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) traceRounds firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct)
      p.capacity p.radius p.capacity p.radius p.capacity (fun _ => p.radius) p.capacity p.radius
      (RectangularOwnedRequestSources.OriginalFalse enc dummy (RadixComparisonParameters.configure rawFirstConfig) (RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) p firstHelper) (RectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) p firstHelper firstFits queries firstHelperQueries) (RectangularSourceGeometry.radius p.radius firstHelper.radius))
      (RectangularOwnedRequestSources.OriginalFalse enc dummy (RadixComparisonParameters.configure rawSecondConfig) (RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) p secondHelper) (RectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) p secondHelper secondFits queries secondHelperQueries) (RectangularSourceGeometry.radius p.radius secondHelper.radius))
      returned.1.2.1.1.1.1.1) ∧ ¬(fun returned => CheckpointCollision.Bad (AmbientMatrixSource.Shape (BlindSourceComparisonStage.fixed_sources p.tag first).heights) ((PackedPBSJointSetupExtraction.finalState (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase) returned)) returned] +
      Pr{let returned ← (PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)) (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey))}[(RetainedCanonicalOutput.Wrong (fun (previous : (PackedPBSJointSetupIncrement.JointResult (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase)) (memory : Memory) => KeySwitchPaddedExtraction.stage (extractionBase memory) (AmbientSourceGeometry.zero p enc rawHadamard).encoding finalFamily positive (fun _ => PackedPBSKeySwitchExtraction.endpoint (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) finalBase productBase reconstructionBase comparisonBase (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm extractionLog previous.2) (fun _ => output) extractionFirstSmall extractionRoundSmall extractionNodes) bits shape publicKey.switching output (fun previous : (PackedPBSJointSetupIncrement.JointResult (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase) => PackedPBSKeySwitchExtraction.endpoint (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) finalBase productBase reconstructionBase comparisonBase (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm extractionLog previous.2)) returned ∧ ¬(fun returned => CheckpointCollision.Bad (AmbientMatrixSource.Shape (BlindSourceComparisonStage.fixed_sources p.tag first).heights) ((PackedPBSJointSetupExtraction.finalState (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase) returned)) returned] := by
  have split := PackedPBSJointSetupPublicOutput.safe_probability_le (bits := bits)
    (brBits := brBits)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (base := (PackedPBSBlindSourceParameters.nttBase p enc rawNTT))
    (hs := (AmbientSourceGeometry.zero p enc rawHadamard))
    (nodesEnough := nodesEnough)
    (radix := (radix : ZMod q))
    (linearBase := (PackedPBSBlindSourceParameters.linearBase p enc rawFirst))
    (dummy := dummy)
    (first := (BlindSourceComparisonStage.fixed_sources p.tag first))
    (second := (BlindSourceComparisonStage.fixed_sources p.tag second))
    (secondBase := (PackedPBSBlindSourceParameters.linearBase p enc rawSecond))
    (accumulators := accumulators)
    (accLength := (Nat.pow_add 2 cells 2).symm)
    (traceRounds := traceRounds)
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (claimed := claimed)
    (behavior := (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory)))
    (monoLength := (Nat.pow_add 2 cells 2).symm)
    (evaluations := evaluations)
    (monoBase := (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial))
    (firstSmall := firstSmall)
    (roundSmall := roundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (zeroBase := (PackedPBSBlindSourceParameters.productBase p enc rawProduct))
    (inputReference := inputReference)
    (inputLength := inputLength)
    (inputSmall := inputSmall)
    (inputBase := inputBase)
    (finalFamily := finalFamily)
    (finalNodes := finalNodes)
    (finalLength := finalLength)
    (finalBase := finalBase)
    (productFirstSmall := productFirstSmall)
    (productRoundSmall := productRoundSmall)
    (productNodes := productNodes)
    (productBase := productBase)
    (reconstructionBase := reconstructionBase)
    (comparisonBase := comparisonBase)
    (extractionLog := extractionLog)
    (positive := positive)
    (output := output)
    (extractionFirstSmall := extractionFirstSmall)
    (extractionRoundSmall := extractionRoundSmall)
    (extractionNodes := extractionNodes)
    (extractionBase := extractionBase)
    (setupParameters := setupParameters)
    (controlParameters := (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)))
    (controls := (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey))
    (shape := shape)
  have covered := safe_probability_le (bits := bits)
    (first := first)
    (second := second)
    (p := p)
    (enc := enc)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (rawNTT := rawNTT)
    (rawHadamard := rawHadamard)
    (nodesEnough := nodesEnough)
    (radix := radix)
    (rawFirst := rawFirst)
    (rawSecond := rawSecond)
    (dummy := dummy)
    (accumulators := accumulators)
    (traceRounds := traceRounds)
    (claimed := claimed)
    (rawAccumulator := rawAccumulator)
    (evaluations := evaluations)
    (rawMonomial := rawMonomial)
    (firstSmall := firstSmall)
    (roundSmall := roundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (rawProduct := rawProduct)
    (brBits := brBits)
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (inputReference := inputReference)
    (inputLength := inputLength)
    (inputSmall := inputSmall)
    (inputBase := inputBase)
    (finalFamily := finalFamily)
    (finalNodes := finalNodes)
    (finalLength := finalLength)
    (finalBase := finalBase)
    (productFirstSmall := productFirstSmall)
    (productRoundSmall := productRoundSmall)
    (productNodes := productNodes)
    (productBase := productBase)
    (reconstructionBase := reconstructionBase)
    (comparisonBase := comparisonBase)
    (extractionLog := extractionLog)
    (positive := positive)
    (output := output)
    (extractionFirstSmall := extractionFirstSmall)
    (extractionRoundSmall := extractionRoundSmall)
    (extractionNodes := extractionNodes)
    (extractionBase := extractionBase)
    (setupParameters := setupParameters)
    (firstHelperQueries := firstHelperQueries)
    (secondHelperQueries := secondHelperQueries)
    (firstHelper := firstHelper)
    (secondHelper := secondHelper)
    (firstFits := firstFits)
    (secondFits := secondFits)
    (rawFirstConfig := rawFirstConfig)
    (rawSecondConfig := rawSecondConfig)
    (coefficients := coefficients)
    (nttRows := nttRows)
    (dimensions := dimensions)
    (radixLarge := radixLarge)
    (radixSmall := radixSmall)
    (enough := enough)
    (radix_eq := radix_eq)
    (count := count)
    (keyEnough := keyEnough)
    (keyMargin := keyMargin)
    (restricted := restricted)
    (rotations_eq := rotations_eq)
  apply le_trans split
  exact add_le_add covered le_rfl

/-- The caller-visible canonical PBS output reduces to the original native
arithmetic event and the existing canonical switching/extraction failure. -/
theorem charged_output_probability_le [Fintype Digest]
    (coefficients : c = cells) (nttRows : r = rows+1) (dimensions : (rows+1)+cells = n+1)
    (radixLarge : 1 < radix) (radixSmall : radix < q) (enough : q-1 < radix^d)
    (radix_eq : radix = 2^brBits) (count : traceRounds.count = dimension)
    (keyEnough : p.degree ≤ 2^first.heights p.tag)
    (keyMargin : 2*p.radius < Code.minDist (BlockCode.code p.domain p.degree 4 :
      Set (Fin (2^first.heights p.tag) → Fin 4 → ZMod q)))
    (restricted : ∀ keys : Fin (2*d) → Digest, CheckpointRecordScope.Scoped
      (fun tag => RecordedSourceCoherence.Shape Cfg (first.heights p.tag) tag = BinaryTree.Skeleton.perfect (first.heights tag))
      (PackedPBSFirstReconstruction.program length psi primitive (HonestControlKeySetup.withKeys family keys) inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst)))
    (rotations_eq : rotations = PublicBlindRotationLog.publicRotations (cells := cells) (lanes := 2) rfl traceRounds count stride publicInput)
    (shape : dimension ≤ 2^(cells+2)) :
    Pr{let returned ← (PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)) (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey))}[(PackedPBSJointSetupPublicOutput.wrong (q := q) (finalC := cells) (bits := bits) (d := d) (b := (2^2)) (c := c) (r := r) (k := k) (n := n) (front := p.front) (suffix := p.suffix) (m := p.degree) (queries := queries) (height := (first.heights p.tag)) (Input := Input) (Cfg := Cfg) (Response := Response) (Memory := Memory) (CommitMemory := CommitMemory) (FirstMessage := FirstMessage) (Message := Message) (length := length) (psi := psi) (primitive := primitive) (family := family) (inputs := inputs) (base := (PackedPBSBlindSourceParameters.nttBase p enc rawNTT)) (hs := (AmbientSourceGeometry.zero p enc rawHadamard)) (nodesEnough := nodesEnough) (radix := (radix : ZMod q)) (linearBase := (PackedPBSBlindSourceParameters.linearBase p enc rawFirst)) (Helper := ((Fin (∑ i, firstRepetitions i) → Digest) × FirstRetained)) (Selection := Selection) (Root := FirstRoot) (Data := Data) (SecondHelper := ((Fin (∑ i, secondRepetitions i) → Digest) × SecondRetained)) (SecondSelection := SecondSelection) (SecondRoot := SecondRoot) (SecondData := SecondData) (lanes := 2) (cells := cells) (rows := rows) (rounds := traceRounds.count) (AccResponse := AccResponse) (accFront := p.front) (accSuffix := p.suffix) (accM := p.degree) (accQueries := accQueries) (accHeight := (first.heights p.tag)) (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (monoK := monoK) (monoFront := p.front) (monoSuffix := p.suffix) (monoM := p.degree) (monoQueries := monoQueries) (monoHeight := (first.heights p.tag)) (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (zeroFront := p.front) (zeroSuffix := p.suffix) (zeroM := p.degree) (zeroQueries := zeroQueries) (zeroHeight := (first.heights p.tag)) (InputResponse := InputResponse) (InputCommitMemory := InputCommitMemory) (inputFront := inputFront) (inputSuffix := inputSuffix) (inputM := inputM) (inputQueries := inputQueries) (inputHeight := inputHeight) (FinalResponse := FinalResponse) (FinalCommitMemory := FinalCommitMemory) (finalD := finalD) (ProductResponse := ProductResponse) (ProductCommitMemory := ProductCommitMemory) (ReconstructionResponse := ReconstructionResponse) (ReconstructionCommitMemory := ReconstructionCommitMemory) (RetainedMemory := RetainedMemory) (FinalSelectionValue := FinalSelectionValue) (FinalRootValue := FinalRootValue) (FinalDataValue := FinalDataValue) (repetitions := repetitions) (dimension := dimension) (ExtractionResponse := ExtractionResponse) (ExtractionCommitMemory := ExtractionCommitMemory) (dummy := dummy) (first := (BlindSourceComparisonStage.fixed_sources p.tag first)) (second := (BlindSourceComparisonStage.fixed_sources p.tag second)) (secondBase := (PackedPBSBlindSourceParameters.linearBase p enc rawSecond)) (accumulators := accumulators) (accLength := (Nat.pow_add 2 cells 2).symm) (traceRounds := traceRounds) (stride := stride) (publicKey := publicKey) (publicInput := publicInput) (claimed := claimed) (behavior := (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (monoLength := (Nat.pow_add 2 cells 2).symm) (evaluations := evaluations) (monoBase := (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial)) (firstSmall := firstSmall) (roundSmall := roundSmall) (zeroNodesEnough := zeroNodesEnough) (rotations := rotations) (zeroBase := (PackedPBSBlindSourceParameters.productBase p enc rawProduct)) (inputReference := inputReference) (inputLength := inputLength) (inputSmall := inputSmall) (inputBase := inputBase) (finalFamily := finalFamily) (finalNodes := finalNodes) (finalLength := finalLength) (finalBase := finalBase) (productFirstSmall := productFirstSmall) (productRoundSmall := productRoundSmall) (productNodes := productNodes) (productBase := productBase) (reconstructionBase := reconstructionBase) (comparisonBase := comparisonBase) (extractionLog := extractionLog) (positive := positive) (output := output) (extractionFirstSmall := extractionFirstSmall) (extractionRoundSmall := extractionRoundSmall) (extractionNodes := extractionNodes) (extractionBase := extractionBase) (setupParameters := setupParameters) (controlParameters := (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl))) (controls := (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey)) (brBits := brBits) (shape := shape)) returned] ≤
      PackedPBSJointSetupExtractionHistoryProgram.charge (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)) (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey) +
        (Pr{let returned ← (PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)) (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey))}[(PackedPBSMonomialRiskTransport.Risk length psi primitive (HonestControlKeySetup.withKeys family returned.1.1.1.1) inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase p enc rawFirst)
      dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PackedPBSBlindSourceParameters.accumulatorFactory p enc traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed rawAccumulator) evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) traceRounds firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct)
      p.capacity p.radius p.capacity p.radius p.capacity (fun _ => p.radius) p.capacity p.radius
      (RectangularOwnedRequestSources.OriginalFalse enc dummy (RadixComparisonParameters.configure rawFirstConfig) (RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) p firstHelper) (RectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) p firstHelper firstFits queries firstHelperQueries) (RectangularSourceGeometry.radius p.radius firstHelper.radius))
      (RectangularOwnedRequestSources.OriginalFalse enc dummy (RadixComparisonParameters.configure rawSecondConfig) (RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) p secondHelper) (RectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) p secondHelper secondFits queries secondHelperQueries) (RectangularSourceGeometry.radius p.radius secondHelper.radius))
      returned.1.2.1.1.1.1.1) ∧ ¬(fun returned => CheckpointCollision.Bad (AmbientMatrixSource.Shape (BlindSourceComparisonStage.fixed_sources p.tag first).heights) ((PackedPBSJointSetupExtraction.finalState (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase) returned)) returned] +
         Pr{let returned ← (PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)) (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey))}[(RetainedCanonicalOutput.Wrong (fun (previous : (PackedPBSJointSetupIncrement.JointResult (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase)) (memory : Memory) => KeySwitchPaddedExtraction.stage (extractionBase memory) (AmbientSourceGeometry.zero p enc rawHadamard).encoding finalFamily positive (fun _ => PackedPBSKeySwitchExtraction.endpoint (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) finalBase productBase reconstructionBase comparisonBase (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm extractionLog previous.2) (fun _ => output) extractionFirstSmall extractionRoundSmall extractionNodes) bits shape publicKey.switching output (fun previous : (PackedPBSJointSetupIncrement.JointResult (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase) => PackedPBSKeySwitchExtraction.endpoint (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) finalBase productBase reconstructionBase comparisonBase (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm extractionLog previous.2)) returned ∧ ¬(fun returned => CheckpointCollision.Bad (AmbientMatrixSource.Shape (BlindSourceComparisonStage.fixed_sources p.tag first).heights) ((PackedPBSJointSetupExtraction.finalState (bits := bits) length psi primitive family inputs (PackedPBSBlindSourceParameters.nttBase p enc rawNTT) (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough (radix : ZMod q) (PackedPBSBlindSourceParameters.linearBase p enc rawFirst) dummy (BlindSourceComparisonStage.fixed_sources p.tag first) (BlindSourceComparisonStage.fixed_sources p.tag second) (PackedPBSBlindSourceParameters.linearBase p enc rawSecond) accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq (Nat.pow_add 2 cells 2).symm) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory))) (Nat.pow_add 2 cells 2).symm evaluations (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial) firstSmall roundSmall zeroNodesEnough rotations (PackedPBSBlindSourceParameters.productBase p enc rawProduct) (Nat.pow_add 2 cells 2).symm inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase) returned)) returned]) := by
  have split := PackedPBSJointSetupPublicOutput.charged_probability_le (bits := bits)
    (brBits := brBits)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (base := (PackedPBSBlindSourceParameters.nttBase p enc rawNTT))
    (hs := (AmbientSourceGeometry.zero p enc rawHadamard))
    (nodesEnough := nodesEnough)
    (radix := (radix : ZMod q))
    (linearBase := (PackedPBSBlindSourceParameters.linearBase p enc rawFirst))
    (dummy := dummy)
    (first := (BlindSourceComparisonStage.fixed_sources p.tag first))
    (second := (BlindSourceComparisonStage.fixed_sources p.tag second))
    (secondBase := (PackedPBSBlindSourceParameters.linearBase p enc rawSecond))
    (accumulators := accumulators)
    (accLength := (Nat.pow_add 2 cells 2).symm)
    (traceRounds := traceRounds)
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (claimed := claimed)
    (behavior := (fun memory => AmbientSourceGeometry.accumulator p enc (rawAccumulator memory)))
    (monoLength := (Nat.pow_add 2 cells 2).symm)
    (evaluations := evaluations)
    (monoBase := (PackedPBSBlindSourceParameters.nttBase p enc rawMonomial))
    (firstSmall := firstSmall)
    (roundSmall := roundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (zeroBase := (PackedPBSBlindSourceParameters.productBase p enc rawProduct))
    (inputReference := inputReference)
    (inputLength := inputLength)
    (inputSmall := inputSmall)
    (inputBase := inputBase)
    (finalFamily := finalFamily)
    (finalNodes := finalNodes)
    (finalLength := finalLength)
    (finalBase := finalBase)
    (productFirstSmall := productFirstSmall)
    (productRoundSmall := productRoundSmall)
    (productNodes := productNodes)
    (productBase := productBase)
    (reconstructionBase := reconstructionBase)
    (comparisonBase := comparisonBase)
    (extractionLog := extractionLog)
    (positive := positive)
    (output := output)
    (extractionFirstSmall := extractionFirstSmall)
    (extractionRoundSmall := extractionRoundSmall)
    (extractionNodes := extractionNodes)
    (extractionBase := extractionBase)
    (setupParameters := setupParameters)
    (controlParameters := (PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) (BlindSourceComparisonStage.fixed_sources p.tag first) p.capacity p.radius (fun _ => rfl)))
    (controls := (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey))
    (restricted := restricted)
    (shape := shape)
  have covered := safe_probability_le (bits := bits)
    (first := first)
    (second := second)
    (p := p)
    (enc := enc)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (rawNTT := rawNTT)
    (rawHadamard := rawHadamard)
    (nodesEnough := nodesEnough)
    (radix := radix)
    (rawFirst := rawFirst)
    (rawSecond := rawSecond)
    (dummy := dummy)
    (accumulators := accumulators)
    (traceRounds := traceRounds)
    (claimed := claimed)
    (rawAccumulator := rawAccumulator)
    (evaluations := evaluations)
    (rawMonomial := rawMonomial)
    (firstSmall := firstSmall)
    (roundSmall := roundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (rawProduct := rawProduct)
    (brBits := brBits)
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (inputReference := inputReference)
    (inputLength := inputLength)
    (inputSmall := inputSmall)
    (inputBase := inputBase)
    (finalFamily := finalFamily)
    (finalNodes := finalNodes)
    (finalLength := finalLength)
    (finalBase := finalBase)
    (productFirstSmall := productFirstSmall)
    (productRoundSmall := productRoundSmall)
    (productNodes := productNodes)
    (productBase := productBase)
    (reconstructionBase := reconstructionBase)
    (comparisonBase := comparisonBase)
    (extractionLog := extractionLog)
    (positive := positive)
    (output := output)
    (extractionFirstSmall := extractionFirstSmall)
    (extractionRoundSmall := extractionRoundSmall)
    (extractionNodes := extractionNodes)
    (extractionBase := extractionBase)
    (setupParameters := setupParameters)
    (firstHelperQueries := firstHelperQueries)
    (secondHelperQueries := secondHelperQueries)
    (firstHelper := firstHelper)
    (secondHelper := secondHelper)
    (firstFits := firstFits)
    (secondFits := secondFits)
    (rawFirstConfig := rawFirstConfig)
    (rawSecondConfig := rawSecondConfig)
    (coefficients := coefficients)
    (nttRows := nttRows)
    (dimensions := dimensions)
    (radixLarge := radixLarge)
    (radixSmall := radixSmall)
    (enough := enough)
    (radix_eq := radix_eq)
    (count := count)
    (keyEnough := keyEnough)
    (keyMargin := keyMargin)
    (restricted := restricted)
    (rotations_eq := rotations_eq)
  apply le_trans split
  exact add_le_add le_rfl (add_le_add covered le_rfl)


end
end FormalProof4FHE.HasteBoots.PackedPBSBlindFactoryFullRisk
