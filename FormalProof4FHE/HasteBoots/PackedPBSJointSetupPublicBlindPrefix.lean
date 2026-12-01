module
public import FormalProof4FHE.HasteBoots.PackedPBSKeySwitchExtraction
public import FormalProof4FHE.HasteBoots.RetainedExtractionHistory
public import FormalProof4FHE.HasteBoots.PackedPBSKeySwitchExtractionHistory
public import FormalProof4FHE.HasteBoots.PackedPBSReachedKeySwitch
public import FormalProof4FHE.HasteBoots.CheckpointHistoryChain
public import FormalProof4FHE.HasteBoots.PackedPBSExtractionFrame
public import FormalProof4FHE.HasteBoots.PackedPBSKeySwitchComparisonsHistory
public import FormalProof4FHE.HasteBoots.PackedPBSExtractionNTT
public import FormalProof4FHE.HasteBoots.ExecutedExtractionNTTLink
public import FormalProof4FHE.HasteBoots.PackedPBSExtractionSemantics
public import FormalProof4FHE.HasteBoots.PackedPBSHonestIncrementEvents
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupIncrement
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtraction
public import FormalProof4FHE.HasteBoots.RetainedExtractionAssembly
public import FormalProof4FHE.HasteBoots.PackedPBSExtractionErasure
public import FormalProof4FHE.HasteBoots.DependentStageContinuationProjection
public import FormalProof4FHE.HasteBoots.RetainedPaddedExtractionProjection
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupIncrementHistoryProgram
public import FormalProof4FHE.HasteBoots.PackedPBSPublicExtractionEndpointAtLog
public import FormalProof4FHE.HasteBoots.CanonicalPBS
public import FormalProof4FHE.HasteBoots.RetainedCanonicalOutput
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtractionHistoryProgram
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicOutput
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupBlindSafety
@[expose] public section

/-! The remaining safe public blind-claim event supplies an accepted,
authentication-safe original blind-rotation prefix on the literal full return.
No detached earlier execution or conditional probability premise is used. -/
namespace FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicBlindPrefix
open OracleSpec OracleComp
open PackedPBSKeySwitchExtraction
open NativeRootMessage (Digest)
open PackedPBSSecondComparisons (sharedScheme)
noncomputable section
attribute [local irreducible] MonadAttach.support SelectedNTT.known SelectedNTT.ntt Frame.comparison
attribute [local irreducible] AcceptedKeySwitchNTT.sourceFamily
attribute [local irreducible] PaddedPublicZeroCheck.witness
variable {q finalC bits d b c r k n front suffix m queries height : ℕ} [Fact q.Prime]
  {Input Cfg Response Memory CommitMemory FirstMessage Message : Type}
  [DecidableEq Input] [DecidableEq Digest] [SampleableType Digest]
  [SampleableType (Fin k → Fin r → ZMod q)] [SampleableType (Fin b → ZMod q)]
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^front) b)]
  [SampleableType (Fin queries → Fin (2^height))]
  [SampleableType (PackedZeroReduction.Points (ZMod q) n b)] [SampleableType (Fin b → Fin b → ZMod q)]

variable (length : 2^c*b = 2^(finalC+2)) (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^((finalC+2)+1)))
  (family : PackedPBSOriginalReferences.Family (2*d)) (inputs : PackedPBSDecompositionReferences.Inputs)
  (base : Fin (2*d+1) → Memory → AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    b c r k front suffix m queries height)
  (hs : AuthenticatedZeroCheck.Scheme (ZMod q) (PBSHadamard.Factor (2*d)) (PBSHadamard.Term (2*d))
    FirstMessage Message Input Digest Cfg Response Memory CommitMemory b n front suffix m queries height)
  (nodesEnough : 2*b ≤ q) (radix : ZMod q)
  (linearBase : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2*d+2) b front suffix m queries height)

variable {Helper Selection Root Data : Type}

variable {SecondHelper SecondSelection SecondRoot SecondData : Type}


variable {lanes cells rows rounds : ℕ}

variable {AccResponse : Type} {accFront accSuffix accM accQueries accHeight : ℕ}
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^accFront) (2^lanes))]
  [SampleableType (Fin accQueries → Fin (2^accHeight))]


variable {MonoResponse MonoCommitMemory : Type} {monoK monoFront monoSuffix monoM monoQueries monoHeight : ℕ}
  [SampleableType (Fin monoK → Fin (rows+1) → ZMod q)] [SampleableType (Fin (2^lanes) → ZMod q)]
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^monoFront) (2^lanes))]
  [SampleableType (Fin monoQueries → Fin (2^monoHeight))]

variable {ZeroResponse ZeroCommitMemory : Type} {zeroFront zeroSuffix zeroM zeroQueries zeroHeight : ℕ}

  [SampleableType (PackedZeroReduction.Points (ZMod q) (cells+rows) (2^lanes))]
  [SampleableType (Fin (2^lanes) → Fin (2^lanes) → ZMod q)]

  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^zeroFront) (2^lanes))]
  [SampleableType (Fin zeroQueries → Fin (2^zeroHeight))]

variable {InputResponse InputCommitMemory : Type} {inputFront inputSuffix inputM inputQueries inputHeight : ℕ}

  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^inputFront) 4)]
  [SampleableType (Fin inputQueries → Fin (2^inputHeight))]

variable {FinalResponse FinalCommitMemory : Type} {finalD : ℕ}
  [SampleableType (Fin 4 → Fin 1 → ZMod q)] [SampleableType (Fin 4 → ZMod q)]

variable {ProductResponse ProductCommitMemory : Type}
  [SampleableType (PackedZeroReduction.Points (ZMod q) finalC 4)]
  [SampleableType (Fin 4 → Fin 4 → ZMod q)]

variable {ReconstructionResponse ReconstructionCommitMemory : Type}

variable {RetainedMemory FinalSelectionValue FinalRootValue FinalDataValue : Type}
  {repetitions : Fin finalD → ℕ}

variable {dimension : ℕ} {ExtractionResponse ExtractionCommitMemory : Type}

variable (dummy : Digest) (first : PackedPBSComparisonStage.Scheme Cfg Input Memory Helper (PackedPBSKeySwitchReconstruction.ComparisonReturn (Selection := Selection) (Root := Root) (Data := Data) (Memory := Memory)) d)
    (second : PackedPBSComparisonStage.Scheme Cfg Input Memory SecondHelper (SecondSelection × ShortCircuitSequence.Outcome SecondRoot SecondData Memory) d)
    (secondBase : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
      (2*d+2) b front suffix m queries height)
    (accumulators : Fin 4 → NativeGoldParameterStore.Reference) (accLength : 2^cells*(2^lanes) = 2^(finalC+2))
    (traceRounds : PackedAccumulatorTrace.Rounds rows) (brBits stride : ℕ)
    (publicKey : NativePBS.PublicKey q (2^(finalC+2)) dimension d finalD)
    (publicInput : NativePBS.Inputs q dimension)
    (claimed : NativeBlindRotation.Cipher q (2^(finalC+2)))
    (behavior : Memory → (AmbientAccumulator.Scheme (ZMod q) Input Digest Cfg AccResponse Memory Memory
  (2^lanes) cells rows accFront accSuffix accM accQueries accHeight))
    (monoLength : 2^cells*(2^lanes) = 2^(finalC+2)) (evaluations : PackedPBSMonomialReferences.Evaluations)
    (monoBase : Bool → Memory → (AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg MonoResponse Memory MonoCommitMemory
  (2^lanes) cells (rows+1) monoK monoFront monoSuffix monoM monoQueries monoHeight))
    (firstSmall : (2*(2^lanes)-1)*2+1 ≤ q) (roundSmall : (2*(2^lanes)-1)*3+1 ≤ q)
    (zeroNodesEnough : 2*(2^lanes) ≤ (2*(2^lanes)-1)*2+1)
    (rotations : Fin rounds → Fin (2*(2^(cells+lanes)))) (zeroBase : Memory → (AuthenticatedPublicZeroCheck.Scheme (ZMod q) Bool Unit Bool
  (Fin (2^lanes) → Fin ((2*(2^lanes)-1)*2+1) → ZMod q) (Fin ((2*(2^lanes)-1)*3+1) → ZMod q)
  Input Digest Cfg ZeroResponse Memory ZeroCommitMemory (2^lanes) (cells+rows) zeroFront zeroSuffix zeroM zeroQueries zeroHeight))
     (inputReference : NativeGoldParameterStore.Reference)
    (inputLength : 2^finalC*4 = 2^(finalC+2)) (inputSmall : 2*4 ≤ q) (inputBase : Memory → (AmbientKnownInput.Scheme (ZMod q) Input Digest Cfg InputResponse Memory InputCommitMemory
  4 (1+finalC) inputFront inputSuffix inputM inputQueries inputHeight))
    (finalFamily : PackedPBSOriginalReferences.Family finalD) (finalNodes : 2*4 ≤ q)
    (finalLength : 2^finalC*4 = 2^(finalC+2))
    (finalBase : Fin (finalD+1) → Memory → PaddedNTT.Scheme (ZMod q) Input Digest Cfg FinalResponse Memory FinalCommitMemory first.heights 4 finalC 1 4)
    [∀ index memory side, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((finalBase index memory).code side).front) 4)]
    [∀ index memory side, SampleableType (Fin ((finalBase index memory).code side).queries → Fin (2^first.heights ((finalBase index memory).tag side)))]
    (productFirstSmall : (2*4-1)*2+1 ≤ q) (productRoundSmall : (2*4-1)*3+1 ≤ q)
    (productNodes : 2*4 ≤ (2*4-1)*2+1)
    (productBase : Memory → KeySwitchPaddedProduct.Scheme (q := q) (d := finalD) (b := 4) (n := finalC)
      (Input := Input) (Cfg := Cfg) (Response := ProductResponse) (Memory := Memory) (CommitMemory := ProductCommitMemory) (heights := first.heights))
    [∀ memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((productBase memory).code factor).front) 4)]
    [∀ memory factor, SampleableType (Fin ((productBase memory).code factor).queries → Fin (2^first.heights ((productBase memory).tag factor)))]
    (reconstructionBase : Memory → PaddedLinear.Scheme (ZMod q) Input Digest Cfg ReconstructionResponse Memory ReconstructionCommitMemory first.heights (2*finalD+2) 4 (1+finalC))
    [∀ memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((reconstructionBase memory).code factor).front) 4)]
    [∀ memory factor, SampleableType (Fin ((reconstructionBase memory).code factor).queries → Fin (2^first.heights ((reconstructionBase memory).tag factor)))]
    (comparisonBase : (memory : Memory) → PackedPBSComparisonStage.Scheme Cfg Input Memory ((fun (_ : Memory) => (Fin (∑ i, repetitions i) → Digest) × RetainedMemory) memory) ((fun memory => (fun (_ : Memory) => FinalSelectionValue) memory × ShortCircuitSequence.Outcome ((fun (_ : Memory) => FinalRootValue) memory) ((fun (_ : Memory) => FinalDataValue) memory) Memory) memory) finalD)
    (extractionLog : finalC+2 = (finalC+2)) (positive : 0 < dimension)
    (output : NativePublic.Ciphertext q dimension)
    (extractionFirstSmall : (2*(2^2)-1)*2+1 ≤ q)
    (extractionRoundSmall : (2*(2^2)-1)*3+1 ≤ q)
    (extractionNodes : 2*(2^2) ≤ (2*(2^2)-1)*2+1)
    (extractionBase : Memory → KeySwitchPaddedExtraction.Scheme (q := q) (c := finalC) (lanes := 2)
      (Input := Input) (Cfg := Cfg) (Response := ExtractionResponse) (Memory := Memory)
      (CommitMemory := ExtractionCommitMemory) (heights := first.heights))
    [extractionTestSampler : ∀ memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((extractionBase memory).code factor).front) (2^2))]
    [extractionQuerySampler : ∀ memory factor, SampleableType (Fin ((extractionBase memory).code factor).queries → Fin (2^first.heights ((extractionBase memory).tag factor)))]





variable (setupParameters : Fin finalD → RecordedPaddedSource.Parameters (ZMod q) Cfg first.heights 4)
    (controlParameters : Fin (2*d) → RecordedPaddedSource.Parameters (ZMod q) Cfg first.heights (2^lanes))
    (controls : HonestControlKeyTable.Controls (q := q) (cells := cells) (lanes := lanes) (rows := rows) (levels := d))





/-- A safe accepted wrong public claim retains the actual accepted and safe
monomial verifier and NTT prefix, with the original public claim unchanged. -/
theorem wrong_claim_safe_reached
    (returned : PackedPBSJointSetupIncrement.ExecutionResult (PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq accLength) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2)) claimed behavior) monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters controlParameters controls))
    (supported : returned ∈ support (PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq accLength) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2)) claimed behavior) monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters controlParameters controls))
    (event : (PackedPBSJointSetupPublicOutput.wrongClaim (brBits := brBits) (q := q) (finalC := finalC) (bits := bits) (d := d) (b := b) (c := c) (r := r) (k := k) (n := n) (front := front) (suffix := suffix) (m := m) (queries := queries) (height := height) (Input := Input) (Cfg := Cfg) (Response := Response) (Memory := Memory) (CommitMemory := CommitMemory) (FirstMessage := FirstMessage) (Message := Message) (length := length) (psi := psi) (primitive := primitive) (family := family) (inputs := inputs) (base := base) (hs := hs) (nodesEnough := nodesEnough) (radix := radix) (linearBase := linearBase) (Helper := Helper) (Selection := Selection) (Root := Root) (Data := Data) (SecondHelper := SecondHelper) (SecondSelection := SecondSelection) (SecondRoot := SecondRoot) (SecondData := SecondData) (lanes := lanes) (cells := cells) (rows := rows) (rounds := rounds) (AccResponse := AccResponse) (accFront := accFront) (accSuffix := accSuffix) (accM := accM) (accQueries := accQueries) (accHeight := accHeight) (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (monoK := monoK) (monoFront := monoFront) (monoSuffix := monoSuffix) (monoM := monoM) (monoQueries := monoQueries) (monoHeight := monoHeight) (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (zeroFront := zeroFront) (zeroSuffix := zeroSuffix) (zeroM := zeroM) (zeroQueries := zeroQueries) (zeroHeight := zeroHeight) (InputResponse := InputResponse) (InputCommitMemory := InputCommitMemory) (inputFront := inputFront) (inputSuffix := inputSuffix) (inputM := inputM) (inputQueries := inputQueries) (inputHeight := inputHeight) (FinalResponse := FinalResponse) (FinalCommitMemory := FinalCommitMemory) (finalD := finalD) (ProductResponse := ProductResponse) (ProductCommitMemory := ProductCommitMemory) (ReconstructionResponse := ReconstructionResponse) (ReconstructionCommitMemory := ReconstructionCommitMemory) (RetainedMemory := RetainedMemory) (FinalSelectionValue := FinalSelectionValue) (FinalRootValue := FinalRootValue) (FinalDataValue := FinalDataValue) (repetitions := repetitions) (dimension := dimension) (ExtractionResponse := ExtractionResponse) (ExtractionCommitMemory := ExtractionCommitMemory) (dummy := dummy) (first := first) (second := second) (secondBase := secondBase) (accumulators := accumulators) (accLength := accLength) (traceRounds := traceRounds) (stride := stride) (publicKey := publicKey) (publicInput := publicInput) (claimed := claimed) (behavior := behavior) (monoLength := monoLength) (evaluations := evaluations) (monoBase := monoBase) (firstSmall := firstSmall) (roundSmall := roundSmall) (zeroNodesEnough := zeroNodesEnough) (rotations := rotations) (zeroBase := zeroBase) (inputReference := inputReference) (inputLength := inputLength) (inputSmall := inputSmall) (inputBase := inputBase) (finalFamily := finalFamily) (finalNodes := finalNodes) (finalLength := finalLength) (finalBase := finalBase) (productFirstSmall := productFirstSmall) (productRoundSmall := productRoundSmall) (productNodes := productNodes) (productBase := productBase) (reconstructionBase := reconstructionBase) (comparisonBase := comparisonBase) (extractionLog := extractionLog) (positive := positive) (output := output) (extractionFirstSmall := extractionFirstSmall) (extractionRoundSmall := extractionRoundSmall) (extractionNodes := extractionNodes) (extractionBase := extractionBase) (setupParameters := setupParameters) (controlParameters := controlParameters) (controls := controls) (returned := returned)))
    (clear : ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights) (PackedPBSJointSetupExtraction.finalState (bits := bits) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq accLength) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2)) claimed behavior) monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase returned)) :
    ∃ ntts product,
      returned.1.2.1.1.1.1.1.1.2 = some ntts ∧
      returned.1.2.1.1.1.1.1.2 = some product ∧
      AmbientPublicZeroCheck.accepted product.2.1 = true ∧
      ((returned.1.2.1.1.1.1.1.1.1,some ntts),some product) ∈ support
        (PackedPBSMonomialProduct.witness length psi primitive (HonestControlKeySetup.withKeys family returned.1.1.1.1) inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq accLength) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2)) claimed behavior) monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase returned.1.1.2.2) ∧
      ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights) product.2.2 ∧
      claimed ≠ (NativeBlindRotation.run brBits (NativePBS.controls publicKey (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2)) (NativePBS.initial (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2))) := by
  rcases event with ⟨⟨child,present,_⟩,incorrect⟩
  have same : returned = (returned.1,some child) := Prod.ext rfl present
  have actual : (returned.1,some child) ∈ support (PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq accLength) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2)) claimed behavior) monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters controlParameters controls) := by
    simpa only [← same] using supported
  have safePair : ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights)
      (PackedPBSJointSetupExtraction.finalState (bits := bits) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq accLength) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2)) claimed behavior) monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase (returned.1,some child)) := by
    simpa only [← same] using clear
  obtain ⟨ntts,product,nttPresent,productPresent,passed,executed,safeProduct⟩ :=
    PackedPBSJointSetupBlindSafety.monomial_reached_safe (bits := bits) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators (PublicAccumulatorLog.factory (PublicAccumulatorLog.exponent_eq accLength) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2)) claimed behavior) monoLength evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase
      publicKey.switching setupParameters controlParameters controls returned.1 child actual safePair
  exact ⟨ntts,product,nttPresent,productPresent,passed,executed,safeProduct,incorrect⟩

end
end FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicBlindPrefix
