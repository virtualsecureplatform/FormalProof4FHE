module
public import FormalProof4FHE.HasteBoots.CanonicalPBSApplicationKnowledge
public import FormalProof4FHE.HasteBoots.ConstructedGoldPBSOutputBound
public import FormalProof4FHE.HasteBoots.ConstructedGoldPBSRecordingScope
@[expose] public section

/-! Complete constructed Gold PBS bound with verifier-owned checkpoint
instrumentation. Private/hash callbacks derive the prefix recording scope;
no recording-scope or numerical security certificate is supplied. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPBSScopedOutputBound
open OracleSpec OracleComp BinaryTree Matrix MerkleTreeMultiExtractability
open NativeRootMessage (Digest)
open scoped Classical BigOperators
open InteractiveAuthenticatedOpening RectangularVariableWidthOpening
open PaddedMixedWidthLookupOpeningFamily MixedWidthSharedLookupPCSAlgebra
noncomputable section
attribute [local irreducible] MonadAttach.support
open NativeFields (Goldilocks goldilocksModulus)
open ConstructedGoldSourceDescriptor (Configuration heights)
local instance : CharP NativeExtensionFields.Goldilocks3 goldilocksModulus :=
  charP_of_injective_algebraMap (algebraMap Goldilocks NativeExtensionFields.Goldilocks3).injective goldilocksModulus
local instance : SampleableType Goldilocks := SampleableType.ofFintype _
local instance : SampleableType NativeExtensionFields.Goldilocks3 := SampleableType.ofFintype _
local instance : SampleableType Digest := SampleableType.ofFintype _

variable (bundle : ClassicalGoldRoleBundle.Bundle) {Input Response Memory CommitMemory : Type}
  [DecidableEq Input] [DecidableEq Digest]

variable {P : Type} [Field P] [Algebra (ZMod goldilocksModulus) P] [Fintype P] [DecidableEq P]

  [SampleableType ((Fin (2^(ConstructedGoldPBSRates.source bundle).front) × Fin 4) → P)]

variable {LookupMessage LookupResponse HelperMemory : Type}

variable {SecondLookupMessage SecondLookupResponse SecondHelperMemory : Type}

variable {AccResponse AccP : Type}
  [Field AccP] [Algebra (ZMod goldilocksModulus) AccP] [Fintype AccP] [DecidableEq AccP]

  [SampleableType ((Fin (2^(ConstructedGoldPBSRates.source bundle).front) × Fin (2^2)) → AccP)]

variable {MonoResponse MonoCommitMemory : Type}

variable {ZeroResponse ZeroCommitMemory : Type}

variable {MonoP ZeroP : Type}
  [Field MonoP] [Algebra (ZMod goldilocksModulus) MonoP] [Fintype MonoP] [DecidableEq MonoP]
  [Field ZeroP] [Algebra (ZMod goldilocksModulus) ZeroP] [Fintype ZeroP] [DecidableEq ZeroP]

  [SampleableType ((Fin (2^(ConstructedGoldPBSRates.source bundle).front) × Fin (2^2)) → MonoP)]
  [SampleableType ((Fin (2^(ConstructedGoldPBSRates.source bundle).front) × Fin (2^2)) → ZeroP)]

variable {InputResponse InputCommitMemory : Type}

variable {InputP : Type} [nativeInstance72 : Field InputP] [nativeInstance73 : Algebra (ZMod goldilocksModulus) InputP] [nativeInstance74 : Fintype InputP] [nativeInstance75 : DecidableEq InputP]
  [nativeInstance76 : SampleableType ((Fin (2^(ConstructedGoldPBSRates.finalSource bundle).front) × Fin 4) → InputP)]

variable {FinalResponse FinalCommitMemory FinalP : Type}
  [nativeInstance77 : Field FinalP] [nativeInstance78 : Algebra (ZMod goldilocksModulus) FinalP] [nativeInstance79 : Fintype FinalP] [nativeInstance80 : DecidableEq FinalP]

variable {ProductResponse ProductCommitMemory ProductP : Type}
  [nativeInstance84 : Field ProductP] [nativeInstance85 : Algebra (ZMod goldilocksModulus) ProductP] [nativeInstance86 : Fintype ProductP] [nativeInstance87 : DecidableEq ProductP]

variable {ReconstructionResponse ReconstructionCommitMemory ReconstructionP : Type}
  [nativeInstance92 : Field ReconstructionP] [nativeInstance93 : Algebra (ZMod goldilocksModulus) ReconstructionP] [nativeInstance94 : Fintype ReconstructionP] [nativeInstance95 : DecidableEq ReconstructionP]

variable {CompareMessage CompareHelperMemory CompareResponse : Type}

variable {ExtractionResponse ExtractionCommitMemory ExtractionK : Type}
    [Field ExtractionK] [Algebra (ZMod goldilocksModulus) ExtractionK] [Fintype ExtractionK] [DecidableEq ExtractionK]

variable

    (stride : ℕ)
    (publicKey : NativePBS.PublicKey goldilocksModulus (2^(8+2)) 728 8 13)
    (publicInput : NativePBS.Inputs goldilocksModulus 728)
    (claimed : NativeBlindRotation.Cipher goldilocksModulus (2^(8+2)))

    (enc : MerkleOracle.Encoding Input Digest (List (ZMod goldilocksModulus)))

    (psi : ZMod goldilocksModulus)
    (primitive : IsPrimitiveRoot psi (2^((8+2)+1)))
    (family : PackedPBSOriginalReferences.Family (2*8))
    (inputs : PackedPBSDecompositionReferences.Inputs)
    (rawNTT : Fin (2*8+1) → Memory → AuthenticatedNTT.Scheme (ZMod goldilocksModulus) Input Digest Configuration Response Memory CommitMemory
    (2^2) 8 11 4 (ConstructedGoldPBSRates.source bundle).front (ConstructedGoldPBSRates.source bundle).suffix (ConstructedGoldPBSRates.source bundle).degree (ConstructedGoldPBSRates.sourceQueries bundle) (heights (ConstructedGoldPBSRates.source bundle).tag))

    (rawHadamard : AuthenticatedZeroCheck.Scheme (ZMod goldilocksModulus) (PBSHadamard.Factor (2*8)) (PBSHadamard.Term (2*8))
    (Fin (2^2) → Fin ((2*(2^2)-1)*2+1) → ZMod goldilocksModulus) (Fin ((2*(2^2)-1)*3+1) → ZMod goldilocksModulus) Input Digest Configuration Response Memory CommitMemory (2^2) 18 (ConstructedGoldPBSRates.source bundle).front (ConstructedGoldPBSRates.source bundle).suffix (ConstructedGoldPBSRates.source bundle).degree (ConstructedGoldPBSRates.sourceQueries bundle) (heights (ConstructedGoldPBSRates.source bundle).tag))

    (rawFirst : Memory → AuthenticatedLinear.Scheme (ZMod goldilocksModulus) Input Digest Configuration Response Memory CommitMemory
    (2*8+2) (2^2) (ConstructedGoldPBSRates.source bundle).front (ConstructedGoldPBSRates.source bundle).suffix (ConstructedGoldPBSRates.source bundle).degree (ConstructedGoldPBSRates.sourceQueries bundle) (heights (ConstructedGoldPBSRates.source bundle).tag))
    (nativeBasis : Module.Basis (Fin (2^2)) (ZMod goldilocksModulus) P)
    (dummy : Digest)

    (rawConfig : RectangularRequestLookup.Parameters (ZMod goldilocksModulus) NativeExtensionFields.Goldilocks3 LookupMessage Memory Configuration Input Digest Memory HelperMemory
      3 1 2 ((ConstructedGoldPBSRates.source bundle).front+(ConstructedGoldPBSRates.source bundle).suffix) (2*8+1) 8 (fun _ => 3) (fun _ => 256*2) (fun _ : Fin 8 => 1) .full)

    (fallback : Packet (ZMod goldilocksModulus) NativeExtensionFields.Goldilocks3 (3 + 1) (2*8+1) (2 + ((ConstructedGoldPBSRates.source bundle).front+(ConstructedGoldPBSRates.source bundle).suffix)) (∑ i, (fun _ : Fin 8 => 1) i))
    (behavior : RectangularStagedSharedLookup.Emission (2*8+1) (∑ i, (fun _ : Fin 8 => 1) i) Digest Memory (RequestLookupPairMiddle.Memory NativeExtensionFields.Goldilocks3 HelperMemory (fun _ : Fin 8 => 1)) →
      RectangularSharedLookupPCS.Selection (ZMod goldilocksModulus) NativeExtensionFields.Goldilocks3 Memory (3 + 1) (2*8+1) (∑ i, (fun _ : Fin 8 => 1) i) (2 + ((ConstructedGoldPBSRates.source bundle).front+(ConstructedGoldPBSRates.source bundle).suffix)) →
      (root : Root (2*8+1) (∑ i, (fun _ : Fin 8 => 1) i)) → Protocol (ZMod goldilocksModulus) Input Digest Configuration LookupResponse Memory (packedWidth (3 + 1) (3 + 0)) (RectangularSourceGeometry.symbolWidth (count := (2*8+1)) (repetitions := (∑ i, (fun _ : Fin 8 => 1) i)) 4 4) heights (RectangularSourceGeometry.tag (count := (2*8+1)) (repetitions := (∑ i, (fun _ : Fin 8 => 1) i)) (ConstructedGoldPBSRates.source bundle).tag (ConstructedGoldPBSRates.helper bundle).tag) (layout (RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*8+1)) (repetitions := (∑ i, (fun _ : Fin 8 => 1) i)) (ConstructedGoldPBSRates.source bundle) (ConstructedGoldPBSRates.helper bundle) (ConstructedGoldBlindLookupGeometry.fits bundle (NativeBrakedownCalibration.radius .goldilocks .source) (NativeBrakedownCalibration.radius .goldilocks .helper)) (ConstructedGoldPBSRates.sourceQueries bundle) (ConstructedGoldPBSRates.helperQueries bundle))) root)

    (build : RectangularStagedSharedLookup.SourceEmission (2*8+1) Digest Memory → RequestLookupPairs.Vector NativeExtensionFields.Goldilocks3 (fun _ : Fin 8 => 1) →
      OracleComp (SharedSequence.Shared Configuration Input Digest) (RectangularStagedSharedLookup.HelperEmission (∑ i, (fun _ : Fin 8 => 1) i) Digest HelperMemory))

    (rawSecondConfig : RectangularRequestLookup.Parameters (ZMod goldilocksModulus) NativeExtensionFields.Goldilocks3 SecondLookupMessage Memory Configuration Input Digest Memory SecondHelperMemory
      3 1 2 ((ConstructedGoldPBSRates.source bundle).front+(ConstructedGoldPBSRates.source bundle).suffix) (2*8+1) 8 (fun _ => 3) (fun _ => 256*2) (fun _ : Fin 8 => 1) .full)

    (secondFallback : Packet (ZMod goldilocksModulus) NativeExtensionFields.Goldilocks3 (3 + 1) (2*8+1) (2 + ((ConstructedGoldPBSRates.source bundle).front+(ConstructedGoldPBSRates.source bundle).suffix)) (∑ i, (fun _ : Fin 8 => 1) i))
    (secondBehavior : RectangularStagedSharedLookup.Emission (2*8+1) (∑ i, (fun _ : Fin 8 => 1) i) Digest Memory (RequestLookupPairMiddle.Memory NativeExtensionFields.Goldilocks3 SecondHelperMemory (fun _ : Fin 8 => 1)) →
      RectangularSharedLookupPCS.Selection (ZMod goldilocksModulus) NativeExtensionFields.Goldilocks3 Memory (3 + 1) (2*8+1) (∑ i, (fun _ : Fin 8 => 1) i) (2 + ((ConstructedGoldPBSRates.source bundle).front+(ConstructedGoldPBSRates.source bundle).suffix)) →
      (root : Root (2*8+1) (∑ i, (fun _ : Fin 8 => 1) i)) → Protocol (ZMod goldilocksModulus) Input Digest Configuration SecondLookupResponse Memory (packedWidth (3 + 1) (3 + 0)) (RectangularSourceGeometry.symbolWidth (count := (2*8+1)) (repetitions := (∑ i, (fun _ : Fin 8 => 1) i)) 4 4) heights (RectangularSourceGeometry.tag (count := (2*8+1)) (repetitions := (∑ i, (fun _ : Fin 8 => 1) i)) (ConstructedGoldPBSRates.source bundle).tag (ConstructedGoldPBSRates.helper bundle).tag) (layout (RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*8+1)) (repetitions := (∑ i, (fun _ : Fin 8 => 1) i)) (ConstructedGoldPBSRates.source bundle) (ConstructedGoldPBSRates.helper bundle) (ConstructedGoldBlindLookupGeometry.fits bundle (NativeBrakedownCalibration.radius .goldilocks .source) (NativeBrakedownCalibration.radius .goldilocks .helper)) (ConstructedGoldPBSRates.sourceQueries bundle) (ConstructedGoldPBSRates.helperQueries bundle))) root)

    (secondBuild : RectangularStagedSharedLookup.SourceEmission (2*8+1) Digest Memory → RequestLookupPairs.Vector NativeExtensionFields.Goldilocks3 (fun _ : Fin 8 => 1) →
      OracleComp (SharedSequence.Shared Configuration Input Digest) (RectangularStagedSharedLookup.HelperEmission (∑ i, (fun _ : Fin 8 => 1) i) Digest SecondHelperMemory))

    (rawSecond : Memory → AuthenticatedLinear.Scheme (ZMod goldilocksModulus) Input Digest Configuration Response Memory CommitMemory
      (2*8+2) (2^2) (ConstructedGoldPBSRates.source bundle).front (ConstructedGoldPBSRates.source bundle).suffix (ConstructedGoldPBSRates.source bundle).degree (ConstructedGoldPBSRates.sourceQueries bundle) (heights (ConstructedGoldPBSRates.source bundle).tag))

    (accumulators : Fin 4 → NativeGoldParameterStore.Reference)
    (rawAccumulator : Memory → AmbientAccumulator.Scheme (ZMod goldilocksModulus) Input Digest Configuration AccResponse Memory Memory
      (2^2) 8 10 (ConstructedGoldPBSRates.source bundle).front (ConstructedGoldPBSRates.source bundle).suffix (ConstructedGoldPBSRates.source bundle).degree (ConstructedGoldPBSRates.sourceQueries bundle) (heights (ConstructedGoldPBSRates.source bundle).tag))
    (accBasis : Module.Basis (Fin (2^2)) (ZMod goldilocksModulus) AccP)

    (evaluations : PackedPBSMonomialReferences.Evaluations)
    (rawMonomial :Bool → Memory → AuthenticatedNTT.Scheme (ZMod goldilocksModulus) Input Digest Configuration MonoResponse Memory MonoCommitMemory 4 8 (10+1) 4 (ConstructedGoldPBSRates.source bundle).front (ConstructedGoldPBSRates.source bundle).suffix (ConstructedGoldPBSRates.source bundle).degree (ConstructedGoldPBSRates.sourceQueries bundle) (heights (ConstructedGoldPBSRates.source bundle).tag))
    (rawProduct :Memory → AuthenticatedPublicZeroCheck.Scheme (ZMod goldilocksModulus) Bool Unit Bool (Fin 4 → Fin ((2*4-1)*2+1) → ZMod goldilocksModulus) (Fin ((2*4-1)*3+1) → ZMod goldilocksModulus) Input Digest Configuration ZeroResponse Memory ZeroCommitMemory 4 (8+10) (ConstructedGoldPBSRates.source bundle).front (ConstructedGoldPBSRates.source bundle).suffix (ConstructedGoldPBSRates.source bundle).degree (ConstructedGoldPBSRates.sourceQueries bundle) (heights (ConstructedGoldPBSRates.source bundle).tag))
    (monoBasis : Module.Basis (Fin (2^2)) (ZMod goldilocksModulus) MonoP)

    (zeroBasis : Module.Basis (Fin (2^2)) (ZMod goldilocksModulus) ZeroP)

variable
     (inputReference : NativeGoldParameterStore.Reference)
      (rawInputBase : Memory → AmbientKnownInput.Scheme (ZMod goldilocksModulus) Input Digest Configuration InputResponse Memory InputCommitMemory
      4 (1+8) (ConstructedGoldPBSRates.finalSource bundle).front (ConstructedGoldPBSRates.finalSource bundle).suffix (ConstructedGoldPBSRates.finalSource bundle).degree (ConstructedGoldPBSRates.finalQueries bundle) (heights (ConstructedGoldPBSRates.finalSource bundle).tag))
    (inputBasis : Module.Basis (Fin 4) (ZMod goldilocksModulus) InputP)

variable
    (finalFamily : PackedPBSOriginalReferences.Family 13)

    (rawFinalBase : Fin (13+1) → Memory → PaddedNTT.Scheme (ZMod goldilocksModulus) Input Digest Configuration FinalResponse Memory FinalCommitMemory heights 4 8 1 4)
    (finalBuild : (index : Fin (13+1)) → (memory : Memory) → ((Bool → Digest) × FinalCommitMemory) →
      AuthenticatedNTT.Packet (ZMod goldilocksModulus) Memory 8 4 1 4 → (side : Bool) →
        NativeBatchVerifier.Protocol (ZMod goldilocksModulus) Input Digest Configuration FinalResponse Memory 4 (ConstructedGoldPBSRates.finalSource bundle).front (ConstructedGoldPBSRates.finalSource bundle).suffix 4
          (ConstructedGoldPBSRates.finalSource bundle).degree (ConstructedGoldPBSRates.finalQueries bundle) (heights (ConstructedGoldPBSRates.finalSource bundle).tag))

    [nativeInstance121 : SampleableType ((Fin (2^(ConstructedGoldPBSRates.finalSource bundle).front) × Fin 4) → FinalP)]
    (finalBasis : Module.Basis (Fin 4) (ZMod goldilocksModulus) FinalP)

variable

    (rawProductBase : Memory → KeySwitchPaddedProduct.Scheme (q := goldilocksModulus) (d := 13) (b := 4) (n := 8)
      (Input := Input) (Cfg := Configuration) (Response := ProductResponse) (Memory := Memory) (CommitMemory := ProductCommitMemory) (heights := heights))
    (productBuild : (memory : Memory) → ((PBSHadamard.Factor 13 → Digest) × ProductCommitMemory) →
      PreparedZeroTerminal.Packet (ZMod goldilocksModulus) (PBSHadamard.Factor 13) Memory 4 8 → (factor : PBSHadamard.Factor 13) →
        HeterogeneousSingleOpening.Protocol (ZMod goldilocksModulus) Input Digest Configuration ProductResponse Memory 4 heights
          (fun _ => (ConstructedGoldPBSRates.finalSource bundle).tag) (PaddedSourceGeometry.code (KeySwitchSourceFactories.geometry (ConstructedGoldPBSRates.finalSource bundle)
            (PBSHadamard.Factor 13) (8+1) ((Nat.add_comm 8 1).le.trans (ConstructedGoldPBSRates.final_fits bundle)) (ConstructedGoldPBSRates.finalQueries bundle))) factor)

    [nativeInstance125 : SampleableType ((Fin (2^(ConstructedGoldPBSRates.finalSource bundle).front) × Fin 4) → ProductP)]
    (productBasis : Module.Basis (Fin 4) (ZMod goldilocksModulus) ProductP)

variable
    (rawReconstructionBase : Memory → PaddedLinear.Scheme (ZMod goldilocksModulus) Input Digest Configuration ReconstructionResponse Memory ReconstructionCommitMemory heights (2*13+2) 4 (1+8))
    (reconstructionBuild : (memory : Memory) → ((Fin (2*13+2) → Digest) × ReconstructionCommitMemory) →
      PackedLinearOracle.Packet (ZMod goldilocksModulus) (Fin (2*13+2)) Memory 4 (1+8) → (factor : Fin (2*13+2)) →
        SingletonOpening.Protocol (ZMod goldilocksModulus) Input Digest Configuration ReconstructionResponse Memory 4 (ConstructedGoldPBSRates.finalSource bundle).front (ConstructedGoldPBSRates.finalSource bundle).suffix
          (ConstructedGoldPBSRates.finalSource bundle).degree (ConstructedGoldPBSRates.finalQueries bundle) (heights (ConstructedGoldPBSRates.finalSource bundle).tag))

    [nativeInstance129 : SampleableType ((Fin (2^(ConstructedGoldPBSRates.finalSource bundle).front) × Fin 4) → ReconstructionP)]
    (reconstructionBasis : Module.Basis (Fin 4) (ZMod goldilocksModulus) ReconstructionP)

variable

    (rawCompareConfig : Memory → RectangularRequestLookup.Parameters (ZMod goldilocksModulus) NativeExtensionFields.Goldilocks3 CompareMessage Memory Configuration Input Digest Memory CompareHelperMemory
      3 1 2 (1+8) (2*13+1) 13 (fun _ => 3) (fun _ => (2^5)*2) (fun _ : Fin 13 => 1) .full)

    (compareFallback : PaddedMixedWidthLookupOpeningFamily.Packet (ZMod goldilocksModulus) NativeExtensionFields.Goldilocks3 (3+1) (2*13+1) (2+(1+8)) (∑ i, (fun _ : Fin 13 => 1) i))
    (compareBehavior : Memory → RectangularStagedSharedLookup.Emission (2*13+1) (∑ i, (fun _ : Fin 13 => 1) i) Digest Memory
        (RequestLookupPairMiddle.Memory NativeExtensionFields.Goldilocks3 CompareHelperMemory (fun _ : Fin 13 => 1)) →
      RectangularSharedLookupPCS.Selection (ZMod goldilocksModulus) NativeExtensionFields.Goldilocks3 Memory (3+1) (2*13+1) (∑ i, (fun _ : Fin 13 => 1) i) (2+(1+8)) →
      (root : PaddedMixedWidthLookupOpeningFamily.Root (2*13+1) (∑ i, (fun _ : Fin 13 => 1) i)) →
      RectangularVariableWidthOpening.Protocol (ZMod goldilocksModulus) Input Digest Configuration CompareResponse Memory (PaddedMixedWidthLookupOpeningFamily.packedWidth (3+1) (3+0)) (LogicalRectangularSourceGeometry.symbolWidth (e := 3) (padding := 1) (symbols := 4) (count := (2*13+1)) (jobs := (∑ i, (fun _ : Fin 13 => 1) i))) heights (LogicalRectangularSourceGeometry.tag (e := 3) (padding := 1) (helperPadding := 0) (count := (2*13+1)) (jobs := (∑ i, (fun _ : Fin 13 => 1) i)) (ConstructedGoldPBSRates.finalSource bundle) (ConstructedGoldPBSRates.finalHelper bundle)) (PaddedMixedWidthLookupOpeningFamily.layout (LogicalRectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*13+1)) (jobs := (∑ i, (fun _ : Fin 13 => 1) i)) (ConstructedGoldPBSRates.finalSource bundle) (ConstructedGoldPBSRates.finalHelper bundle) (ConstructedGoldPBSRates.final_fits bundle) (ConstructedGoldPBSRates.final_helper_fits bundle) (ConstructedGoldPBSRates.finalQueries bundle) (ConstructedGoldPBSRates.finalHelperQueries bundle))) root)

    (compareBuild : Memory → RectangularStagedSharedLookup.SourceEmission (2*13+1) Digest Memory →
      RequestLookupPairs.Vector NativeExtensionFields.Goldilocks3 (fun _ : Fin 13 => 1) → OracleComp (SharedSequence.Shared Configuration Input Digest)
        (RectangularStagedSharedLookup.HelperEmission (∑ i, (fun _ : Fin 13 => 1) i) Digest CompareHelperMemory))

attribute [local irreducible] prEvent PackedPBSJointSetupExtraction.witness PackedPBSJointSetupIncrement.witness RetainedCanonicalOutput.Wrong RetainedCanonicalOutput.Risk PackedPBSKeySwitchExtraction.SelectedNTT.known PackedPBSKeySwitchExtraction.SelectedNTT.ntt PackedPBSKeySwitchExtraction.Frame.comparison PaddedPublicZeroCheck.witness
variable

    (output : NativePublic.Ciphertext goldilocksModulus 728)

    (rawExtractionBase : Memory → KeySwitchPaddedExtraction.Scheme (q := goldilocksModulus) (c := 8) (lanes := 2)
      (Input := Input) (Cfg := Configuration) (Response := ExtractionResponse) (Memory := Memory) (CommitMemory := ExtractionCommitMemory) (heights := heights))
    (extractionBuild : (memory : Memory) → ((Unit → Digest) × ExtractionCommitMemory) →
      PreparedPublicZeroTerminal.Packet (ZMod goldilocksModulus) Unit Memory 4 8 → (factor : Unit) →
        SingletonOpening.Protocol (ZMod goldilocksModulus) Input Digest Configuration ExtractionResponse Memory 4 (ConstructedGoldPBSRates.finalSource bundle).front (ConstructedGoldPBSRates.finalSource bundle).suffix
          (ConstructedGoldPBSRates.finalSource bundle).degree (ConstructedGoldPBSRates.finalQueries bundle) (heights (ConstructedGoldPBSRates.finalSource bundle).tag))
    [SampleableType ((Fin (2^(ConstructedGoldPBSRates.finalSource bundle).front) × Fin 4) → ExtractionK)]
    (extractionBasis : Module.Basis (Fin 4) (ZMod goldilocksModulus) ExtractionK)

/-- The full native typed Gold output bound, deriving both numerical rates
and recording scope from the constructed verifier and callback interface. -/
abbrev charged_output_probability_le_132 :=
  ConstructedGoldPBSOutputBound.charged_output_probability_le_132
    (bundle := bundle)
    (Input := Input)
    (Response := Response)
    (Memory := Memory)
    (CommitMemory := CommitMemory)
    (P := P)
    (LookupMessage := LookupMessage)
    (LookupResponse := LookupResponse)
    (HelperMemory := HelperMemory)
    (SecondLookupMessage := SecondLookupMessage)
    (SecondLookupResponse := SecondLookupResponse)
    (SecondHelperMemory := SecondHelperMemory)
    (AccResponse := AccResponse)
    (AccP := AccP)
    (MonoResponse := MonoResponse)
    (MonoCommitMemory := MonoCommitMemory)
    (ZeroResponse := ZeroResponse)
    (ZeroCommitMemory := ZeroCommitMemory)
    (MonoP := MonoP)
    (ZeroP := ZeroP)
    (InputResponse := InputResponse)
    (InputCommitMemory := InputCommitMemory)
    (InputP := InputP)
    (FinalResponse := FinalResponse)
    (FinalCommitMemory := FinalCommitMemory)
    (FinalP := FinalP)
    (ProductResponse := ProductResponse)
    (ProductCommitMemory := ProductCommitMemory)
    (ProductP := ProductP)
    (ReconstructionResponse := ReconstructionResponse)
    (ReconstructionCommitMemory := ReconstructionCommitMemory)
    (ReconstructionP := ReconstructionP)
    (CompareMessage := CompareMessage)
    (CompareHelperMemory := CompareHelperMemory)
    (CompareResponse := CompareResponse)
    (ExtractionResponse := ExtractionResponse)
    (ExtractionCommitMemory := ExtractionCommitMemory)
    (ExtractionK := ExtractionK)
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (claimed := claimed)
    (enc := enc)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (rawNTT := (fun slot memory => PrivateHashCallbacks.ntt (rawNTT slot memory)))
    (rawHadamard := (PrivateHashCallbacks.zero rawHadamard))
    (rawFirst := (fun memory => PrivateHashCallbacks.linear (rawFirst memory)))
    (nativeBasis := nativeBasis)
    (dummy := dummy)
    (rawConfig := rawConfig)
    (fallback := fallback)
    (behavior := behavior)
    (build := build)
    (rawSecondConfig := rawSecondConfig)
    (secondFallback := secondFallback)
    (secondBehavior := secondBehavior)
    (secondBuild := secondBuild)
    (rawSecond := rawSecond)
    (accumulators := accumulators)
    (rawAccumulator := rawAccumulator)
    (accBasis := accBasis)
    (evaluations := evaluations)
    (rawMonomial := rawMonomial)
    (rawProduct := rawProduct)
    (monoBasis := monoBasis)
    (zeroBasis := zeroBasis)
    (restricted := (fun controlRoots => ConstructedGoldPBSRecordingScope.prefix_scoped bundle enc psi primitive
      (HonestControlKeySetup.withKeys family controlRoots) inputs rawNTT rawHadamard rawFirst))
    (inputReference := inputReference)
    (rawInputBase := rawInputBase)
    (inputBasis := inputBasis)
    (finalFamily := finalFamily)
    (rawFinalBase := rawFinalBase)
    (finalBuild := finalBuild)
    (finalBasis := finalBasis)
    (rawProductBase := rawProductBase)
    (productBuild := productBuild)
    (productBasis := productBasis)
    (rawReconstructionBase := rawReconstructionBase)
    (reconstructionBuild := reconstructionBuild)
    (reconstructionBasis := reconstructionBasis)
    (rawCompareConfig := rawCompareConfig)
    (compareFallback := compareFallback)
    (compareBehavior := compareBehavior)
    (compareBuild := compareBuild)
    (output := output)
    (rawExtractionBase := rawExtractionBase)
    (extractionBuild := extractionBuild)
    (extractionBasis := extractionBasis)


/-- Accepted failure of the public application-trace extractor on the same
complete Gold verifier has the same single charge and `2⁻¹³²` remainder.
No extraction of the prover's committed tables is asserted. -/
abbrev application_knowledge_probability_le_132 :=
  CanonicalPBSApplicationKnowledge.failure_probability_le
    (brBits := 8) (ksBits := 5) (stride := stride) (shape := ConstructedGoldPBSRates.output_shape)
    (key := publicKey) (input := publicInput) (claimed := output)
    (bound := charged_output_probability_le_132
      (bundle := bundle)
      (Input := Input)
      (Response := Response)
      (Memory := Memory)
      (CommitMemory := CommitMemory)
      (P := P)
      (LookupMessage := LookupMessage)
      (LookupResponse := LookupResponse)
      (HelperMemory := HelperMemory)
      (SecondLookupMessage := SecondLookupMessage)
      (SecondLookupResponse := SecondLookupResponse)
      (SecondHelperMemory := SecondHelperMemory)
      (AccResponse := AccResponse)
      (AccP := AccP)
      (MonoResponse := MonoResponse)
      (MonoCommitMemory := MonoCommitMemory)
      (ZeroResponse := ZeroResponse)
      (ZeroCommitMemory := ZeroCommitMemory)
      (MonoP := MonoP)
      (ZeroP := ZeroP)
      (InputResponse := InputResponse)
      (InputCommitMemory := InputCommitMemory)
      (InputP := InputP)
      (FinalResponse := FinalResponse)
      (FinalCommitMemory := FinalCommitMemory)
      (FinalP := FinalP)
      (ProductResponse := ProductResponse)
      (ProductCommitMemory := ProductCommitMemory)
      (ProductP := ProductP)
      (ReconstructionResponse := ReconstructionResponse)
      (ReconstructionCommitMemory := ReconstructionCommitMemory)
      (ReconstructionP := ReconstructionP)
      (CompareMessage := CompareMessage)
      (CompareHelperMemory := CompareHelperMemory)
      (CompareResponse := CompareResponse)
      (ExtractionResponse := ExtractionResponse)
      (ExtractionCommitMemory := ExtractionCommitMemory)
      (ExtractionK := ExtractionK)
      (stride := stride)
      (publicKey := publicKey)
      (publicInput := publicInput)
      (claimed := claimed)
      (enc := enc)
      (psi := psi)
      (primitive := primitive)
      (family := family)
      (inputs := inputs)
      (rawNTT := rawNTT)
      (rawHadamard := rawHadamard)
      (rawFirst := rawFirst)
      (nativeBasis := nativeBasis)
      (dummy := dummy)
      (rawConfig := rawConfig)
      (fallback := fallback)
      (behavior := behavior)
      (build := build)
      (rawSecondConfig := rawSecondConfig)
      (secondFallback := secondFallback)
      (secondBehavior := secondBehavior)
      (secondBuild := secondBuild)
      (rawSecond := rawSecond)
      (accumulators := accumulators)
      (rawAccumulator := rawAccumulator)
      (accBasis := accBasis)
      (evaluations := evaluations)
      (rawMonomial := rawMonomial)
      (rawProduct := rawProduct)
      (monoBasis := monoBasis)
      (zeroBasis := zeroBasis)
      (inputReference := inputReference)
      (rawInputBase := rawInputBase)
      (inputBasis := inputBasis)
      (finalFamily := finalFamily)
      (rawFinalBase := rawFinalBase)
      (finalBuild := finalBuild)
      (finalBasis := finalBasis)
      (rawProductBase := rawProductBase)
      (productBuild := productBuild)
      (productBasis := productBasis)
      (rawReconstructionBase := rawReconstructionBase)
      (reconstructionBuild := reconstructionBuild)
      (reconstructionBasis := reconstructionBasis)
      (rawCompareConfig := rawCompareConfig)
      (compareFallback := compareFallback)
      (compareBehavior := compareBehavior)
      (compareBuild := compareBuild)
      (output := output)
      (rawExtractionBase := rawExtractionBase)
      (extractionBuild := extractionBuild)
      (extractionBasis := extractionBasis)
)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPBSScopedOutputBound
