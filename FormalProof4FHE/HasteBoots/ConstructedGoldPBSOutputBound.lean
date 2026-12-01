module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPBSRates
@[expose] public section

/-! The constructed native Gold PBS configuration at the exact complete
verifier. Scalar admissions and stage calibrations are derived from allocated
parameters. Callback recording scope remains an explicit structural premise. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPBSOutputBound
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

private theorem hadamard_sum (v : ENNReal) :
    ((PBSHadamard.factors 13).map (fun _ => v)).sum = 27*v := by
  have length : (PBSHadamard.factors 13).length = 27 := by decide +kernel
  simp only [List.map_const',List.sum_replicate,length,nsmul_eq_mul]
  rfl

private theorem reconstruction_sum (v : ENNReal) :
    ((AuthenticatedLinear.factors 28).map (fun _ => v)).sum = 28*v := by
  have length : (AuthenticatedLinear.factors 28).length = 28 := by decide +kernel
  simp only [List.map_const',List.sum_replicate,length,nsmul_eq_mul]
  rfl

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

    (restricted : ∀ controlRoots : Fin (2*8) → Digest, CheckpointRecordScope.Scoped
      (fun contextTag => RecordedSourceCoherence.Shape Configuration (heights (ConstructedGoldPBSRates.source bundle).tag) contextTag = Skeleton.perfect (heights contextTag))
      (PackedPBSFirstReconstruction.program ConstructedGoldPBSRates.packed_length psi primitive (HonestControlKeySetup.withKeys family controlRoots) inputs (PackedPBSBlindSourceParameters.nttBase (ConstructedGoldPBSRates.source bundle) enc rawNTT)
        (AuthenticatedZeroCheck.nativeScheme goldilocksModulus 2 ConstructedGoldPBSRates.first_le_q ConstructedGoldPBSRates.round_le_q ConstructedGoldPBSRates.nodes (AmbientSourceGeometry.zero (ConstructedGoldPBSRates.source bundle) enc rawHadamard)) ConstructedGoldPBSRates.eight_le_q 256 (PackedPBSBlindSourceParameters.linearBase (ConstructedGoldPBSRates.source bundle) enc rawFirst)))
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

/-- The native complete public-output bound with every scalar admission and
calibration constructed from the retained Gold role bundle. -/
abbrev charged_output_probability_le :=
  letI : NeZero (ConstructedGoldPBSRates.source bundle).degree := ⟨Nat.ne_of_gt (ConstructedGoldPBSRates.source_degree_pos bundle)⟩
  letI : NeZero (ConstructedGoldPBSRates.helper bundle).degree := ⟨Nat.ne_of_gt (ConstructedGoldPBSRates.helper_degree_pos bundle)⟩
  letI : NeZero (ConstructedGoldPBSRates.finalSource bundle).degree := ⟨Nat.ne_of_gt (ConstructedGoldPBSRates.final_degree_pos bundle)⟩
  letI : NeZero (ConstructedGoldPBSRates.finalHelper bundle).degree := ⟨Nat.ne_of_gt (ConstructedGoldPBSRates.final_helper_degree_pos bundle)⟩
  letI (index : Fin 14) (memory : Memory) (side : Bool) : NeZero ((KeySwitchSourceFactories.ntt (ConstructedGoldPBSRates.finalSource bundle) (ConstructedGoldPBSRates.final_fits bundle) rawFinalBase finalBuild index memory).code side).m := ⟨Nat.ne_of_gt (ConstructedGoldPBSRates.final_degree_pos bundle)⟩
  letI (memory : Memory) (factor : PBSHadamard.Factor 13) : NeZero ((KeySwitchSourceFactories.product (ConstructedGoldPBSRates.finalSource bundle) ((Nat.add_comm 8 1).le.trans (ConstructedGoldPBSRates.final_fits bundle)) rawProductBase productBuild memory).code factor).m := ⟨Nat.ne_of_gt (ConstructedGoldPBSRates.final_degree_pos bundle)⟩
  letI (memory : Memory) (factor : Fin 28) : NeZero ((KeySwitchSourceFactories.reconstruction (ConstructedGoldPBSRates.finalSource bundle) (ConstructedGoldPBSRates.final_fits bundle) rawReconstructionBase reconstructionBuild memory).code factor).m := ⟨Nat.ne_of_gt (ConstructedGoldPBSRates.final_degree_pos bundle)⟩
  letI : ∀ root : Root 27 (∑ _ : Fin 13, (1 : ℕ)), NeZero (ConstructedGoldPBSRates.finalSymbols 27 (∑ _ : Fin 13, (1 : ℕ)) root) := by
    intro root; cases root <;> exact inferInstanceAs (NeZero 4)
  letI : ∀ root : Root 27 (∑ _ : Fin 13, (1 : ℕ)), NeZero (layout (ConstructedGoldPBSRates.finalGeometry bundle 27 (∑ _ : Fin 13, (1 : ℕ))) root).m := by
    intro root; cases root with
    | inl i => exact inferInstanceAs (NeZero (ConstructedGoldPBSRates.finalSource bundle).degree)
    | inr i => exact inferInstanceAs (NeZero (ConstructedGoldPBSRates.finalHelper bundle).degree)
  PackedPBSNativeFactoryOutputBound.charged_output_probability_le
    (q := goldilocksModulus)
    (cells := 8)
    (rows := 10)
    (keyLevels := 13)
    (bits := 5)
    (d := 8)
    (c := 8)
    (r := 11)
    (k := 4)
    (n := 18)
    (queries := (ConstructedGoldPBSRates.sourceQueries bundle))
    (accQueries := (ConstructedGoldPBSRates.sourceQueries bundle))
    (monoK := 4)
    (monoQueries := (ConstructedGoldPBSRates.sourceQueries bundle))
    (zeroQueries := (ConstructedGoldPBSRates.sourceQueries bundle))
    (firstHelperQueries := (ConstructedGoldPBSRates.helperQueries bundle))
    (secondHelperQueries := (ConstructedGoldPBSRates.helperQueries bundle))
    (Input := Input)
    (Cfg := Configuration)
    (Response := Response)
    (Memory := Memory)
    (CommitMemory := CommitMemory)
    (heights := heights)
    (source := (ConstructedGoldPBSRates.source bundle))
    (firstHelper := (ConstructedGoldPBSRates.helper bundle))
    (secondHelper := (ConstructedGoldPBSRates.helper bundle))
    (firstFits := (ConstructedGoldBlindLookupGeometry.fits bundle (NativeBrakedownCalibration.radius .goldilocks .source) (NativeBrakedownCalibration.radius .goldilocks .helper)))
    (secondFits := (ConstructedGoldBlindLookupGeometry.fits bundle (NativeBrakedownCalibration.radius .goldilocks .source) (NativeBrakedownCalibration.radius .goldilocks .helper)))
    (P := P)
    (K := NativeExtensionFields.Goldilocks3)
    (LookupMessage := LookupMessage)
    (LookupResponse := LookupResponse)
    (HelperMemory := HelperMemory)
    (repetitions := (fun _ : Fin 8 => 1))
    (mode := .full)
    (SecondK := NativeExtensionFields.Goldilocks3)
    (SecondLookupMessage := SecondLookupMessage)
    (SecondLookupResponse := SecondLookupResponse)
    (SecondHelperMemory := SecondHelperMemory)
    (secondRepetitions := (fun _ : Fin 8 => 1))
    (secondMode := .full)
    (AccResponse := AccResponse)
    (AccP := AccP)
    (MonoResponse := MonoResponse)
    (MonoCommitMemory := MonoCommitMemory)
    (ZeroResponse := ZeroResponse)
    (ZeroCommitMemory := ZeroCommitMemory)
    (MonoP := MonoP)
    (ZeroP := ZeroP)
    (dimension := 728)
    (tailQueries := (ConstructedGoldPBSRates.finalQueries bundle))
    (tailHelperQueries := (ConstructedGoldPBSRates.finalHelperQueries bundle))
    (tailSource := (ConstructedGoldPBSRates.finalSource bundle))
    (tailHelper := (ConstructedGoldPBSRates.finalHelper bundle))
    (tailFits := (ConstructedGoldPBSRates.final_fits bundle))
    (tailHelperFits := (ConstructedGoldPBSRates.final_helper_fits bundle))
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
    (CompareK := NativeExtensionFields.Goldilocks3)
    (CompareMessage := CompareMessage)
    (CompareHelperMemory := CompareHelperMemory)
    (CompareResponse := CompareResponse)
    (compareRepetitions := (fun _ : Fin 13 => 1))
    (compareMode := .full)
    (ExtractionResponse := ExtractionResponse)
    (ExtractionCommitMemory := ExtractionCommitMemory)
    (ExtractionK := ExtractionK)
    (traceRounds := ConstructedGoldPBSRates.rounds)
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (claimed := claimed)
    (count := rfl)
    (enc := enc)
    (length := ConstructedGoldPBSRates.packed_length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (rawNTT := rawNTT)
    (firstSmall := ConstructedGoldPBSRates.first_le_q)
    (roundSmall := ConstructedGoldPBSRates.round_le_q)
    (hadNodes := ConstructedGoldPBSRates.nodes)
    (rawHadamard := rawHadamard)
    (nodesEnough := ConstructedGoldPBSRates.eight_le_q)
    (radix := 256)
    (rawFirst := rawFirst)
    (nativeBasis := nativeBasis)
    (dummy := dummy)
    (nativeEnough := (by change (ConstructedGoldPBSRates.source bundle).degree ≤ Fintype.card (Fin (2^heights (ConstructedGoldPBSRates.source bundle).tag)); rw [Fintype.card_fin]; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := P) bundle .coefficients (Or.inl rfl)).1))
    (nttEpsilon := (fun _ => (ConstructedGoldPBSRates.A.ntt 11 (ConstructedGoldPBSRates.sourcePCS bundle) : ENNReal)))
    (linearEpsilon := (ConstructedGoldPBSRates.A.linear 19 18 (ConstructedGoldPBSRates.sourcePCS bundle) : ENNReal))
    (hadSmall := (by exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := P) bundle .coefficients (Or.inl rfl)).2.2.2))
    (nttSmall := (by intro slot memory; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := P) bundle .coefficients (Or.inl rfl)).2.2.2))
    (linearSmall := (by intro memory; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := P) bundle .coefficients (Or.inl rfl)).2.2.2))
    (nttCalibrated := (by intro slot memory; exact ConstructedGoldPBSRates.ntt_rate_le (K := P) bundle enc (rawNTT slot memory)))
    (linearCalibrated := (by intro memory; rw [NativeFields.goldilocks_card]; rw [ConstructedGoldPBSRates.source_arity]; exact ConstructedGoldPBSRates.source_linear_rate_le (K := P) bundle 19 18))
    (rawConfig := rawConfig)
    (characteristic := goldilocksModulus)
    (small := (by decide))
    (lookupEnough := (ConstructedGoldPBSRates.blind_degrees bundle 17 (∑ _ : Fin 8, (1 : ℕ))))
    (fallback := fallback)
    (behavior := behavior)
    (pairEnough := (fun _ => by rw [NativeExtensionFields.goldilocks_card]; exact ConstructedGoldPBSRates.blind_pair_enough))
    (lookupSmall := (fun _ => by change 2^(2+((ConstructedGoldPBSRates.source bundle).front+(ConstructedGoldPBSRates.source bundle).suffix)) < goldilocksModulus; rw [ConstructedGoldPBSRates.source_arity]; exact ConstructedGoldPBSRates.blind_active_small))
    (build := build)
    (distanceLarge := (fun root => (ConstructedGoldPBSRates.blind_distances bundle 17 (∑ _ : Fin 8, (1 : ℕ)) root).1))
    (distance := (fun root => (ConstructedGoldPBSRates.blind_distances bundle 17 (∑ _ : Fin 8, (1 : ℕ)) root).2))
    (rawSecondConfig := rawSecondConfig)
    (secondCharacteristic := goldilocksModulus)
    (secondSmall := (by decide))
    (secondLookupEnough := (ConstructedGoldPBSRates.blind_degrees bundle 17 (∑ _ : Fin 8, (1 : ℕ))))
    (secondFallback := secondFallback)
    (secondBehavior := secondBehavior)
    (secondPairEnough := (fun _ => by rw [NativeExtensionFields.goldilocks_card]; exact ConstructedGoldPBSRates.blind_pair_enough))
    (secondLookupSmall := (fun _ => by change 2^(2+((ConstructedGoldPBSRates.source bundle).front+(ConstructedGoldPBSRates.source bundle).suffix)) < goldilocksModulus; rw [ConstructedGoldPBSRates.source_arity]; exact ConstructedGoldPBSRates.blind_active_small))
    (secondBuild := secondBuild)
    (secondDistanceLarge := (fun root => (ConstructedGoldPBSRates.blind_distances bundle 17 (∑ _ : Fin 8, (1 : ℕ)) root).1))
    (secondDistance := (fun root => (ConstructedGoldPBSRates.blind_distances bundle 17 (∑ _ : Fin 8, (1 : ℕ)) root).2))
    (rawSecond := rawSecond)
    (secondLinearEpsilon := (ConstructedGoldPBSRates.A.linear 19 18 (ConstructedGoldPBSRates.sourcePCS bundle) : ENNReal))
    (secondLinearSmall := (by intro memory; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := P) bundle .coefficients (Or.inl rfl)).2.2.2))
    (secondLinearCalibrated := (by intro memory; rw [NativeFields.goldilocks_card]; rw [ConstructedGoldPBSRates.source_arity]; exact ConstructedGoldPBSRates.source_linear_rate_le (K := P) bundle 19 18))
    (accumulators := accumulators)
    (rawAccumulator := rawAccumulator)
    (accBasis := accBasis)
    (accEnough := (by change (ConstructedGoldPBSRates.source bundle).degree ≤ Fintype.card (Fin (2^heights (ConstructedGoldPBSRates.source bundle).tag)); rw [Fintype.card_fin]; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := AccP) bundle .coefficients (Or.inl rfl)).1))
    (accEpsilon := (ConstructedGoldPBSRates.A.linear 19 7 (ConstructedGoldPBSRates.sourcePCS bundle) : ENNReal))
    (accSmall := (by intro memory; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := AccP) bundle .coefficients (Or.inl rfl)).2.2.2))
    (accCalibrated := (by intro memory; rw [NativeFields.goldilocks_card]; exact ConstructedGoldPBSRates.source_linear_rate_le (K := AccP) bundle 19 7))
    (evaluations := evaluations)
    (rawMonomial := rawMonomial)
    (rawProduct := rawProduct)
    (monoBasis := monoBasis)
    (monoEnough := (by change (ConstructedGoldPBSRates.source bundle).degree ≤ Fintype.card (Fin (2^heights (ConstructedGoldPBSRates.source bundle).tag)); rw [Fintype.card_fin]; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := MonoP) bundle .coefficients (Or.inl rfl)).1))
    (monoEpsilon := (fun _ => (ConstructedGoldPBSRates.A.ntt 11 (ConstructedGoldPBSRates.sourcePCS bundle) : ENNReal)))
    (monoSmall := (by intro side memory; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := MonoP) bundle .coefficients (Or.inl rfl)).2.2.2))
    (monoCalibrated := (by intro side memory; rw [NativeFields.goldilocks_card]; exact ConstructedGoldPBSRates.source_ntt_rate_le (K := MonoP) bundle 11))
    (zeroBasis := zeroBasis)
    (zeroEnough := (by change (ConstructedGoldPBSRates.source bundle).degree ≤ Fintype.card (Fin (2^heights (ConstructedGoldPBSRates.source bundle).tag)); rw [Fintype.card_fin]; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := ZeroP) bundle .coefficients (Or.inl rfl)).1))
    (zeroEpsilon := (ConstructedGoldPBSRates.A.zero 18 2 (ConstructedGoldPBSRates.sourcePCS bundle) : ENNReal))
    (zeroSmall := (by intro memory; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := ZeroP) bundle .coefficients (Or.inl rfl)).2.2.2))
    (zeroCalibrated := (by intro memory; rw [NativeFields.goldilocks_card]; norm_num only; change (((18 : ENNReal)/goldilocksModulus)^4+(15/(goldilocksModulus : ENNReal))^4+18*(21/(goldilocksModulus : ENNReal))^4) + (JointMatrixOpening.error (K := ZeroP) (m := (ConstructedGoldPBSRates.source bundle).degree) (b := 4) (queries := (ConstructedGoldPBSRates.sourceQueries bundle)) (ConstructedGoldPBSRates.source bundle).domain (ConstructedGoldPBSRates.source bundle).radius+JointMatrixOpening.error (K := ZeroP) (m := (ConstructedGoldPBSRates.source bundle).degree) (b := 4) (queries := (ConstructedGoldPBSRates.sourceQueries bundle)) (ConstructedGoldPBSRates.source bundle).domain (ConstructedGoldPBSRates.source bundle).radius) ≤ _; simpa only [Nat.cast_ofNat,two_mul] using ConstructedGoldPBSRates.source_zero_rate_le (K := ZeroP) bundle 18 2))
    (restricted := restricted)
    (inputReference := inputReference)
    (inputLength := ConstructedGoldPBSRates.packed_length)
    (inputSmall := ConstructedGoldPBSRates.eight_le_q)
    (rawInputBase := rawInputBase)
    (inputBasis := inputBasis)
    (inputEnough := (by change (ConstructedGoldPBSRates.finalSource bundle).degree ≤ Fintype.card (Fin (2^heights (ConstructedGoldPBSRates.finalSource bundle).tag)); rw [Fintype.card_fin]; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := InputP) bundle .finalCoefficients (Or.inr rfl)).1))
    (inputEpsilon := (ConstructedGoldPBSRates.A.linear 9 1 (ConstructedGoldPBSRates.finalPCS bundle) : ENNReal))
    (inputSmallDistance := (by intro memory; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := InputP) bundle .finalCoefficients (Or.inr rfl)).2.2.2))
    (inputCalibrated := (by intro memory; rw [NativeFields.goldilocks_card]; change (9 : ENNReal)*(7/(goldilocksModulus : ENNReal))^4 + JointMatrixOpening.error (K := InputP) (m := (ConstructedGoldPBSRates.finalSource bundle).degree) (b := 4) (queries := (ConstructedGoldPBSRates.finalQueries bundle)) (ConstructedGoldPBSRates.finalSource bundle).domain (ConstructedGoldPBSRates.finalSource bundle).radius ≤ _; simpa only [Nat.cast_one,Nat.cast_ofNat,one_mul] using ConstructedGoldPBSRates.final_linear_rate_le (K := InputP) bundle 9 1))
    (finalFamily := finalFamily)
    (finalNodes := ConstructedGoldPBSRates.eight_le_q)
    (finalLength := ConstructedGoldPBSRates.packed_length)
    (rawFinalBase := rawFinalBase)
    (finalBuild := finalBuild)
    (finalBasis := finalBasis)
    (finalEnough := (by intro index memory side; change (ConstructedGoldPBSRates.finalSource bundle).degree ≤ Fintype.card (Fin (2^heights (ConstructedGoldPBSRates.finalSource bundle).tag)); rw [Fintype.card_fin]; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := FinalP) bundle .finalCoefficients (Or.inr rfl)).1))
    (finalEpsilon := (fun _ => (ConstructedGoldPBSRates.A.ntt 1 (ConstructedGoldPBSRates.finalPCS bundle) : ENNReal)))
    (finalSmall := (by intro index memory side; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := FinalP) bundle .finalCoefficients (Or.inr rfl)).2.2.2))
    (finalCalibrated := (by intro index memory; rw [NativeFields.goldilocks_card]; change (((1 : ENNReal)/goldilocksModulus)^4+8*(7/(goldilocksModulus : ENNReal))^4)+(JointMatrixOpening.error (K := FinalP) (m := (ConstructedGoldPBSRates.finalSource bundle).degree) (b := 4) (queries := (ConstructedGoldPBSRates.finalQueries bundle)) (ConstructedGoldPBSRates.finalSource bundle).domain (ConstructedGoldPBSRates.finalSource bundle).radius+JointMatrixOpening.error (K := FinalP) (m := (ConstructedGoldPBSRates.finalSource bundle).degree) (b := 4) (queries := (ConstructedGoldPBSRates.finalQueries bundle)) (ConstructedGoldPBSRates.finalSource bundle).domain (ConstructedGoldPBSRates.finalSource bundle).radius) ≤ _; simpa only [Nat.cast_one] using ConstructedGoldPBSRates.final_ntt_rate_le (K := FinalP) bundle 1))
    (productFirstSmall := ConstructedGoldPBSRates.first_le_q)
    (productRoundSmall := ConstructedGoldPBSRates.round_le_q)
    (productNodes := ConstructedGoldPBSRates.nodes)
    (rawProductBase := rawProductBase)
    (productBuild := productBuild)
    (productBasis := productBasis)
    (productEnough := (by intro memory factor; change (ConstructedGoldPBSRates.finalSource bundle).degree ≤ Fintype.card (Fin (2^heights (ConstructedGoldPBSRates.finalSource bundle).tag)); rw [Fintype.card_fin]; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := ProductP) bundle .finalCoefficients (Or.inr rfl)).1))
    (productEpsilon := (ConstructedGoldPBSRates.A.zero 8 27 (ConstructedGoldPBSRates.finalPCS bundle) : ENNReal))
    (productSmall := (by intro memory factor; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := ProductP) bundle .finalCoefficients (Or.inr rfl)).2.2.2))
    (productCalibrated := (by
      intro memory
      rw [NativeFields.goldilocks_card]
      change (((8 : ENNReal)/goldilocksModulus)^4 + (15/(goldilocksModulus : ENNReal))^4 +
      8*(21/(goldilocksModulus : ENNReal))^4) +
        ((PBSHadamard.factors 13).map (fun _ => JointMatrixOpening.error (K := ProductP) (m := (ConstructedGoldPBSRates.finalSource bundle).degree) (b := 4) (queries := (ConstructedGoldPBSRates.finalQueries bundle)) (ConstructedGoldPBSRates.finalSource bundle).domain (ConstructedGoldPBSRates.finalSource bundle).radius)).sum ≤ _
      rw [hadamard_sum]
      exact ConstructedGoldPBSRates.final_zero_rate_le (K := ProductP) bundle 8 27))
    (rawReconstructionBase := rawReconstructionBase)
    (reconstructionBuild := reconstructionBuild)
    (reconstructionBasis := reconstructionBasis)
    (reconstructionEnough := (by intro memory factor; change (ConstructedGoldPBSRates.finalSource bundle).degree ≤ Fintype.card (Fin (2^heights (ConstructedGoldPBSRates.finalSource bundle).tag)); rw [Fintype.card_fin]; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := ReconstructionP) bundle .finalCoefficients (Or.inr rfl)).1))
    (reconstructionEpsilon := (ConstructedGoldPBSRates.A.linear 9 28 (ConstructedGoldPBSRates.finalPCS bundle) : ENNReal))
    (reconstructionSmall := (by intro memory factor; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := ReconstructionP) bundle .finalCoefficients (Or.inr rfl)).2.2.2))
    (reconstructionCalibrated := (by
      intro memory
      rw [NativeFields.goldilocks_card]
      change (9 : ENNReal)*(7/(goldilocksModulus : ENNReal))^4 +
        ((AuthenticatedLinear.factors 28).map (fun _ => JointMatrixOpening.error (K := ReconstructionP) (m := (ConstructedGoldPBSRates.finalSource bundle).degree) (b := 4) (queries := (ConstructedGoldPBSRates.finalQueries bundle)) (ConstructedGoldPBSRates.finalSource bundle).domain (ConstructedGoldPBSRates.finalSource bundle).radius)).sum ≤ _
      rw [reconstruction_sum]
      exact ConstructedGoldPBSRates.final_linear_rate_le (K := ReconstructionP) bundle 9 28))
    (rawCompareConfig := rawCompareConfig)
    (compareP := goldilocksModulus)
    (compareSmall := (by decide))
    (compareEnough := (ConstructedGoldPBSRates.final_degrees bundle 27 (∑ _ : Fin 13, (1 : ℕ))))
    (compareFallback := compareFallback)
    (compareBehavior := compareBehavior)
    (comparePairEnough := (fun _ => by rw [NativeExtensionFields.goldilocks_card]; exact ConstructedGoldPBSRates.final_pair_enough))
    (compareLookupSmall := (fun _ _ => ConstructedGoldPBSRates.final_active_small))
    (compareBuild := compareBuild)
    (compareDistanceLarge := (fun root => (ConstructedGoldPBSRates.final_distances bundle 27 (∑ _ : Fin 13, (1 : ℕ)) root).1))
    (compareDistance := (fun root => (ConstructedGoldPBSRates.final_distances bundle 27 (∑ _ : Fin 13, (1 : ℕ)) root).2))
    (finalRadixLarge := ConstructedGoldPBSRates.switching_radix.1)
    (finalRadixSmall := ConstructedGoldPBSRates.switching_radix.2.1)
    (switchEnough := ConstructedGoldPBSRates.switching_radix.2.2)
    (extractionLog := rfl)
    (positive := ConstructedGoldPBSRates.positive_dimension)
    (output := output)
    (extractionFirstSmall := ConstructedGoldPBSRates.first_le_q)
    (extractionRoundSmall := ConstructedGoldPBSRates.round_le_q)
    (extractionNodes := ConstructedGoldPBSRates.nodes)
    (rawExtractionBase := rawExtractionBase)
    (extractionBuild := extractionBuild)
    (extractionBasis := extractionBasis)
    (extractionEnough := (by intro memory factor; change (ConstructedGoldPBSRates.finalSource bundle).degree ≤ Fintype.card (Fin (2^heights (ConstructedGoldPBSRates.finalSource bundle).tag)); rw [Fintype.card_fin]; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := ExtractionK) bundle .finalCoefficients (Or.inr rfl)).1))
    (extractionSmall := (by intro memory factor; exact (ConstructedGoldArithmeticCalibration.source_radius_admission (K := ExtractionK) bundle .finalCoefficients (Or.inr rfl)).2.2.2))
    (shape := ConstructedGoldPBSRates.output_shape)
    (coefficients := rfl)
    (nttRows := rfl)
    (dimensions := rfl)
    (radixLarge := ConstructedGoldPBSRates.blind_radix.1)
    (radixSmall := ConstructedGoldPBSRates.blind_radix.2.1)
    (enough := ConstructedGoldPBSRates.blind_radix.2.2)
    (brBits := 8)
    (radix_eq := rfl)


/-- One complete constructed Gold PBS verifier has at most the single
full-history authentication charge plus `2⁻¹³²` wrong-output probability.
This is a typed private-coin statistical bound, before adaptive oracle/work
conversion. Both copies of the conservative blind-stage estimate remain. -/
abbrev charged_output_probability_le_132 :=
  let calibrated := charged_output_probability_le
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
    (restricted := restricted)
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
  calibrated.trans (add_le_add le_rfl (le_trans (by
    erw [ConstructedGoldPBSRates.final_lookup_rate_eq bundle]
    simp only [ConstructedGoldPBSRates.blind_lookup_rate_eq bundle rawConfig,
      ConstructedGoldPBSRates.blind_lookup_rate_eq bundle rawSecondConfig,
      List.map_const',List.length_finRange,List.sum_replicate,nsmul_eq_mul]
    norm_num only [Nat.cast_ofNat]
    simp only [GoldPBSArithmeticCalibration.budget,GoldPBSArithmeticCalibration.finiteBudget,
      GoldPBSArithmeticCalibration.blind,GoldPBSArithmeticCalibration.tail,
      ENNReal.coe_add,ENNReal.coe_mul,ENNReal.coe_ofNat]
    have had := ConstructedGoldPBSRates.hadamard_rate_le (K := P) bundle enc rawHadamard
    have extraction := ConstructedGoldPBSRates.extraction_rate_le (K := ExtractionK)
      bundle rawExtractionBase extractionBuild
    simp only [add_assoc] at had extraction ⊢
    gcongr <;> exact le_rfl) (ConstructedGoldArithmeticCalibration.bundle_budget_le_132 bundle)))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPBSOutputBound
