module
public import FormalProof4FHE.HasteBoots.PackedPBSNativeBlindFactoryRiskBound
public import FormalProof4FHE.HasteBoots.PackedPBSNativeTailFactoryRiskBound
@[expose] public section

/-! Numerical composition for one complete native four-lane PBS verifier.
Both retained source families and all three comparison configurations are
constructed. No stage-failure probability or decoder association is assumed.
The final-stage estimate conservatively retains its earlier arithmetic terms. -/
namespace FormalProof4FHE.HasteBoots.PackedPBSNativeFactoryOutputBound
open OracleSpec OracleComp BinaryTree Matrix MerkleTreeMultiExtractability
open NativeRootMessage (Digest)
open scoped Classical BigOperators
open InteractiveAuthenticatedOpening RectangularVariableWidthOpening
open PaddedMixedWidthLookupOpeningFamily MixedWidthSharedLookupPCSAlgebra
noncomputable section
attribute [local irreducible] MonadAttach.support
variable {q cells rows keyLevels bits d c r k n queries accQueries monoK monoQueries zeroQueries firstHelperQueries secondHelperQueries : ℕ}
  [Fact q.Prime] {Input Cfg Response Memory CommitMemory : Type}
  [DecidableEq Input] [DecidableEq Digest] [SampleableType Digest]
  (heights : Cfg → ℕ)
  (source : RecordedPaddedSource.Parameters (ZMod q) Cfg heights 4)
  (firstHelper secondHelper : RecordedRectangularSource.Parameters (ZMod q) Cfg heights 3 4)
  (firstFits : 2+(source.front+source.suffix) ≤ firstHelper.front+firstHelper.suffix)
  (secondFits : 2+(source.front+source.suffix) ≤ secondHelper.front+secondHelper.suffix)
  [NeZero source.degree] [NeZero firstHelper.degree] [NeZero secondHelper.degree]
  [SampleableType (Fin k → Fin r → ZMod q)] [SampleableType (Fin 4 → ZMod q)]
  [SampleableType (TestMatrix (ZMod q) (2^source.front) 4)]
  [SampleableType (PackedZeroReduction.Points (ZMod q) n 4)] [SampleableType (Fin 4 → Fin 4 → ZMod q)]
variable {P : Type} [Field P] [Algebra (ZMod q) P] [Fintype P] [DecidableEq P]
  [SampleableType (ZMod q)] [SampleableType (Fin r → ZMod q)]
  [SampleableType ((Fin (2^source.front) × Fin 4) → P)]
  [SampleableType (Fin n → ZMod q)] [SampleableType (Fin 4 → ((Fin 4 → ZMod q) × ZMod q))]
variable {K LookupMessage LookupResponse HelperMemory : Type}
  [Field K] [Algebra (ZMod q) K] [Fintype K] [DecidableEq K] [SampleableType K]
  {repetitions : Fin d → ℕ} {mode : Mode}
  [SampleableType (Fin 1 → K)] [SampleableType (Fin (2+(source.front+source.suffix)) → K)]
  [∀ root, SampleableType (TestMatrix (ZMod q) (2 ^ (layout (RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source firstHelper firstFits queries firstHelperQueries) root).front) (packedWidth (3+1) (3+0) root))]
  [∀ root, SampleableType ((Fin (2 ^ (layout (RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source firstHelper firstFits queries firstHelperQueries) root).front) × Fin (packedWidth (3+1) (3+0) root)) → ZMod q)]

variable {SecondK SecondLookupMessage SecondLookupResponse SecondHelperMemory : Type}
  [Field SecondK] [Algebra (ZMod q) SecondK] [Fintype SecondK] [DecidableEq SecondK] [SampleableType SecondK]
  {secondRepetitions : Fin d → ℕ} {secondMode : Mode}
  [SampleableType (Fin 1 → SecondK)] [SampleableType (Fin (2+(source.front+source.suffix)) → SecondK)]
  [∀ root, SampleableType (TestMatrix (ZMod q) (2 ^ (layout (RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) source secondHelper secondFits queries secondHelperQueries) root).front) (packedWidth (3+1) (3+0) root))]
  [∀ root, SampleableType ((Fin (2 ^ (layout (RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) source secondHelper secondFits queries secondHelperQueries) root).front) × Fin (packedWidth (3+1) (3+0) root)) → ZMod q)]

variable {AccResponse AccP : Type}
  [Field AccP] [Algebra (ZMod q) AccP] [Fintype AccP] [DecidableEq AccP]

  [SampleableType ((Fin (2^source.front) × Fin (2^2)) → AccP)]

variable {MonoResponse MonoCommitMemory : Type}
  [SampleableType (Fin monoK → Fin (rows+1) → ZMod q)]

variable {ZeroResponse ZeroCommitMemory : Type}
  [SampleableType (Fin (cells+rows) → ZMod q)]
  [SampleableType (PackedZeroReduction.Points (ZMod q) (cells+rows) (2^2))]

variable {MonoP ZeroP : Type}
  [Field MonoP] [Algebra (ZMod q) MonoP] [Fintype MonoP] [DecidableEq MonoP]
  [Field ZeroP] [Algebra (ZMod q) ZeroP] [Fintype ZeroP] [DecidableEq ZeroP]
  [SampleableType (Fin (rows+1) → ZMod q)]
  [SampleableType ((Fin (2^source.front) × Fin (2^2)) → MonoP)]
  [SampleableType ((Fin (2^source.front) × Fin (2^2)) → ZeroP)]

variable {dimension tailQueries tailHelperQueries : ℕ}
  (tailSource : RecordedPaddedSource.Parameters (ZMod q) Cfg heights 4)
  (tailHelper : RecordedRectangularSource.Parameters (ZMod q) Cfg heights 3 4)
  (tailFits : 1+cells ≤ tailSource.front+tailSource.suffix)
  (tailHelperFits : 2+(1+cells) ≤ tailHelper.front+tailHelper.suffix)
  [NeZero tailSource.degree]
variable {InputResponse InputCommitMemory : Type}

variable {InputP : Type} [nativeInstance72 : Field InputP] [nativeInstance73 : Algebra (ZMod q) InputP] [nativeInstance74 : Fintype InputP] [nativeInstance75 : DecidableEq InputP]
  [nativeInstance76 : SampleableType ((Fin (2^tailSource.front) × Fin 4) → InputP)]

variable {FinalResponse FinalCommitMemory FinalP : Type}
  [nativeInstance77 : Field FinalP] [nativeInstance78 : Algebra (ZMod q) FinalP] [nativeInstance79 : Fintype FinalP] [nativeInstance80 : DecidableEq FinalP]

variable {ProductResponse ProductCommitMemory ProductP : Type}
  [nativeInstance84 : Field ProductP] [nativeInstance85 : Algebra (ZMod q) ProductP] [nativeInstance86 : Fintype ProductP] [nativeInstance87 : DecidableEq ProductP]
  [nativeInstance88 : SampleableType (PackedZeroReduction.Points (ZMod q) cells 4)]

  [nativeInstance90 : SampleableType (Fin cells → ZMod q)]

variable {ReconstructionResponse ReconstructionCommitMemory ReconstructionP : Type}
  [nativeInstance92 : Field ReconstructionP] [nativeInstance93 : Algebra (ZMod q) ReconstructionP] [nativeInstance94 : Fintype ReconstructionP] [nativeInstance95 : DecidableEq ReconstructionP]

variable {CompareK CompareMessage CompareHelperMemory CompareResponse : Type}
  [nativeInstance96 : Field CompareK] [nativeInstance97 : Algebra (ZMod q) CompareK] [nativeInstance98 : Fintype CompareK] [nativeInstance99 : DecidableEq CompareK] [nativeInstance100 : SampleableType CompareK]
  {compareRepetitions : Fin keyLevels → ℕ} {compareMode : Mode}
  [nativeInstance101 : SampleableType (Fin 1 → CompareK)] [nativeInstance102 : SampleableType (Fin (2+(1+cells)) → CompareK)]

variable {ExtractionResponse ExtractionCommitMemory ExtractionK : Type}
    [Field ExtractionK] [Algebra (ZMod q) ExtractionK] [Fintype ExtractionK] [DecidableEq ExtractionK]

variable
    (traceRounds : PackedAccumulatorTrace.Rounds rows)
    (stride : ℕ)
    (publicKey : NativePBS.PublicKey q (2^(cells+2)) dimension d keyLevels)
    (publicInput : NativePBS.Inputs q dimension)
    (claimed : NativeBlindRotation.Cipher q (2^(cells+2)))
    (count : traceRounds.count = dimension)
    (enc : MerkleOracle.Encoding Input Digest (List (ZMod q)))
    (length : 2^c*(2^2) = 2^(cells+2))
    (psi : ZMod q)
    (primitive : IsPrimitiveRoot psi (2^((cells+2)+1)))
    (family : PackedPBSOriginalReferences.Family (2*d))
    (inputs : PackedPBSDecompositionReferences.Inputs)
    (rawNTT : Fin (2*d+1) → Memory → AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2^2) c r k source.front source.suffix source.degree queries (heights source.tag))
    (firstSmall : (2*(2^2)-1)*2+1 ≤ q)
    (roundSmall : (2*(2^2)-1)*3+1 ≤ q)
    (hadNodes : 2*(2^2) ≤ (2*(2^2)-1)*2+1)
    (rawHadamard : AuthenticatedZeroCheck.Scheme (ZMod q) (PBSHadamard.Factor (2*d)) (PBSHadamard.Term (2*d))
    (Fin (2^2) → Fin ((2*(2^2)-1)*2+1) → ZMod q) (Fin ((2*(2^2)-1)*3+1) → ZMod q) Input Digest Cfg Response Memory CommitMemory (2^2) n source.front source.suffix source.degree queries (heights source.tag))
    (nodesEnough : 2*(2^2) ≤ q)
    (radix : ℕ)
    (rawFirst : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2*d+2) (2^2) source.front source.suffix source.degree queries (heights source.tag))
    (nativeBasis : Module.Basis (Fin (2^2)) (ZMod q) P)
    (dummy : Digest)
    (nativeEnough : source.degree ≤ Fintype.card (Fin (2^(heights source.tag))))
    (nttEpsilon : Fin (2*d+1) → ENNReal)
    (linearEpsilon : ENNReal)
    (hadSmall : (source.radius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := P) (AmbientSourceGeometry.zero source enc rawHadamard).domain) source.degree :
        Set (Fin (2^(heights source.tag)) → P)) : ℚ≥0)/3)
    (nttSmall : ∀ slot memory, (source.radius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := P) ((PackedPBSBlindSourceParameters.nttBase source enc rawNTT) slot memory).domain) source.degree :
        Set (Fin (2^(heights source.tag)) → P)) : ℚ≥0)/3)
    (linearSmall : ∀ memory, (source.radius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := P) ((PackedPBSBlindSourceParameters.linearBase source enc rawFirst) memory).domain) source.degree :
        Set (Fin (2^(heights source.tag)) → P)) : ℚ≥0)/3)
    (nttCalibrated : ∀ slot memory, HadamardNTTProbability.rate (K := P) ((PackedPBSBlindSourceParameters.nttBase source enc rawNTT) slot memory) source.radius ≤ nttEpsilon slot)
    (linearCalibrated : ∀ memory,
      (((source.front+source.suffix : ℕ) : ENNReal)*(((((2*(2^2)-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^(2^2)))) +
      ((2*d+2 : ℕ) : ENNReal)*JointMatrixOpening.error (K := P) (m := source.degree) (b := (2^2)) (queries := queries)
        ((PackedPBSBlindSourceParameters.linearBase source enc rawFirst) memory).domain source.radius ≤ linearEpsilon)
    (rawConfig : RectangularRequestLookup.Parameters (ZMod q) K LookupMessage Memory Cfg Input Digest Memory HelperMemory
      3 1 2 (source.front+source.suffix) (2*d+1) d (fun _ => 3) (fun _ => radix*2) repetitions mode)
    (characteristic : ℕ)
    [CharP K characteristic]
    (small : 2 * 1 ≤ characteristic)
    (lookupEnough : ∀ root, (RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source firstHelper firstFits queries firstHelperQueries).m root ≤ Fintype.card (Fin (2 ^ heights ((RectangularSourceGeometry.tag (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source.tag firstHelper.tag) root))))
    (fallback : Packet (ZMod q) K (3 + 1) (2*d+1) (2 + (source.front+source.suffix)) (∑ i, repetitions i))
    (behavior : RectangularStagedSharedLookup.Emission (2*d+1) (∑ i, repetitions i) Digest Memory (RequestLookupPairMiddle.Memory K HelperMemory repetitions) →
      RectangularSharedLookupPCS.Selection (ZMod q) K Memory (3 + 1) (2*d+1) (∑ i, repetitions i) (2 + (source.front+source.suffix)) →
      (root : Root (2*d+1) (∑ i, repetitions i)) → Protocol (ZMod q) Input Digest Cfg LookupResponse Memory (packedWidth (3 + 1) (3 + 0)) (RectangularSourceGeometry.symbolWidth (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) 4 4) heights (RectangularSourceGeometry.tag (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source.tag firstHelper.tag) (layout (RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source firstHelper firstFits queries firstHelperQueries)) root)
    (pairEnough : ∀ index, (fun _ => radix*2) index + 1 < Fintype.card K)
    (lookupSmall : ∀ index, (RadixComparisonParameters.configure rawConfig).active index < characteristic)
    (build : RectangularStagedSharedLookup.SourceEmission (2*d+1) Digest Memory → RequestLookupPairs.Vector K repetitions →
      OracleComp (SharedSequence.Shared Cfg Input Digest) (RectangularStagedSharedLookup.HelperEmission (∑ i, repetitions i) Digest HelperMemory))
    (distanceLarge : ∀ root, (RectangularSourceGeometry.radius source.radius firstHelper.radius) root < Fintype.card (ZMod q))
    (distance : ∀ root, 3*(RectangularSourceGeometry.radius source.radius firstHelper.radius) root <
      Code.minDist (BlockCode.code ((RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source firstHelper) root) ((RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source firstHelper firstFits queries firstHelperQueries).m root) ((RectangularSourceGeometry.symbolWidth (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) 4 4) root) :
        Set (Fin (2 ^ heights ((RectangularSourceGeometry.tag (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source.tag firstHelper.tag) root)) → Fin ((RectangularSourceGeometry.symbolWidth (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) 4 4) root) → ZMod q)))
    (rawSecondConfig : RectangularRequestLookup.Parameters (ZMod q) SecondK SecondLookupMessage Memory Cfg Input Digest Memory SecondHelperMemory
      3 1 2 (source.front+source.suffix) (2*d+1) d (fun _ => 3) (fun _ => radix*2) secondRepetitions secondMode)
    (secondCharacteristic : ℕ)
    [CharP SecondK secondCharacteristic]
    (secondSmall : 2 * 1 ≤ secondCharacteristic)
    (secondLookupEnough : ∀ root, (RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) source secondHelper secondFits queries secondHelperQueries).m root ≤ Fintype.card (Fin (2 ^ heights ((RectangularSourceGeometry.tag (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) source.tag secondHelper.tag) root))))
    (secondFallback : Packet (ZMod q) SecondK (3 + 1) (2*d+1) (2 + (source.front+source.suffix)) (∑ i, secondRepetitions i))
    (secondBehavior : RectangularStagedSharedLookup.Emission (2*d+1) (∑ i, secondRepetitions i) Digest Memory (RequestLookupPairMiddle.Memory SecondK SecondHelperMemory secondRepetitions) →
      RectangularSharedLookupPCS.Selection (ZMod q) SecondK Memory (3 + 1) (2*d+1) (∑ i, secondRepetitions i) (2 + (source.front+source.suffix)) →
      (root : Root (2*d+1) (∑ i, secondRepetitions i)) → Protocol (ZMod q) Input Digest Cfg SecondLookupResponse Memory (packedWidth (3 + 1) (3 + 0)) (RectangularSourceGeometry.symbolWidth (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) 4 4) heights (RectangularSourceGeometry.tag (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) source.tag secondHelper.tag) (layout (RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) source secondHelper secondFits queries secondHelperQueries)) root)
    (secondPairEnough : ∀ index, (fun _ => radix*2) index + 1 < Fintype.card SecondK)
    (secondLookupSmall : ∀ index, (RadixComparisonParameters.configure rawSecondConfig).active index < secondCharacteristic)
    (secondBuild : RectangularStagedSharedLookup.SourceEmission (2*d+1) Digest Memory → RequestLookupPairs.Vector SecondK secondRepetitions →
      OracleComp (SharedSequence.Shared Cfg Input Digest) (RectangularStagedSharedLookup.HelperEmission (∑ i, secondRepetitions i) Digest SecondHelperMemory))
    (secondDistanceLarge : ∀ root, (RectangularSourceGeometry.radius source.radius secondHelper.radius) root < Fintype.card (ZMod q))
    (secondDistance : ∀ root, 3*(RectangularSourceGeometry.radius source.radius secondHelper.radius) root <
      Code.minDist (BlockCode.code ((RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) source secondHelper) root) ((RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) source secondHelper secondFits queries secondHelperQueries).m root) ((RectangularSourceGeometry.symbolWidth (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) 4 4) root) :
        Set (Fin (2 ^ heights ((RectangularSourceGeometry.tag (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) source.tag secondHelper.tag) root)) → Fin ((RectangularSourceGeometry.symbolWidth (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) 4 4) root) → ZMod q)))
    (rawSecond : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
      (2*d+2) (2^2) source.front source.suffix source.degree queries (heights source.tag))
    (secondLinearEpsilon : ENNReal)
    (secondLinearSmall : ∀ memory, (source.radius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := P) ((PackedPBSBlindSourceParameters.linearBase source enc rawSecond) memory).domain) source.degree :
        Set (Fin (2^(heights source.tag)) → P)) : ℚ≥0)/3)
    (secondLinearCalibrated : ∀ memory,
      (((source.front+source.suffix : ℕ) : ENNReal)*(((((2*(2^2)-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^(2^2)))) +
      ((2*d+2 : ℕ) : ENNReal)*JointMatrixOpening.error (K := P) (m := source.degree) (b := (2^2)) (queries := queries)
        ((PackedPBSBlindSourceParameters.linearBase source enc rawSecond) memory).domain source.radius ≤ secondLinearEpsilon)
    (accumulators : Fin 4 → NativeGoldParameterStore.Reference)
    (rawAccumulator : Memory → AmbientAccumulator.Scheme (ZMod q) Input Digest Cfg AccResponse Memory Memory
      (2^2) cells rows source.front source.suffix source.degree accQueries (heights source.tag))
    (accBasis : Module.Basis (Fin (2^2)) (ZMod q) AccP)
    (accEnough : source.degree ≤ Fintype.card (Fin (2^(heights source.tag))))
    (accEpsilon : ENNReal)
    (accSmall : ∀ memory, (source.radius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := AccP) ((PackedPBSBlindSourceParameters.accumulatorFactory source enc traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed rawAccumulator) memory).domain) source.degree :
        Set (Fin (2^(heights source.tag)) → AccP)) : ℚ≥0)/3)
    (accCalibrated : ∀ memory,
      ((((1+rows)+cells : ℕ) : ENNReal) * (((((2*(2^2)-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^(2^2)))) +
        7 * JointMatrixOpening.error (K := AccP) (m := source.degree) (b := (2^2)) (queries := accQueries)
          ((PackedPBSBlindSourceParameters.accumulatorFactory source enc traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(cells+2)) stride publicInput.1 publicInput.2)) claimed rawAccumulator) memory).domain source.radius ≤ accEpsilon)
    (evaluations : PackedPBSMonomialReferences.Evaluations)
    (rawMonomial :Bool → Memory → AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg MonoResponse Memory MonoCommitMemory 4 cells (rows+1) monoK source.front source.suffix source.degree monoQueries (heights source.tag))
    (rawProduct :Memory → AuthenticatedPublicZeroCheck.Scheme (ZMod q) Bool Unit Bool (Fin 4 → Fin ((2*4-1)*2+1) → ZMod q) (Fin ((2*4-1)*3+1) → ZMod q) Input Digest Cfg ZeroResponse Memory ZeroCommitMemory 4 (cells+rows) source.front source.suffix source.degree zeroQueries (heights source.tag))
    (monoBasis : Module.Basis (Fin (2^2)) (ZMod q) MonoP)
    (monoEnough : source.degree ≤ Fintype.card (Fin (2^(heights source.tag))))
    (monoEpsilon : Bool → ENNReal)
    (monoSmall : ∀ side memory, ((fun _ => source.radius) side : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := MonoP) ((PackedPBSBlindSourceParameters.nttBase source enc rawMonomial) side memory).domain) source.degree :
        Set (Fin (2^(heights source.tag)) → MonoP)) : ℚ≥0)/3)
    (monoCalibrated : ∀ side memory,
      (((((rows+1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^monoK) +
        (cells : ENNReal)*(((((2*(2^2)-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^(2^2)))) +
      (JointMatrixOpening.error (K := MonoP) (m := source.degree) (b := 2^2) (queries := monoQueries) ((PackedPBSBlindSourceParameters.nttBase source enc rawMonomial) side memory).domain ((fun _ => source.radius) side) +
        JointMatrixOpening.error (K := MonoP) (m := source.degree) (b := 2^2) (queries := monoQueries) ((PackedPBSBlindSourceParameters.nttBase source enc rawMonomial) side memory).domain ((fun _ => source.radius) side)) ≤ monoEpsilon side)
    (zeroBasis : Module.Basis (Fin (2^2)) (ZMod q) ZeroP)
    (zeroEnough : source.degree ≤ Fintype.card (Fin (2^(heights source.tag))))
    (zeroEpsilon : ENNReal)
    (zeroSmall : ∀ memory, (source.radius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := ZeroP) ((PackedPBSBlindSourceParameters.productBase source enc rawProduct) memory).domain) source.degree : Set (Fin (2^(heights source.tag)) → ZeroP)) : ℚ≥0)/3)
    (zeroCalibrated : ∀ memory,
      ((((cells+rows) : ENNReal)/Fintype.card (ZMod q))^(2^2) +
        ((((((2*(2^2)-1)*2+1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^(2^2))) +
        ((cells+rows) : ENNReal)*((((((2*(2^2)-1)*3 : ℕ) : ENNReal)/Fintype.card (ZMod q))^(2^2)))) +
      (JointMatrixOpening.error (K := ZeroP) (m := source.degree) (b := 2^2) (queries := zeroQueries) ((PackedPBSBlindSourceParameters.productBase source enc rawProduct) memory).domain source.radius +
        JointMatrixOpening.error (K := ZeroP) (m := source.degree) (b := 2^2) (queries := zeroQueries) ((PackedPBSBlindSourceParameters.productBase source enc rawProduct) memory).domain source.radius) ≤ zeroEpsilon)
    (restricted : ∀ controlRoots : Fin (2*d) → Digest, CheckpointRecordScope.Scoped
      (fun contextTag => RecordedSourceCoherence.Shape Cfg (heights source.tag) contextTag = Skeleton.perfect (heights contextTag))
      (PackedPBSFirstReconstruction.program length psi primitive (HonestControlKeySetup.withKeys family controlRoots) inputs (PackedPBSBlindSourceParameters.nttBase source enc rawNTT)
        (AuthenticatedZeroCheck.nativeScheme q 2 firstSmall roundSmall hadNodes (AmbientSourceGeometry.zero source enc rawHadamard)) nodesEnough radix (PackedPBSBlindSourceParameters.linearBase source enc rawFirst)))
variable
     (inputReference : NativeGoldParameterStore.Reference)
    (inputLength : 2^cells*4 = 2^(cells+2)) (inputSmall : 2*4 ≤ q) (rawInputBase : Memory → AmbientKnownInput.Scheme (ZMod q) Input Digest Cfg InputResponse Memory InputCommitMemory
      4 (1+cells) tailSource.front tailSource.suffix tailSource.degree tailQueries (heights tailSource.tag))
    (inputBasis : Module.Basis (Fin 4) (ZMod q) InputP)
    (inputEnough : tailSource.degree ≤ Fintype.card (Fin (2^(heights tailSource.tag))))
     (inputEpsilon : ENNReal)

    (inputSmallDistance : ∀ memory, (tailSource.radius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := InputP) ((KeySwitchSourceFactories.known tailSource enc tailFits rawInputBase) memory).domain) tailSource.degree : Set (Fin (2^(heights tailSource.tag)) → InputP)) : ℚ≥0)/3)
    (inputCalibrated : ∀ memory,
      (((1+cells : ℕ) : ENNReal)*(((((2*4-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^4))) +
      JointMatrixOpening.error (K := InputP) (m := tailSource.degree) (b := 4) (queries := tailQueries) ((KeySwitchSourceFactories.known tailSource enc tailFits rawInputBase) memory).domain tailSource.radius ≤ inputEpsilon)

variable
    (finalFamily : PackedPBSOriginalReferences.Family keyLevels) (finalNodes : 2*4 ≤ q)
    (finalLength : 2^cells*4 = 2^(cells+2))
    (rawFinalBase : Fin (keyLevels+1) → Memory → PaddedNTT.Scheme (ZMod q) Input Digest Cfg FinalResponse Memory FinalCommitMemory heights 4 cells 1 4)
    (finalBuild : (index : Fin (keyLevels+1)) → (memory : Memory) → ((Bool → Digest) × FinalCommitMemory) →
      AuthenticatedNTT.Packet (ZMod q) Memory cells 4 1 4 → (side : Bool) →
        NativeBatchVerifier.Protocol (ZMod q) Input Digest Cfg FinalResponse Memory 4 tailSource.front tailSource.suffix 4
          tailSource.degree tailQueries (heights tailSource.tag))

     [nativeInstance120 : ∀ index memory side, NeZero (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code side).m]
    [nativeInstance121 : SampleableType ((Fin (2^tailSource.front) × Fin 4) → FinalP)]
    (finalBasis : Module.Basis (Fin 4) (ZMod q) FinalP)
    (finalEnough : ∀ index memory side, (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code side).m ≤
      Fintype.card (Fin (2^heights (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).tag side))))

     (finalEpsilon : Fin (keyLevels+1) → ENNReal)
    (finalSmall : ∀ index memory side, ((fun _ _ _ => tailSource.radius) index memory side : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := FinalP) (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).domain side))
        (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code side).m : Set (Fin (2^heights (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).tag side)) → FinalP)) : ℚ≥0)/3)
    (finalCalibrated : ∀ index memory,
      ((((1 : ENNReal)/Fintype.card (ZMod q))^4) + (cells : ENNReal)*(((((2*4-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^4))) +
      (JointMatrixOpening.error (K := FinalP) (m := (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code false).m) (b := 4)
          (queries := (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code false).queries) (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).domain false) ((fun _ _ _ => tailSource.radius) index memory false) +
        JointMatrixOpening.error (K := FinalP) (m := (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code true).m) (b := 4)
          (queries := (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code true).queries) (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).domain true) ((fun _ _ _ => tailSource.radius) index memory true)) ≤ finalEpsilon index)

variable
    (productFirstSmall : (2*4-1)*2+1 ≤ q) (productRoundSmall : (2*4-1)*3+1 ≤ q)
    (productNodes : 2*4 ≤ (2*4-1)*2+1)
    (rawProductBase : Memory → KeySwitchPaddedProduct.Scheme (q := q) (d := keyLevels) (b := 4) (n := cells)
      (Input := Input) (Cfg := Cfg) (Response := ProductResponse) (Memory := Memory) (CommitMemory := ProductCommitMemory) (heights := heights))
    (productBuild : (memory : Memory) → ((PBSHadamard.Factor keyLevels → Digest) × ProductCommitMemory) →
      PreparedZeroTerminal.Packet (ZMod q) (PBSHadamard.Factor keyLevels) Memory 4 cells → (factor : PBSHadamard.Factor keyLevels) →
        HeterogeneousSingleOpening.Protocol (ZMod q) Input Digest Cfg ProductResponse Memory 4 heights
          (fun _ => tailSource.tag) (PaddedSourceGeometry.code (KeySwitchSourceFactories.geometry tailSource
            (PBSHadamard.Factor keyLevels) (cells+1) ((Nat.add_comm cells 1).le.trans tailFits) tailQueries)) factor)

    [nativeInstance124 : ∀ memory factor, NeZero (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawProductBase productBuild) memory).code factor).m]
    [nativeInstance125 : SampleableType ((Fin (2^tailSource.front) × Fin 4) → ProductP)]
    (productBasis : Module.Basis (Fin 4) (ZMod q) ProductP)
    (productEnough : ∀ memory factor, (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawProductBase productBuild) memory).code factor).m ≤ Fintype.card (Fin (2^heights (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawProductBase productBuild) memory).tag factor))))

     (productEpsilon : ENNReal)
    (productSmall : ∀ memory factor, ((fun _ _ => tailSource.radius) memory factor : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := ProductP) (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawProductBase productBuild) memory).domain factor))
        (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawProductBase productBuild) memory).code factor).m : Set (Fin (2^heights (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawProductBase productBuild) memory).tag factor)) → ProductP)) : ℚ≥0)/3)
    (productCalibrated : ∀ memory,
      (((cells : ENNReal)/Fintype.card (ZMod q))^4 + ((((((2*4-1)*2+1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^4)) +
        (cells : ENNReal)*((((((2*4-1)*3 : ℕ) : ENNReal)/Fintype.card (ZMod q))^4))) +
      ((PBSHadamard.factors keyLevels).map (fun factor => JointMatrixOpening.error (K := ProductP) (m := (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawProductBase productBuild) memory).code factor).m)
        (b := 4) (queries := (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawProductBase productBuild) memory).code factor).queries) (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawProductBase productBuild) memory).domain factor) ((fun _ _ => tailSource.radius) memory factor))).sum ≤ productEpsilon)

variable
    (rawReconstructionBase : Memory → PaddedLinear.Scheme (ZMod q) Input Digest Cfg ReconstructionResponse Memory ReconstructionCommitMemory heights (2*keyLevels+2) 4 (1+cells))
    (reconstructionBuild : (memory : Memory) → ((Fin (2*keyLevels+2) → Digest) × ReconstructionCommitMemory) →
      PackedLinearOracle.Packet (ZMod q) (Fin (2*keyLevels+2)) Memory 4 (1+cells) → (factor : Fin (2*keyLevels+2)) →
        SingletonOpening.Protocol (ZMod q) Input Digest Cfg ReconstructionResponse Memory 4 tailSource.front tailSource.suffix
          tailSource.degree tailQueries (heights tailSource.tag))

    [nativeInstance128 : ∀ memory factor, NeZero (((KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild) memory).code factor).m]
    [nativeInstance129 : SampleableType ((Fin (2^tailSource.front) × Fin 4) → ReconstructionP)]
    (reconstructionBasis : Module.Basis (Fin 4) (ZMod q) ReconstructionP)
    (reconstructionEnough : ∀ memory factor, (((KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild) memory).code factor).m ≤ Fintype.card (Fin (2^heights (((KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild) memory).tag factor))))

     (reconstructionEpsilon : ENNReal)
    (reconstructionSmall : ∀ memory factor, ((fun _ _ => tailSource.radius) memory factor : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := ReconstructionP) (((KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild) memory).domain factor))
        (((KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild) memory).code factor).m : Set (Fin (2^heights (((KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild) memory).tag factor)) → ReconstructionP)) : ℚ≥0)/3)
    (reconstructionCalibrated : ∀ memory,
      ((1+cells : ℕ) : ENNReal)*(((((2*4-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^4)) +
      ((AuthenticatedLinear.factors (2*keyLevels+2)).map (fun factor => JointMatrixOpening.error (K := ReconstructionP) (m := (((KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild) memory).code factor).m)
        (b := 4) (queries := (((KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild) memory).code factor).queries) (((KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild) memory).domain factor) ((fun _ _ => tailSource.radius) memory factor))).sum ≤ reconstructionEpsilon)

variable

    [nativeInstance130 : ∀ root : PaddedMixedWidthLookupOpeningFamily.Root (2*keyLevels+1) (∑ i, compareRepetitions i), NeZero ((LogicalRectangularSourceGeometry.symbolWidth (e := 3) (padding := 1) (symbols := 4) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i))) root)]
    [nativeInstance131 : ∀ root, NeZero (PaddedMixedWidthLookupOpeningFamily.layout (LogicalRectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper tailFits tailHelperFits tailQueries tailHelperQueries) root).m]

    (rawCompareConfig : Memory → RectangularRequestLookup.Parameters (ZMod q) CompareK CompareMessage Memory Cfg Input Digest Memory CompareHelperMemory
      3 1 2 (1+cells) (2*keyLevels+1) keyLevels (fun _ => 3) (fun _ => (2^bits)*2) compareRepetitions compareMode)
    (compareP : ℕ) [nativeInstance135 : CharP CompareK compareP] (compareSmall : 2*1 ≤ compareP)

    (compareEnough : ∀ root, (LogicalRectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper tailFits tailHelperFits tailQueries tailHelperQueries).m root ≤ Fintype.card (Fin (2^heights ((LogicalRectangularSourceGeometry.tag (e := 3) (padding := 1) (helperPadding := 0) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper) root))))

    (compareFallback : PaddedMixedWidthLookupOpeningFamily.Packet (ZMod q) CompareK (3+1) (2*keyLevels+1) (2+(1+cells)) (∑ i, compareRepetitions i))
    (compareBehavior : Memory → RectangularStagedSharedLookup.Emission (2*keyLevels+1) (∑ i, compareRepetitions i) Digest Memory
        (RequestLookupPairMiddle.Memory CompareK CompareHelperMemory compareRepetitions) →
      RectangularSharedLookupPCS.Selection (ZMod q) CompareK Memory (3+1) (2*keyLevels+1) (∑ i, compareRepetitions i) (2+(1+cells)) →
      (root : PaddedMixedWidthLookupOpeningFamily.Root (2*keyLevels+1) (∑ i, compareRepetitions i)) →
      RectangularVariableWidthOpening.Protocol (ZMod q) Input Digest Cfg CompareResponse Memory (PaddedMixedWidthLookupOpeningFamily.packedWidth (3+1) (3+0)) (LogicalRectangularSourceGeometry.symbolWidth (e := 3) (padding := 1) (symbols := 4) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i))) heights (LogicalRectangularSourceGeometry.tag (e := 3) (padding := 1) (helperPadding := 0) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper) (PaddedMixedWidthLookupOpeningFamily.layout (LogicalRectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper tailFits tailHelperFits tailQueries tailHelperQueries)) root)
    (comparePairEnough : ∀ index, (fun _ => (2^bits)*2) index+1 < Fintype.card CompareK)
    (compareLookupSmall : ∀ memory index, ((fun memory => RadixComparisonParameters.configure (rawCompareConfig memory)) memory).active index < compareP)
    (compareBuild : Memory → RectangularStagedSharedLookup.SourceEmission (2*keyLevels+1) Digest Memory →
      RequestLookupPairs.Vector CompareK compareRepetitions → OracleComp (SharedSequence.Shared Cfg Input Digest)
        (RectangularStagedSharedLookup.HelperEmission (∑ i, compareRepetitions i) Digest CompareHelperMemory))
    (compareDistanceLarge : ∀ root, (LogicalRectangularSourceGeometry.radius tailSource.radius tailHelper.radius) root < Fintype.card (ZMod q))
    (compareDistance : ∀ root, 3*(LogicalRectangularSourceGeometry.radius tailSource.radius tailHelper.radius) root <
      Code.minDist (BlockCode.code ((LogicalRectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper) root) ((LogicalRectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper tailFits tailHelperFits tailQueries tailHelperQueries).m root) ((LogicalRectangularSourceGeometry.symbolWidth (e := 3) (padding := 1) (symbols := 4) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i))) root) :
        Set (Fin (2^heights ((LogicalRectangularSourceGeometry.tag (e := 3) (padding := 1) (helperPadding := 0) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper) root)) → Fin ((LogicalRectangularSourceGeometry.symbolWidth (e := 3) (padding := 1) (symbols := 4) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i))) root) → ZMod q)))

    (finalRadixLarge : 1 < 2^bits) (finalRadixSmall : 2^bits < q) (switchEnough : q-1 < (2^bits)^keyLevels)

attribute [local irreducible] prEvent PackedPBSJointSetupExtraction.witness PackedPBSJointSetupIncrement.witness RetainedCanonicalOutput.Wrong RetainedCanonicalOutput.Risk PackedPBSKeySwitchExtraction.SelectedNTT.known PackedPBSKeySwitchExtraction.SelectedNTT.ntt PackedPBSKeySwitchExtraction.Frame.comparison PaddedPublicZeroCheck.witness
variable
    (extractionLog : cells+2 = cells+2) (positive : 0 < dimension)
    (output : NativePublic.Ciphertext q dimension)
    (extractionFirstSmall : (2*(2^2)-1)*2+1 ≤ q)
    (extractionRoundSmall : (2*(2^2)-1)*3+1 ≤ q)
    (extractionNodes : 2*(2^2) ≤ (2*(2^2)-1)*2+1)
    (rawExtractionBase : Memory → KeySwitchPaddedExtraction.Scheme (q := q) (c := cells) (lanes := 2)
      (Input := Input) (Cfg := Cfg) (Response := ExtractionResponse) (Memory := Memory) (CommitMemory := ExtractionCommitMemory) (heights := heights))
    (extractionBuild : (memory : Memory) → ((Unit → Digest) × ExtractionCommitMemory) →
      PreparedPublicZeroTerminal.Packet (ZMod q) Unit Memory 4 cells → (factor : Unit) →
        SingletonOpening.Protocol (ZMod q) Input Digest Cfg ExtractionResponse Memory 4 tailSource.front tailSource.suffix
          tailSource.degree tailQueries (heights tailSource.tag))
    [SampleableType ((Fin (2^tailSource.front) × Fin 4) → ExtractionK)]
    (extractionBasis : Module.Basis (Fin 4) (ZMod q) ExtractionK)
    (extractionEnough : ∀ memory factor, (((KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawExtractionBase extractionBuild) memory).code factor).m ≤ Fintype.card (Fin (2^heights (((KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawExtractionBase extractionBuild) memory).tag factor))))

    (extractionSmall : ∀ memory factor, ((fun _ _ => tailSource.radius) memory factor : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := ExtractionK) (((KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawExtractionBase extractionBuild) memory).domain factor)) (((KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawExtractionBase extractionBuild) memory).code factor).m :
        Set (Fin (2^heights (((KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawExtractionBase extractionBuild) memory).tag factor)) → ExtractionK)) : ℚ≥0)/3)
    (shape : dimension ≤ 2^(cells+2))
variable [nativePublicDigestFinite : Fintype Digest]

variable (coefficients : c = cells) (nttRows : r = rows+1) (dimensions : (rows+1)+cells = n+1)
  (radixLarge : 1 < radix) (radixSmall : radix < q) (enough : q-1 < radix^d)
  (brBits : ℕ) (radix_eq : radix = 2^brBits)

/-- The derived canonical tail rate at the same original source factories and
actual public accumulator as the numerical blind bound. -/
abbrev safe_tail_probability_le :=
  letI : ∀ root : Root (2*d+1) (∑ i, repetitions i), NeZero (RectangularSourceGeometry.symbolWidth (count := 2*d+1) (repetitions := ∑ i, repetitions i) 4 4 root) := by
    intro root
    cases root with
    | inl sourceIndex => exact inferInstanceAs (NeZero 4)
    | inr job => exact inferInstanceAs (NeZero 4)
  letI : ∀ root : Root (2*d+1) (∑ i, secondRepetitions i), NeZero (RectangularSourceGeometry.symbolWidth (count := 2*d+1) (repetitions := ∑ i, secondRepetitions i) 4 4 root) := by
    intro root
    cases root with
    | inl sourceIndex => exact inferInstanceAs (NeZero 4)
    | inr job => exact inferInstanceAs (NeZero 4)
  letI : ∀ root : Root (2*d+1) (∑ i, repetitions i), NeZero (layout (RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source firstHelper firstFits queries firstHelperQueries) root).m := by
    intro root
    cases root with
    | inl sourceIndex => exact inferInstanceAs (NeZero source.degree)
    | inr job => exact inferInstanceAs (NeZero firstHelper.degree)
  letI : ∀ root : Root (2*d+1) (∑ i, secondRepetitions i), NeZero (layout (RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) source secondHelper secondFits queries secondHelperQueries) root).m := by
    intro root
    cases root with
    | inl sourceIndex => exact inferInstanceAs (NeZero source.degree)
    | inr job => exact inferInstanceAs (NeZero secondHelper.degree)
  PackedPBSNativeTailFactoryRiskBound.safe_tail_probability_le
    (dimension := dimension)
    (q := q)
    (finalC := cells)
    (bits := bits)
    (d := d)
    (b := 4)
    (c := c)
    (r := r)
    (k := k)
    (n := n)
    (front := source.front)
    (suffix := source.suffix)
    (m := source.degree)
    (queries := queries)
    (height := (heights source.tag))
    (Input := Input)
    (Cfg := Cfg)
    (Response := Response)
    (Memory := Memory)
    (CommitMemory := CommitMemory)
    (P := P)
    (K := K)
    (LookupMessage := LookupMessage)
    (LookupResponse := LookupResponse)
    (HelperMemory := HelperMemory)
    (e := 3)
    (padding := 1)
    (helperPadding := 0)
    (lookupC := 2)
    (lookupRow := (source.front+source.suffix))
    (requests := d)
    (widths := (fun _ => 3))
    (sizes := (fun _ => radix*2))
    (repetitions := repetitions)
    (mode := mode)
    (heights := heights)
    (tag := (RectangularSourceGeometry.tag (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source.tag firstHelper.tag))
    (g := (RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source firstHelper firstFits queries firstHelperQueries))
    (symbolWidth := (RectangularSourceGeometry.symbolWidth (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) 4 4))
    (SecondK := SecondK)
    (SecondLookupMessage := SecondLookupMessage)
    (SecondLookupResponse := SecondLookupResponse)
    (SecondHelperMemory := SecondHelperMemory)
    (secondE := 3)
    (secondPadding := 1)
    (secondHelperPadding := 0)
    (secondLookupC := 2)
    (secondLookupRow := (source.front+source.suffix))
    (secondRequests := d)
    (secondWidths := (fun _ => 3))
    (secondSizes := (fun _ => radix*2))
    (secondRepetitions := secondRepetitions)
    (secondMode := secondMode)
    (secondTag := (RectangularSourceGeometry.tag (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) source.tag secondHelper.tag))
    (secondG := (RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) source secondHelper secondFits queries secondHelperQueries))
    (secondSymbolWidth := (RectangularSourceGeometry.symbolWidth (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) 4 4))
    (tailQueries := tailQueries)
    (tailHelperQueries := tailHelperQueries)
    (tailSource := tailSource)
    (tailHelper := tailHelper)
    (tailFits := tailFits)
    (tailHelperFits := tailHelperFits)
    (lanes := 2)
    (cells := cells)
    (rows := rows)
    (rounds := traceRounds.count)
    (AccResponse := AccResponse)
    (AccP := AccP)
    (accFront := source.front)
    (accSuffix := source.suffix)
    (accM := source.degree)
    (accQueries := accQueries)
    (accHeight := (heights source.tag))
    (MonoResponse := MonoResponse)
    (MonoCommitMemory := MonoCommitMemory)
    (monoK := monoK)
    (monoFront := source.front)
    (monoSuffix := source.suffix)
    (monoM := source.degree)
    (monoQueries := monoQueries)
    (monoHeight := (heights source.tag))
    (ZeroResponse := ZeroResponse)
    (ZeroCommitMemory := ZeroCommitMemory)
    (zeroFront := source.front)
    (zeroSuffix := source.suffix)
    (zeroM := source.degree)
    (zeroQueries := zeroQueries)
    (zeroHeight := (heights source.tag))
    (MonoP := MonoP)
    (ZeroP := ZeroP)
    (InputResponse := InputResponse)
    (InputCommitMemory := InputCommitMemory)
    (InputP := InputP)
    (FinalResponse := FinalResponse)
    (FinalCommitMemory := FinalCommitMemory)
    (FinalP := FinalP)
    (finalD := keyLevels)
    (ProductResponse := ProductResponse)
    (ProductCommitMemory := ProductCommitMemory)
    (ProductP := ProductP)
    (ReconstructionResponse := ReconstructionResponse)
    (ReconstructionCommitMemory := ReconstructionCommitMemory)
    (ReconstructionP := ReconstructionP)
    (CompareK := CompareK)
    (CompareMessage := CompareMessage)
    (CompareHelperMemory := CompareHelperMemory)
    (CompareResponse := CompareResponse)
    (compareRepetitions := compareRepetitions)
    (compareMode := compareMode)
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (claimed := claimed)
    (traceRounds := traceRounds)
    (publicLength := (Nat.pow_add 2 cells 2).symm)
    (accBehavior := (fun memory => AmbientSourceGeometry.accumulator source enc (rawAccumulator memory)))
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (base := (PackedPBSBlindSourceParameters.nttBase source enc rawNTT))
    (firstSmall := firstSmall)
    (roundSmall := roundSmall)
    (hadNodes := hadNodes)
    (hs := (AmbientSourceGeometry.zero source enc rawHadamard))
    (nodesEnough := nodesEnough)
    (radix := (radix : ZMod q))
    (linearBase := (PackedPBSBlindSourceParameters.linearBase source enc rawFirst))
    (nativeBasis := nativeBasis)
    (dummy := dummy)
    (nativeEnough := nativeEnough)
    (nativeCapacity := source.capacity)
    (nativeRadius := source.radius)
    (nttEpsilon := nttEpsilon)
    (linearEpsilon := linearEpsilon)
    (nttEncoding := (by intros; rfl))
    (linearEncoding := (by intros; rfl))
    (hadSmall := hadSmall)
    (nttSmall := nttSmall)
    (linearSmall := linearSmall)
    (nttCalibrated := nttCalibrated)
    (linearCalibrated := linearCalibrated)
    (config := (RadixComparisonParameters.configure rawConfig))
    (p := characteristic)
    (small := small)
    (domain := (RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source firstHelper))
    (lookupEnough := lookupEnough)
    (lookupCapacity := (RectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) source firstHelper firstFits queries firstHelperQueries))
    (lookupRadius := (RectangularSourceGeometry.radius source.radius firstHelper.radius))
    (fallback := fallback)
    (behavior := behavior)
    (pairEnough := pairEnough)
    (lookupSmall := lookupSmall)
    (build := build)
    (distanceLarge := distanceLarge)
    (distance := distance)
    (secondConfig := (RadixComparisonParameters.configure rawSecondConfig))
    (secondP := secondCharacteristic)
    (secondSmall := secondSmall)
    (secondDomain := (RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) (count := (2*d+1)) (repetitions := (∑ i, secondRepetitions i)) source secondHelper))
    (secondLookupEnough := secondLookupEnough)
    (secondLookupCapacity := (RectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) source secondHelper secondFits queries secondHelperQueries))
    (secondLookupRadius := (RectangularSourceGeometry.radius source.radius secondHelper.radius))
    (secondFallback := secondFallback)
    (secondBehavior := secondBehavior)
    (secondPairEnough := secondPairEnough)
    (secondLookupSmall := secondLookupSmall)
    (secondBuild := secondBuild)
    (secondDistanceLarge := secondDistanceLarge)
    (secondDistance := secondDistance)
    (secondBase := (PackedPBSBlindSourceParameters.linearBase source enc rawSecond))
    (secondLinearEpsilon := secondLinearEpsilon)
    (secondGeometry := (by intros; rfl))
    (secondLinearSmall := secondLinearSmall)
    (secondLinearCalibrated := secondLinearCalibrated)
    (accumulators := accumulators)
    (accBasis := accBasis)
    (accEnough := accEnough)
    (accCapacity := source.capacity)
    (accRadius := source.radius)
    (accEpsilon := accEpsilon)
    (accGeometry := (by intros; rfl))
    (accSmall := accSmall)
    (accCalibrated := accCalibrated)
    (monoLength := (Nat.pow_add 2 cells 2).symm)
    (evaluations := evaluations)
    (monoBase := (PackedPBSBlindSourceParameters.nttBase source enc rawMonomial))
    (zeroFirstSmall := firstSmall)
    (zeroRoundSmall := roundSmall)
    (zeroNodesEnough := hadNodes)
    (rotations := (PublicBlindRotationLog.publicRotations (cells := cells) (lanes := 2) rfl traceRounds count stride publicInput))
    (zeroBase := (PackedPBSBlindSourceParameters.productBase source enc rawProduct))
    (monoBasis := monoBasis)
    (monoEnough := monoEnough)
    (monoCapacity := source.capacity)
    (monoRadius := (fun _ => source.radius))
    (monoEpsilon := monoEpsilon)
    (monoGeometry := (by intros; rfl))
    (monoSmall := monoSmall)
    (monoCalibrated := monoCalibrated)
    (zeroBasis := zeroBasis)
    (zeroEnough := zeroEnough)
    (zeroCapacity := source.capacity)
    (zeroRadius := source.radius)
    (zeroEpsilon := zeroEpsilon)
    (zeroGeometry := (by intros; rfl))
    (zeroSmall := zeroSmall)
    (zeroCalibrated := zeroCalibrated)
    (accLength := (Nat.pow_add 2 cells 2).symm)
    (inputReference := inputReference)
    (inputLength := inputLength)
    (inputSmall := inputSmall)
    (rawInputBase := rawInputBase)
    (inputBasis := inputBasis)
    (inputEnough := inputEnough)
    (inputEpsilon := inputEpsilon)
    (inputSmallDistance := inputSmallDistance)
    (inputCalibrated := inputCalibrated)
    (finalFamily := finalFamily)
    (finalNodes := finalNodes)
    (finalLength := finalLength)
    (rawFinalBase := rawFinalBase)
    (finalBuild := finalBuild)
    (finalBasis := finalBasis)
    (finalEnough := finalEnough)
    (finalEpsilon := finalEpsilon)
    (finalSmall := finalSmall)
    (finalCalibrated := finalCalibrated)
    (productFirstSmall := productFirstSmall)
    (productRoundSmall := productRoundSmall)
    (productNodes := productNodes)
    (rawProductBase := rawProductBase)
    (productBuild := productBuild)
    (productBasis := productBasis)
    (productEnough := productEnough)
    (productEpsilon := productEpsilon)
    (productSmall := productSmall)
    (productCalibrated := productCalibrated)
    (rawReconstructionBase := rawReconstructionBase)
    (reconstructionBuild := reconstructionBuild)
    (reconstructionBasis := reconstructionBasis)
    (reconstructionEnough := reconstructionEnough)
    (reconstructionEpsilon := reconstructionEpsilon)
    (reconstructionSmall := reconstructionSmall)
    (reconstructionCalibrated := reconstructionCalibrated)
    (restricted := restricted)
    (rawCompareConfig := rawCompareConfig)
    (compareP := compareP)
    (compareSmall := compareSmall)
    (compareEnough := compareEnough)
    (compareFallback := compareFallback)
    (compareBehavior := compareBehavior)
    (comparePairEnough := comparePairEnough)
    (compareLookupSmall := compareLookupSmall)
    (compareBuild := compareBuild)
    (compareDistanceLarge := compareDistanceLarge)
    (compareDistance := compareDistance)
    (controlParameters := (PackedPBSHonestControlKeys.parameters (AuthenticatedZeroCheck.nativeScheme q 2 firstSmall roundSmall hadNodes (AmbientSourceGeometry.zero source enc rawHadamard)) (RectangularPBSComparisonStage.scheme (helperPadding := 0) (g := (RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source firstHelper firstFits queries firstHelperQueries)) (heights := heights) (tag := (RectangularSourceGeometry.tag (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source.tag firstHelper.tag)) (symbolWidth := (RectangularSourceGeometry.symbolWidth (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) 4 4)) enc (RadixComparisonParameters.configure rawConfig) characteristic small (RectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4) (count := (2*d+1)) (repetitions := (∑ i, repetitions i)) source firstHelper) fallback behavior pairEnough build) source.capacity source.radius (fun _ => rfl)))
    (controls := (PublicBlindRotationLog.publicControls (cells := cells) (lanes := 2) rfl publicKey))
    (radixLarge := finalRadixLarge)
    (radixSmall := finalRadixSmall)
    (enough := switchEnough)
    (ExtractionResponse := ExtractionResponse)
    (ExtractionCommitMemory := ExtractionCommitMemory)
    (ExtractionK := ExtractionK)
    (extractionLog := extractionLog)
    (positive := positive)
    (output := output)
    (extractionFirstSmall := extractionFirstSmall)
    (extractionRoundSmall := extractionRoundSmall)
    (extractionNodes := extractionNodes)
    (rawExtractionBase := rawExtractionBase)
    (extractionBuild := extractionBuild)
    (extractionBasis := extractionBasis)
    (extractionEnough := extractionEnough)
    (extractionSmall := extractionSmall)
    (shape := shape)


/-- The caller-visible incorrect canonical PBS output has one complete-history
charge and numerical blind/tail rates; no residual arithmetic-failure event. -/
abbrev charged_output_probability_le :=
  let split := PackedPBSNativeBlindFactoryRiskBound.charged_output_probability_le
    (q := q)
    (cells := cells)
    (rows := rows)
    (keyLevels := keyLevels)
    (bits := bits)
    (d := d)
    (c := c)
    (r := r)
    (k := k)
    (n := n)
    (queries := queries)
    (accQueries := accQueries)
    (monoK := monoK)
    (monoQueries := monoQueries)
    (zeroQueries := zeroQueries)
    (firstHelperQueries := firstHelperQueries)
    (secondHelperQueries := secondHelperQueries)
    (Input := Input)
    (Cfg := Cfg)
    (Response := Response)
    (Memory := Memory)
    (CommitMemory := CommitMemory)
    (heights := heights)
    (source := source)
    (firstHelper := firstHelper)
    (secondHelper := secondHelper)
    (firstFits := firstFits)
    (secondFits := secondFits)
    (P := P)
    (K := K)
    (LookupMessage := LookupMessage)
    (LookupResponse := LookupResponse)
    (HelperMemory := HelperMemory)
    (repetitions := repetitions)
    (mode := mode)
    (SecondK := SecondK)
    (SecondLookupMessage := SecondLookupMessage)
    (SecondLookupResponse := SecondLookupResponse)
    (SecondHelperMemory := SecondHelperMemory)
    (secondRepetitions := secondRepetitions)
    (secondMode := secondMode)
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
    (inputFront := tailSource.front)
    (inputSuffix := tailSource.suffix)
    (inputM := tailSource.degree)
    (inputQueries := tailQueries)
    (inputHeight := (heights tailSource.tag))
    (FinalResponse := FinalResponse)
    (FinalCommitMemory := FinalCommitMemory)
    (ProductResponse := ProductResponse)
    (ProductCommitMemory := ProductCommitMemory)
    (ReconstructionResponse := ReconstructionResponse)
    (ReconstructionCommitMemory := ReconstructionCommitMemory)
    (compareRepetitions := compareRepetitions)
    (dimension := dimension)
    (ExtractionResponse := ExtractionResponse)
    (ExtractionCommitMemory := ExtractionCommitMemory)
    (traceRounds := traceRounds)
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (claimed := claimed)
    (count := count)
    (enc := enc)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (rawNTT := rawNTT)
    (firstSmall := firstSmall)
    (roundSmall := roundSmall)
    (hadNodes := hadNodes)
    (rawHadamard := rawHadamard)
    (nodesEnough := nodesEnough)
    (radix := radix)
    (rawFirst := rawFirst)
    (nativeBasis := nativeBasis)
    (dummy := dummy)
    (nativeEnough := nativeEnough)
    (nttEpsilon := nttEpsilon)
    (linearEpsilon := linearEpsilon)
    (hadSmall := hadSmall)
    (nttSmall := nttSmall)
    (linearSmall := linearSmall)
    (nttCalibrated := nttCalibrated)
    (linearCalibrated := linearCalibrated)
    (rawConfig := rawConfig)
    (characteristic := characteristic)
    (small := small)
    (lookupEnough := lookupEnough)
    (fallback := fallback)
    (behavior := behavior)
    (pairEnough := pairEnough)
    (lookupSmall := lookupSmall)
    (build := build)
    (distanceLarge := distanceLarge)
    (distance := distance)
    (rawSecondConfig := rawSecondConfig)
    (secondCharacteristic := secondCharacteristic)
    (secondSmall := secondSmall)
    (secondLookupEnough := secondLookupEnough)
    (secondFallback := secondFallback)
    (secondBehavior := secondBehavior)
    (secondPairEnough := secondPairEnough)
    (secondLookupSmall := secondLookupSmall)
    (secondBuild := secondBuild)
    (secondDistanceLarge := secondDistanceLarge)
    (secondDistance := secondDistance)
    (rawSecond := rawSecond)
    (secondLinearEpsilon := secondLinearEpsilon)
    (secondLinearSmall := secondLinearSmall)
    (secondLinearCalibrated := secondLinearCalibrated)
    (accumulators := accumulators)
    (rawAccumulator := rawAccumulator)
    (accBasis := accBasis)
    (accEnough := accEnough)
    (accEpsilon := accEpsilon)
    (accSmall := accSmall)
    (accCalibrated := accCalibrated)
    (evaluations := evaluations)
    (rawMonomial := rawMonomial)
    (rawProduct := rawProduct)
    (monoBasis := monoBasis)
    (monoEnough := monoEnough)
    (monoEpsilon := monoEpsilon)
    (monoSmall := monoSmall)
    (monoCalibrated := monoCalibrated)
    (zeroBasis := zeroBasis)
    (zeroEnough := zeroEnough)
    (zeroEpsilon := zeroEpsilon)
    (zeroSmall := zeroSmall)
    (zeroCalibrated := zeroCalibrated)
    (restricted := restricted)
    (setupParameters := (fun _ => tailSource))
    (inputReference := inputReference)
    (inputLength := inputLength)
    (inputSmall := inputSmall)
    (inputBase := (KeySwitchSourceFactories.known tailSource enc tailFits rawInputBase))
    (finalFamily := finalFamily)
    (finalNodes := finalNodes)
    (finalLength := finalLength)
    (finalBase := (KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild))
    (productFirstSmall := productFirstSmall)
    (productRoundSmall := productRoundSmall)
    (productNodes := productNodes)
    (productBase := (KeySwitchSourceFactories.product tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawProductBase productBuild))
    (reconstructionBase := (KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild))
    (comparisonBase := (fun memory => RectangularPBSComparisonStage.scheme (helperPadding := 0) (heights := heights) (g := (LogicalRectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper tailFits tailHelperFits tailQueries tailHelperQueries)) (tag := (LogicalRectangularSourceGeometry.tag (e := 3) (padding := 1) (helperPadding := 0) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper)) (symbolWidth := (LogicalRectangularSourceGeometry.symbolWidth (e := 3) (padding := 1) (symbols := 4) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i)))) enc (RadixComparisonParameters.configure (rawCompareConfig memory)) compareP compareSmall (LogicalRectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (count := (2*keyLevels+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper) compareFallback (compareBehavior memory) comparePairEnough (compareBuild memory)))
    (extractionLog := extractionLog)
    (positive := positive)
    (output := output)
    (extractionFirstSmall := extractionFirstSmall)
    (extractionRoundSmall := extractionRoundSmall)
    (extractionNodes := extractionNodes)
    (extractionBase := (KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm cells 1).le.trans tailFits) rawExtractionBase extractionBuild))
    (coefficients := coefficients)
    (nttRows := nttRows)
    (dimensions := dimensions)
    (radixLarge := radixLarge)
    (radixSmall := radixSmall)
    (enough := enough)
    (brBits := brBits)
    (radix_eq := radix_eq)
    (shape := shape)
  let covered := safe_tail_probability_le
    (q := q)
    (cells := cells)
    (rows := rows)
    (keyLevels := keyLevels)
    (bits := bits)
    (d := d)
    (c := c)
    (r := r)
    (k := k)
    (n := n)
    (queries := queries)
    (accQueries := accQueries)
    (monoK := monoK)
    (monoQueries := monoQueries)
    (zeroQueries := zeroQueries)
    (firstHelperQueries := firstHelperQueries)
    (secondHelperQueries := secondHelperQueries)
    (Input := Input)
    (Cfg := Cfg)
    (Response := Response)
    (Memory := Memory)
    (CommitMemory := CommitMemory)
    (heights := heights)
    (source := source)
    (firstHelper := firstHelper)
    (secondHelper := secondHelper)
    (firstFits := firstFits)
    (secondFits := secondFits)
    (P := P)
    (K := K)
    (LookupMessage := LookupMessage)
    (LookupResponse := LookupResponse)
    (HelperMemory := HelperMemory)
    (repetitions := repetitions)
    (mode := mode)
    (SecondK := SecondK)
    (SecondLookupMessage := SecondLookupMessage)
    (SecondLookupResponse := SecondLookupResponse)
    (SecondHelperMemory := SecondHelperMemory)
    (secondRepetitions := secondRepetitions)
    (secondMode := secondMode)
    (AccResponse := AccResponse)
    (AccP := AccP)
    (MonoResponse := MonoResponse)
    (MonoCommitMemory := MonoCommitMemory)
    (ZeroResponse := ZeroResponse)
    (ZeroCommitMemory := ZeroCommitMemory)
    (MonoP := MonoP)
    (ZeroP := ZeroP)
    (dimension := dimension)
    (tailQueries := tailQueries)
    (tailHelperQueries := tailHelperQueries)
    (tailSource := tailSource)
    (tailHelper := tailHelper)
    (tailFits := tailFits)
    (tailHelperFits := tailHelperFits)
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
    (CompareK := CompareK)
    (CompareMessage := CompareMessage)
    (CompareHelperMemory := CompareHelperMemory)
    (CompareResponse := CompareResponse)
    (compareRepetitions := compareRepetitions)
    (compareMode := compareMode)
    (ExtractionResponse := ExtractionResponse)
    (ExtractionCommitMemory := ExtractionCommitMemory)
    (ExtractionK := ExtractionK)
    (traceRounds := traceRounds)
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (claimed := claimed)
    (count := count)
    (enc := enc)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (rawNTT := rawNTT)
    (firstSmall := firstSmall)
    (roundSmall := roundSmall)
    (hadNodes := hadNodes)
    (rawHadamard := rawHadamard)
    (nodesEnough := nodesEnough)
    (radix := radix)
    (rawFirst := rawFirst)
    (nativeBasis := nativeBasis)
    (dummy := dummy)
    (nativeEnough := nativeEnough)
    (nttEpsilon := nttEpsilon)
    (linearEpsilon := linearEpsilon)
    (hadSmall := hadSmall)
    (nttSmall := nttSmall)
    (linearSmall := linearSmall)
    (nttCalibrated := nttCalibrated)
    (linearCalibrated := linearCalibrated)
    (rawConfig := rawConfig)
    (characteristic := characteristic)
    (small := small)
    (lookupEnough := lookupEnough)
    (fallback := fallback)
    (behavior := behavior)
    (pairEnough := pairEnough)
    (lookupSmall := lookupSmall)
    (build := build)
    (distanceLarge := distanceLarge)
    (distance := distance)
    (rawSecondConfig := rawSecondConfig)
    (secondCharacteristic := secondCharacteristic)
    (secondSmall := secondSmall)
    (secondLookupEnough := secondLookupEnough)
    (secondFallback := secondFallback)
    (secondBehavior := secondBehavior)
    (secondPairEnough := secondPairEnough)
    (secondLookupSmall := secondLookupSmall)
    (secondBuild := secondBuild)
    (secondDistanceLarge := secondDistanceLarge)
    (secondDistance := secondDistance)
    (rawSecond := rawSecond)
    (secondLinearEpsilon := secondLinearEpsilon)
    (secondLinearSmall := secondLinearSmall)
    (secondLinearCalibrated := secondLinearCalibrated)
    (accumulators := accumulators)
    (rawAccumulator := rawAccumulator)
    (accBasis := accBasis)
    (accEnough := accEnough)
    (accEpsilon := accEpsilon)
    (accSmall := accSmall)
    (accCalibrated := accCalibrated)
    (evaluations := evaluations)
    (rawMonomial := rawMonomial)
    (rawProduct := rawProduct)
    (monoBasis := monoBasis)
    (monoEnough := monoEnough)
    (monoEpsilon := monoEpsilon)
    (monoSmall := monoSmall)
    (monoCalibrated := monoCalibrated)
    (zeroBasis := zeroBasis)
    (zeroEnough := zeroEnough)
    (zeroEpsilon := zeroEpsilon)
    (zeroSmall := zeroSmall)
    (zeroCalibrated := zeroCalibrated)
    (restricted := restricted)
    (inputReference := inputReference)
    (inputLength := inputLength)
    (inputSmall := inputSmall)
    (rawInputBase := rawInputBase)
    (inputBasis := inputBasis)
    (inputEnough := inputEnough)
    (inputEpsilon := inputEpsilon)
    (inputSmallDistance := inputSmallDistance)
    (inputCalibrated := inputCalibrated)
    (finalFamily := finalFamily)
    (finalNodes := finalNodes)
    (finalLength := finalLength)
    (rawFinalBase := rawFinalBase)
    (finalBuild := finalBuild)
    (finalBasis := finalBasis)
    (finalEnough := finalEnough)
    (finalEpsilon := finalEpsilon)
    (finalSmall := finalSmall)
    (finalCalibrated := finalCalibrated)
    (productFirstSmall := productFirstSmall)
    (productRoundSmall := productRoundSmall)
    (productNodes := productNodes)
    (rawProductBase := rawProductBase)
    (productBuild := productBuild)
    (productBasis := productBasis)
    (productEnough := productEnough)
    (productEpsilon := productEpsilon)
    (productSmall := productSmall)
    (productCalibrated := productCalibrated)
    (rawReconstructionBase := rawReconstructionBase)
    (reconstructionBuild := reconstructionBuild)
    (reconstructionBasis := reconstructionBasis)
    (reconstructionEnough := reconstructionEnough)
    (reconstructionEpsilon := reconstructionEpsilon)
    (reconstructionSmall := reconstructionSmall)
    (reconstructionCalibrated := reconstructionCalibrated)
    (rawCompareConfig := rawCompareConfig)
    (compareP := compareP)
    (compareSmall := compareSmall)
    (compareEnough := compareEnough)
    (compareFallback := compareFallback)
    (compareBehavior := compareBehavior)
    (comparePairEnough := comparePairEnough)
    (compareLookupSmall := compareLookupSmall)
    (compareBuild := compareBuild)
    (compareDistanceLarge := compareDistanceLarge)
    (compareDistance := compareDistance)
    (finalRadixLarge := finalRadixLarge)
    (finalRadixSmall := finalRadixSmall)
    (switchEnough := switchEnough)
    (extractionLog := extractionLog)
    (positive := positive)
    (output := output)
    (extractionFirstSmall := extractionFirstSmall)
    (extractionRoundSmall := extractionRoundSmall)
    (extractionNodes := extractionNodes)
    (rawExtractionBase := rawExtractionBase)
    (extractionBuild := extractionBuild)
    (extractionBasis := extractionBasis)
    (extractionEnough := extractionEnough)
    (extractionSmall := extractionSmall)
    (shape := shape)
  le_trans split (add_le_add le_rfl (add_le_add le_rfl covered))

end
end FormalProof4FHE.HasteBoots.PackedPBSNativeFactoryOutputBound
