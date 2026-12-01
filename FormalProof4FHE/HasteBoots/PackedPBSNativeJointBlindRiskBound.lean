module
public import FormalProof4FHE.HasteBoots.PackedPBSMonomialJointSetupRiskBound
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupBlindProbability
public import FormalProof4FHE.HasteBoots.PackedPBSNativeSetupSafeBound
public import FormalProof4FHE.HasteBoots.HonestJointKeySetup
public import FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskTransport
public import FormalProof4FHE.HasteBoots.PublicBlindRotationLog
public import FormalProof4FHE.HasteBoots.PackedPBSAccumulatorPrefixBound
public import FormalProof4FHE.HasteBoots.PackedPBSMonomialProductProbability
@[expose] public section

/-! Native blind-rotation arithmetic rates on the complete PBS verifier,
including both actual honest setups and the retained key-switch/extraction
continuation. One final authentication exclusion covers the same full history. -/
namespace FormalProof4FHE.HasteBoots.PackedPBSNativeJointBlindRiskBound
open OracleSpec OracleComp BinaryTree Matrix MerkleTreeMultiExtractability
open NativeRootMessage (Digest)
open PackedPBSFirstComparisons (priorState finalState)
open scoped Classical BigOperators
open FormalProof4FHE.HasteBoots.InteractiveAuthenticatedOpening
open FormalProof4FHE.HasteBoots.RectangularVariableWidthOpening
open FormalProof4FHE.HasteBoots.PaddedMixedWidthLookupOpeningFamily
open FormalProof4FHE.HasteBoots.MixedWidthSharedLookupPCSAlgebra
noncomputable section
variable {lanes cells rows : ℕ}
variable {q finalC keyLevels bits d c r k n front suffix m queries height : ℕ} [Fact q.Prime]
  {Input Cfg Response Memory CommitMemory : Type}
  [DecidableEq Input] [DecidableEq Digest] [SampleableType Digest]
  [SampleableType (Fin k → Fin r → ZMod q)] [SampleableType (Fin (2^lanes) → ZMod q)]
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^front) (2^lanes))]
  [SampleableType (Fin queries → Fin (2^height))]
  [SampleableType (PackedZeroReduction.Points (ZMod q) n (2^lanes))] [SampleableType (Fin (2^lanes) → Fin (2^lanes) → ZMod q)]
variable {P : Type} [Field P] [Algebra (ZMod q) P] [Fintype P] [DecidableEq P]
  [SampleableType (ZMod q)] [SampleableType (Fin r → ZMod q)]
  [SampleableType ((Fin (2^front) × Fin (2^lanes)) → P)]
  [SampleableType (Fin n → ZMod q)] [SampleableType (Fin (2^lanes) → ((Fin (2^lanes) → ZMod q) × ZMod q))]

variable {K LookupMessage LookupResponse HelperMemory : Type}
  [Field K] [Algebra (ZMod q) K] [Fintype K] [DecidableEq K] [SampleableType K]
  {e padding helperPadding lookupC lookupRow : ℕ}
  {widths sizes repetitions : Fin d → ℕ} {mode : Mode}
  {heights : Cfg → ℕ} {tag : Root (2*d+1) (∑ i, repetitions i) → Cfg}
  {g : Geometry lookupC lookupRow (2*d+1) (∑ i, repetitions i)}
  {symbolWidth : Root (2*d+1) (∑ i, repetitions i) → ℕ}
  [SampleableType (Fin 1 → K)] [SampleableType (Fin (lookupC+lookupRow) → K)]
  [∀ root, SampleableType (TestMatrix (ZMod q) (2 ^ (layout g root).front) (packedWidth (e+padding) (e+helperPadding) root))]
  [∀ root, SampleableType (Fin (layout g root).queries → Fin (2 ^ heights (tag root)))]
  [∀ root, SampleableType ((Fin (2 ^ (layout g root).front) × Fin (packedWidth (e+padding) (e+helperPadding) root)) → ZMod q)]

variable {SecondK SecondLookupMessage SecondLookupResponse SecondHelperMemory : Type}
  [Field SecondK] [Algebra (ZMod q) SecondK] [Fintype SecondK] [DecidableEq SecondK] [SampleableType SecondK]
  {secondE secondPadding secondHelperPadding secondLookupC secondLookupRow : ℕ}
  {secondWidths secondSizes secondRepetitions : Fin d → ℕ} {secondMode : Mode}
  {secondTag : Root (2*d+1) (∑ i, secondRepetitions i) → Cfg}
  {secondG : Geometry secondLookupC secondLookupRow (2*d+1) (∑ i, secondRepetitions i)}
  {secondSymbolWidth : Root (2*d+1) (∑ i, secondRepetitions i) → ℕ}
  [SampleableType (Fin 1 → SecondK)] [SampleableType (Fin (secondLookupC+secondLookupRow) → SecondK)]
  [∀ root, SampleableType (TestMatrix (ZMod q) (2 ^ (layout secondG root).front) (packedWidth (secondE+secondPadding) (secondE+secondHelperPadding) root))]
  [∀ root, SampleableType (Fin (layout secondG root).queries → Fin (2 ^ heights (secondTag root)))]
  [∀ root, SampleableType ((Fin (2 ^ (layout secondG root).front) × Fin (packedWidth (secondE+secondPadding) (secondE+secondHelperPadding) root)) → ZMod q)]

variable {AccResponse AccP : Type} {accFront accSuffix accM accQueries accHeight : ℕ}
  [Field AccP] [Algebra (ZMod q) AccP] [Fintype AccP] [DecidableEq AccP]

  [SampleableType (TestMatrix (ZMod q) (2^accFront) (2^lanes))]
  [SampleableType (Fin accQueries → Fin (2^accHeight))]
  [SampleableType ((Fin (2^accFront) × Fin (2^lanes)) → AccP)]

variable {MonoResponse MonoCommitMemory : Type} {monoK monoFront monoSuffix monoM monoQueries monoHeight : ℕ}
  [SampleableType (Fin monoK → Fin (rows+1) → ZMod q)]
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^monoFront) (2^lanes))]
  [SampleableType (Fin monoQueries → Fin (2^monoHeight))]

local notation "MonoScheme" => AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg MonoResponse Memory MonoCommitMemory
  (2^lanes) cells (rows+1) monoK monoFront monoSuffix monoM monoQueries monoHeight

variable {ZeroResponse ZeroCommitMemory : Type} {zeroFront zeroSuffix zeroM zeroQueries zeroHeight : ℕ}
  [SampleableType (Fin (cells+rows) → ZMod q)]
  [SampleableType (PackedZeroReduction.Points (ZMod q) (cells+rows) (2^lanes))]


  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^zeroFront) (2^lanes))]
  [SampleableType (Fin zeroQueries → Fin (2^zeroHeight))]

local notation "ZeroScheme" => AuthenticatedPublicZeroCheck.Scheme (ZMod q) Bool Unit Bool
  (Fin (2^lanes) → Fin ((2*(2^lanes)-1)*2+1) → ZMod q) (Fin ((2*(2^lanes)-1)*3+1) → ZMod q)
  Input Digest Cfg ZeroResponse Memory ZeroCommitMemory (2^lanes) (cells+rows) zeroFront zeroSuffix zeroM zeroQueries zeroHeight

variable {MonoP ZeroP : Type}
  [Field MonoP] [Algebra (ZMod q) MonoP] [Fintype MonoP] [DecidableEq MonoP]
  [Field ZeroP] [Algebra (ZMod q) ZeroP] [Fintype ZeroP] [DecidableEq ZeroP]
  [SampleableType (Fin (rows+1) → ZMod q)]
  [SampleableType ((Fin (2^monoFront) × Fin (2^lanes)) → MonoP)]
  [SampleableType ((Fin (2^zeroFront) × Fin (2^lanes)) → ZeroP)]

variable {InputResponse InputCommitMemory : Type} {inputFront inputSuffix inputM inputQueries inputHeight : ℕ}

  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^inputFront) 4)]
  [SampleableType (Fin inputQueries → Fin (2^inputHeight))]

variable {FinalResponse FinalCommitMemory : Type}
  [SampleableType (Fin 4 → Fin 1 → ZMod q)] [SampleableType (Fin 4 → ZMod q)]

variable {ProductResponse ProductCommitMemory : Type}
  [SampleableType (PackedZeroReduction.Points (ZMod q) finalC 4)]
  [SampleableType (Fin 4 → Fin 4 → ZMod q)]

variable {ReconstructionResponse ReconstructionCommitMemory : Type}

variable {RetainedMemory FinalSelectionValue FinalRootValue FinalDataValue : Type}
  {compareRepetitions : Fin keyLevels → ℕ}

variable {dimension : ℕ} {ExtractionResponse ExtractionCommitMemory : Type}


/-- The derived native arithmetic rate bounds the earlier blind event on the
literal complete verifier return. All later stages are actual retained
continuations; no component security or incoming-state premise is supplied. -/
theorem native_safe_risk_bound (sameLog : cells+lanes = (finalC+2)) (traceRounds : PackedAccumulatorTrace.Rounds rows) [NeZero m] [NeZero accM] [NeZero monoM] [NeZero zeroM]
    (length : 2^c*(2^lanes) = 2^(finalC+2)) (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^((finalC+2)+1)))
  (family : PackedPBSOriginalReferences.Family (2*d)) (inputs : PackedPBSDecompositionReferences.Inputs)
  (base : Fin (2*d+1) → Memory → AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2^lanes) c r k front suffix m queries height)
  (firstSmall : (2*(2^lanes)-1)*2+1 ≤ q) (roundSmall : (2*(2^lanes)-1)*3+1 ≤ q)
  (hadNodes : 2*(2^lanes) ≤ (2*(2^lanes)-1)*2+1)
  (hs : AuthenticatedZeroCheck.Scheme (ZMod q) (PBSHadamard.Factor (2*d)) (PBSHadamard.Term (2*d))
    (Fin (2^lanes) → Fin ((2*(2^lanes)-1)*2+1) → ZMod q) (Fin ((2*(2^lanes)-1)*3+1) → ZMod q) Input Digest Cfg Response Memory CommitMemory (2^lanes) n front suffix m queries height)
  (nodesEnough : 2*(2^lanes) ≤ q) (radix : ℕ)
  (linearBase : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2*d+2) (2^lanes) front suffix m queries height)

    (nativeBasis : Module.Basis (Fin (2^lanes)) (ZMod q) P) (dummy : Digest)



    (nativeEnough : m ≤ Fintype.card (Fin (2^height))) (nativeCapacity : 2^suffix ≤ m*(2^lanes)) (nativeRadius : ℕ)
    (nttEpsilon : Fin (2*d+1) → ENNReal) (linearEpsilon : ENNReal)
    (nttEncoding : ∀ slot memory, (base slot memory).encoding = hs.encoding)
    (linearEncoding : ∀ memory, (linearBase memory).encoding = hs.encoding)
    (hadSmall : (nativeRadius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := P) hs.domain) m :
        Set (Fin (2^height) → P)) : ℚ≥0)/3)
    (nttSmall : ∀ slot memory, (nativeRadius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := P) (base slot memory).domain) m :
        Set (Fin (2^height) → P)) : ℚ≥0)/3)
    (linearSmall : ∀ memory, (nativeRadius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := P) (linearBase memory).domain) m :
        Set (Fin (2^height) → P)) : ℚ≥0)/3)
    (nttCalibrated : ∀ slot memory, HadamardNTTProbability.rate (K := P) (base slot memory) nativeRadius ≤ nttEpsilon slot)
    (linearCalibrated : ∀ memory,
      (((front+suffix : ℕ) : ENNReal)*(((((2*(2^lanes)-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^(2^lanes)))) +
      ((2*d+2 : ℕ) : ENNReal)*JointMatrixOpening.error (K := P) (m := m) (b := (2^lanes)) (queries := queries)
        (linearBase memory).domain nativeRadius ≤ linearEpsilon)
    [∀ root : Root (2*d+1) (∑ i, repetitions i), NeZero (symbolWidth root)] [∀ root, NeZero (layout g root).m]
    (config : RectangularRequestLookup.Parameters (ZMod q) K LookupMessage Memory Cfg Input Digest Memory HelperMemory
      e padding lookupC lookupRow (2*d+1) d widths sizes repetitions mode)
    (p : ℕ) [CharP K p] (small : 2 * 1 ≤ p)
    (domain : ∀ root, Fin (2 ^ heights (tag root)) ↪ (ZMod q))
    (lookupEnough : ∀ root, g.m root ≤ Fintype.card (Fin (2 ^ heights (tag root))))
    (lookupCapacity : ∀ root, 2 ^ g.suffix root ≤ g.m root * symbolWidth root) (lookupRadius : Root (2*d+1) (∑ i, repetitions i) → ℕ)
    (fallback : Packet (ZMod q) K (e + padding) (2*d+1) (lookupC + lookupRow) (∑ i, repetitions i))
    (behavior : RectangularStagedSharedLookup.Emission (2*d+1) (∑ i, repetitions i) Digest Memory (RequestLookupPairMiddle.Memory K HelperMemory repetitions) →
      RectangularSharedLookupPCS.Selection (ZMod q) K Memory (e + padding) (2*d+1) (∑ i, repetitions i) (lookupC + lookupRow) →
      (root : Root (2*d+1) (∑ i, repetitions i)) → Protocol (ZMod q) Input Digest Cfg LookupResponse Memory (packedWidth (e + padding) (e + helperPadding)) symbolWidth heights tag (layout g) root)
    (pairEnough : ∀ index, sizes index + 1 < Fintype.card K) (lookupSmall : ∀ index, config.active index < p)
    (build : RectangularStagedSharedLookup.SourceEmission (2*d+1) Digest Memory → RequestLookupPairs.Vector K repetitions →
      OracleComp (SharedSequence.Shared Cfg Input Digest) (RectangularStagedSharedLookup.HelperEmission (∑ i, repetitions i) Digest HelperMemory))
    (distanceLarge : ∀ root, lookupRadius root < Fintype.card (ZMod q))
    (distance : ∀ root, 3*lookupRadius root <
      Code.minDist (BlockCode.code (domain root) (g.m root) (symbolWidth root) :
        Set (Fin (2 ^ heights (tag root)) → Fin (symbolWidth root) → ZMod q)))
    [∀ root : Root (2*d+1) (∑ i, secondRepetitions i), NeZero (secondSymbolWidth root)] [∀ root, NeZero (layout secondG root).m]
    (secondConfig : RectangularRequestLookup.Parameters (ZMod q) SecondK SecondLookupMessage Memory Cfg Input Digest Memory SecondHelperMemory
      secondE secondPadding secondLookupC secondLookupRow (2*d+1) d secondWidths secondSizes secondRepetitions secondMode)
    (secondP : ℕ) [CharP SecondK secondP] (secondSmall : 2 * 1 ≤ secondP)
    (secondDomain : ∀ root, Fin (2 ^ heights (secondTag root)) ↪ (ZMod q))
    (secondLookupEnough : ∀ root, secondG.m root ≤ Fintype.card (Fin (2 ^ heights (secondTag root))))
    (secondLookupCapacity : ∀ root, 2 ^ secondG.suffix root ≤ secondG.m root * secondSymbolWidth root) (secondLookupRadius : Root (2*d+1) (∑ i, secondRepetitions i) → ℕ)
    (secondFallback : Packet (ZMod q) SecondK (secondE + secondPadding) (2*d+1) (secondLookupC + secondLookupRow) (∑ i, secondRepetitions i))
    (secondBehavior : RectangularStagedSharedLookup.Emission (2*d+1) (∑ i, secondRepetitions i) Digest Memory (RequestLookupPairMiddle.Memory SecondK SecondHelperMemory secondRepetitions) →
      RectangularSharedLookupPCS.Selection (ZMod q) SecondK Memory (secondE + secondPadding) (2*d+1) (∑ i, secondRepetitions i) (secondLookupC + secondLookupRow) →
      (root : Root (2*d+1) (∑ i, secondRepetitions i)) → Protocol (ZMod q) Input Digest Cfg SecondLookupResponse Memory (packedWidth (secondE + secondPadding) (secondE + secondHelperPadding)) secondSymbolWidth heights secondTag (layout secondG) root)
    (secondPairEnough : ∀ index, secondSizes index + 1 < Fintype.card SecondK) (secondLookupSmall : ∀ index, secondConfig.active index < secondP)
    (secondBuild : RectangularStagedSharedLookup.SourceEmission (2*d+1) Digest Memory → RequestLookupPairs.Vector SecondK secondRepetitions →
      OracleComp (SharedSequence.Shared Cfg Input Digest) (RectangularStagedSharedLookup.HelperEmission (∑ i, secondRepetitions i) Digest SecondHelperMemory))
    (secondDistanceLarge : ∀ root, secondLookupRadius root < Fintype.card (ZMod q))
    (secondDistance : ∀ root, 3*secondLookupRadius root <
      Code.minDist (BlockCode.code (secondDomain root) (secondG.m root) (secondSymbolWidth root) :
        Set (Fin (2 ^ heights (secondTag root)) → Fin (secondSymbolWidth root) → ZMod q)))
    (secondBase : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
      (2*d+2) (2^lanes) front suffix m queries height)
    (secondLinearEpsilon : ENNReal)
    (secondGeometry : ∀ memory factor, heights ((secondBase memory).tag factor) = height)
    (secondLinearSmall : ∀ memory, (nativeRadius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := P) (secondBase memory).domain) m :
        Set (Fin (2^height) → P)) : ℚ≥0)/3)
    (secondLinearCalibrated : ∀ memory,
      (((front+suffix : ℕ) : ENNReal)*(((((2*(2^lanes)-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^(2^lanes)))) +
      ((2*d+2 : ℕ) : ENNReal)*JointMatrixOpening.error (K := P) (m := m) (b := (2^lanes)) (queries := queries)
        (secondBase memory).domain nativeRadius ≤ secondLinearEpsilon)
    (accumulators : Fin 4 → NativeGoldParameterStore.Reference) (factory : Memory → AmbientAccumulator.Scheme (ZMod q) Input Digest Cfg AccResponse Memory Memory
      (2^lanes) cells rows accFront accSuffix accM accQueries accHeight)
    (accBasis : Module.Basis (Fin (2^lanes)) (ZMod q) AccP)
    (accEnough : accM ≤ Fintype.card (Fin (2^accHeight))) (accCapacity : 2^accSuffix ≤ accM*(2^lanes))
    (accRadius : ℕ) (accEpsilon : ENNReal)
    (accGeometry : ∀ memory factor, heights ((factory memory).tag factor) = accHeight)
    (accSmall : ∀ memory, (accRadius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := AccP) (factory memory).domain) accM :
        Set (Fin (2^accHeight) → AccP)) : ℚ≥0)/3)
    (accCalibrated : ∀ memory,
      ((((1+rows)+cells : ℕ) : ENNReal) * (((((2*(2^lanes)-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^(2^lanes)))) +
        7 * JointMatrixOpening.error (K := AccP) (m := accM) (b := (2^lanes)) (queries := accQueries)
          (factory memory).domain accRadius ≤ accEpsilon)
    (evaluations : PackedPBSMonomialReferences.Evaluations)
    (monoBase : Bool → Memory → MonoScheme)
    (zeroFirstSmall : (2*(2^lanes)-1)*2+1 ≤ q) (zeroRoundSmall : (2*(2^lanes)-1)*3+1 ≤ q)
    (zeroNodesEnough : 2*(2^lanes) ≤ (2*(2^lanes)-1)*2+1)
    (rotations : Fin traceRounds.count → Fin (2*(2^(cells+lanes)))) (zeroBase : Memory → ZeroScheme)
    (monoBasis : Module.Basis (Fin (2^lanes)) (ZMod q) MonoP)
    (monoEnough : monoM ≤ Fintype.card (Fin (2^monoHeight))) (monoCapacity : 2^monoSuffix ≤ monoM*(2^lanes))
    (monoRadius : Bool → ℕ) (monoEpsilon : Bool → ENNReal)
    (monoGeometry : ∀ side memory source, heights ((monoBase side memory).tag source) = monoHeight)
    (monoSmall : ∀ side memory, (monoRadius side : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := MonoP) (monoBase side memory).domain) monoM :
        Set (Fin (2^monoHeight) → MonoP)) : ℚ≥0)/3)
    (monoCalibrated : ∀ side memory,
      (((((rows+1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^monoK) +
        (cells : ENNReal)*(((((2*(2^lanes)-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^(2^lanes)))) +
      (JointMatrixOpening.error (K := MonoP) (m := monoM) (b := 2^lanes) (queries := monoQueries) (monoBase side memory).domain (monoRadius side) +
        JointMatrixOpening.error (K := MonoP) (m := monoM) (b := 2^lanes) (queries := monoQueries) (monoBase side memory).domain (monoRadius side)) ≤ monoEpsilon side)
    (zeroBasis : Module.Basis (Fin (2^lanes)) (ZMod q) ZeroP)
    (zeroEnough : zeroM ≤ Fintype.card (Fin (2^zeroHeight))) (zeroCapacity : 2^zeroSuffix ≤ zeroM*(2^lanes))
    (zeroRadius : ℕ) (zeroEpsilon : ENNReal)
    (zeroGeometry : ∀ memory factor, heights ((zeroBase memory).tag factor) = zeroHeight)
    (zeroSmall : ∀ memory, (zeroRadius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := ZeroP) (zeroBase memory).domain) zeroM : Set (Fin (2^zeroHeight) → ZeroP)) : ℚ≥0)/3)
    (zeroCalibrated : ∀ memory,
      ((((cells+rows) : ENNReal)/Fintype.card (ZMod q))^(2^lanes) +
        ((((((2*(2^lanes)-1)*2+1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^(2^lanes))) +
        ((cells+rows) : ENNReal)*((((((2*(2^lanes)-1)*3 : ℕ) : ENNReal)/Fintype.card (ZMod q))^(2^lanes)))) +
      (JointMatrixOpening.error (K := ZeroP) (m := zeroM) (b := 2^lanes) (queries := zeroQueries) (zeroBase memory).domain zeroRadius +
        JointMatrixOpening.error (K := ZeroP) (m := zeroM) (b := 2^lanes) (queries := zeroQueries) (zeroBase memory).domain zeroRadius) ≤ zeroEpsilon)

    (restricted : ∀ controlRoots : Fin (2*d) → Digest, CheckpointRecordScope.Scoped
      (fun tag => RecordedSourceCoherence.Shape Cfg height tag = Skeleton.perfect (heights tag))
      (PackedPBSFirstReconstruction.program length psi primitive (HonestControlKeySetup.withKeys family controlRoots) inputs base
        (AuthenticatedZeroCheck.nativeScheme q 2 firstSmall roundSmall hadNodes hs) nodesEnough radix linearBase))
    (original : NativeKeySwitch.Key q (2^(finalC+2)) keyLevels)
    (setupParameters : Fin keyLevels → RecordedPaddedSource.Parameters (ZMod q) Cfg heights 4)
    (controlParameters : Fin (2*d) → RecordedPaddedSource.Parameters (ZMod q) Cfg heights (2^lanes))
    (controls : HonestControlKeyTable.Controls (q := q) (cells := cells) (lanes := lanes) (rows := rows) (levels := d))
    (inputReference : NativeGoldParameterStore.Reference)
    (inputLength : 2^finalC*4 = 2^(finalC+2)) (inputSmall : 2*4 ≤ q) (inputBase : Memory → (AmbientKnownInput.Scheme (ZMod q) Input Digest Cfg InputResponse Memory InputCommitMemory
  4 (1+finalC) inputFront inputSuffix inputM inputQueries inputHeight))
    (finalFamily : PackedPBSOriginalReferences.Family keyLevels) (finalNodes : 2*4 ≤ q)
    (finalLength : 2^finalC*4 = 2^(finalC+2))
    (finalBase : Fin (keyLevels+1) → Memory → PaddedNTT.Scheme (ZMod q) Input Digest Cfg FinalResponse Memory FinalCommitMemory heights 4 finalC 1 4)
    [∀ index memory side, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((finalBase index memory).code side).front) 4)]
    [∀ index memory side, SampleableType (Fin ((finalBase index memory).code side).queries → Fin (2^heights ((finalBase index memory).tag side)))]
    (productFirstSmall : (2*4-1)*2+1 ≤ q) (productRoundSmall : (2*4-1)*3+1 ≤ q)
    (productNodes : 2*4 ≤ (2*4-1)*2+1)
    (productBase : Memory → KeySwitchPaddedProduct.Scheme (q := q) (d := keyLevels) (b := 4) (n := finalC)
      (Input := Input) (Cfg := Cfg) (Response := ProductResponse) (Memory := Memory) (CommitMemory := ProductCommitMemory) (heights := heights))
    [∀ memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((productBase memory).code factor).front) 4)]
    [∀ memory factor, SampleableType (Fin ((productBase memory).code factor).queries → Fin (2^heights ((productBase memory).tag factor)))]
    (reconstructionBase : Memory → PaddedLinear.Scheme (ZMod q) Input Digest Cfg ReconstructionResponse Memory ReconstructionCommitMemory heights (2*keyLevels+2) 4 (1+finalC))
    [∀ memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((reconstructionBase memory).code factor).front) 4)]
    [∀ memory factor, SampleableType (Fin ((reconstructionBase memory).code factor).queries → Fin (2^heights ((reconstructionBase memory).tag factor)))]
    (comparisonBase : (memory : Memory) → PackedPBSComparisonStage.Scheme Cfg Input Memory ((fun (_ : Memory) => (Fin (∑ i, compareRepetitions i) → Digest) × RetainedMemory) memory) ((fun memory => (fun (_ : Memory) => FinalSelectionValue) memory × ShortCircuitSequence.Outcome ((fun (_ : Memory) => FinalRootValue) memory) ((fun (_ : Memory) => FinalDataValue) memory) Memory) memory) keyLevels)
    (extractionLog : finalC+2 = (finalC+2)) (positive : 0 < dimension)
    (output : NativePublic.Ciphertext q dimension)
    (extractionFirstSmall : (2*(2^2)-1)*2+1 ≤ q)
    (extractionRoundSmall : (2*(2^2)-1)*3+1 ≤ q)
    (extractionNodes : 2*(2^2) ≤ (2*(2^2)-1)*2+1)
    (extractionBase : Memory → KeySwitchPaddedExtraction.Scheme (q := q) (c := finalC) (lanes := 2)
      (Input := Input) (Cfg := Cfg) (Response := ExtractionResponse) (Memory := Memory)
      (CommitMemory := ExtractionCommitMemory) (heights := heights))
    [∀ memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((extractionBase memory).code factor).front) (2^2))]
    [∀ memory factor, SampleableType (Fin ((extractionBase memory).code factor).queries → Fin (2^heights ((extractionBase memory).tag factor)))] :
    let ns := AuthenticatedZeroCheck.nativeScheme q 2 firstSmall roundSmall hadNodes hs
    let first := RectangularPBSComparisonStage.scheme (helperPadding := helperPadding) hs.encoding config p small domain fallback behavior pairEnough build
    let second := RectangularPBSComparisonStage.scheme (helperPadding := secondHelperPadding) hs.encoding secondConfig secondP secondSmall secondDomain secondFallback secondBehavior secondPairEnough secondBuild
    Pr{let outcome ← PackedPBSJointSetupExtraction.witness (bits := bits) length psi primitive family inputs base ns nodesEnough (radix : ZMod q) linearBase dummy first second secondBase accumulators factory (PublicBlindRotationLog.packedLength sameLog) evaluations monoBase zeroFirstSmall zeroRoundSmall zeroNodesEnough rotations zeroBase (PublicBlindRotationLog.packedLength sameLog) inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase original setupParameters controlParameters controls}[
      PackedPBSMonomialRiskTransport.Risk (PublicBlindRotationLog.sourceLength sameLog length) psi (PublicBlindRotationLog.primitive sameLog psi primitive) (HonestControlKeySetup.withKeys family outcome.1.1.1.1) inputs base ns nodesEnough radix linearBase dummy first second secondBase accumulators factory evaluations monoBase traceRounds zeroFirstSmall zeroRoundSmall zeroNodesEnough rotations zeroBase nativeCapacity nativeRadius accCapacity accRadius monoCapacity monoRadius zeroCapacity zeroRadius (RectangularOwnedRequestSources.OriginalFalse hs.encoding dummy config domain lookupCapacity lookupRadius) (RectangularOwnedRequestSources.OriginalFalse hs.encoding dummy secondConfig secondDomain secondLookupCapacity secondLookupRadius) outcome.1.2.1.1.1.1.1 ∧
      ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape heights)
        (PackedPBSJointSetupExtraction.finalState (bits := bits) length psi primitive family inputs base ns nodesEnough (radix : ZMod q) linearBase dummy first second secondBase accumulators factory (PublicBlindRotationLog.packedLength sameLog) evaluations monoBase zeroFirstSmall zeroRoundSmall zeroNodesEnough rotations zeroBase (PublicBlindRotationLog.packedLength sameLog) inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase comparisonBase extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase outcome)] ≤
      ((((((PackedPBSHadamardNTTJointBound.rate (K := P) hs nativeRadius + ((List.finRange (2*d+1)).map nttEpsilon).sum) + linearEpsilon) +
        (RequestLookupPairMiddle.errorBudget (Fintype.card K) widths sizes config.active repetitions +
          (error K mode (lookupC+lookupRow) + RectangularStagedSharedLookup.pcsError (d := e) (padding := padding) (helperPadding := helperPadding) (g := g) (symbolWidth := symbolWidth) domain lookupRadius))) + secondLinearEpsilon) +
        (RequestLookupPairMiddle.errorBudget (Fintype.card SecondK) secondWidths secondSizes secondConfig.active secondRepetitions +
          (error SecondK secondMode (secondLookupC+secondLookupRow) + RectangularStagedSharedLookup.pcsError (d := secondE) (padding := secondPadding) (helperPadding := secondHelperPadding) (g := secondG) (symbolWidth := secondSymbolWidth) secondDomain secondLookupRadius))) + accEpsilon) + ((monoEpsilon false + monoEpsilon true) + zeroEpsilon)  := by
  dsimp only
  have contracted := PackedPBSJointSetupBlindProbability.earlier_safe_event_le (bits := bits)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (base := base)
    (hs := (AuthenticatedZeroCheck.nativeScheme q 2 firstSmall roundSmall hadNodes hs))
    (nodesEnough := nodesEnough)
    (radix := (radix : ZMod q))
    (linearBase := linearBase)
    (dummy := dummy)
    (first := (RectangularPBSComparisonStage.scheme (helperPadding := helperPadding) hs.encoding config p small domain fallback behavior pairEnough build))
    (second := (RectangularPBSComparisonStage.scheme (helperPadding := secondHelperPadding) hs.encoding secondConfig secondP secondSmall secondDomain secondFallback secondBehavior secondPairEnough secondBuild))
    (secondBase := secondBase)
    (accumulators := accumulators)
    (factory := factory)
    (monoLength := (PublicBlindRotationLog.packedLength sameLog))
    (evaluations := evaluations)
    (monoBase := monoBase)
    (firstSmall := zeroFirstSmall)
    (roundSmall := zeroRoundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (zeroBase := zeroBase)
    (accLength := (PublicBlindRotationLog.packedLength sameLog))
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
    (original := original)
    (setupParameters := setupParameters)
    (controlParameters := controlParameters)
    (controls := controls)
    (event := fun built before => PackedPBSMonomialRiskTransport.Risk (PublicBlindRotationLog.sourceLength sameLog length) psi (PublicBlindRotationLog.primitive sameLog psi primitive) (HonestControlKeySetup.withKeys family built.1.1) inputs base (AuthenticatedZeroCheck.nativeScheme q 2 firstSmall roundSmall hadNodes hs) nodesEnough radix linearBase dummy (RectangularPBSComparisonStage.scheme (helperPadding := helperPadding) hs.encoding config p small domain fallback behavior pairEnough build) (RectangularPBSComparisonStage.scheme (helperPadding := secondHelperPadding) hs.encoding secondConfig secondP secondSmall secondDomain secondFallback secondBehavior secondPairEnough secondBuild) secondBase accumulators factory evaluations monoBase traceRounds zeroFirstSmall zeroRoundSmall zeroNodesEnough rotations zeroBase nativeCapacity nativeRadius accCapacity accRadius monoCapacity monoRadius zeroCapacity zeroRadius (RectangularOwnedRequestSources.OriginalFalse hs.encoding dummy config domain lookupCapacity lookupRadius) (RectangularOwnedRequestSources.OriginalFalse hs.encoding dummy secondConfig secondDomain secondLookupCapacity secondLookupRadius) before)
  have bounded := PackedPBSMonomialJointSetupRiskBound.native_safe_risk_bound
    (sameLog := sameLog)
    (traceRounds := traceRounds)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (base := base)
    (firstSmall := firstSmall)
    (roundSmall := roundSmall)
    (hadNodes := hadNodes)
    (hs := hs)
    (nodesEnough := nodesEnough)
    (radix := radix)
    (linearBase := linearBase)
    (nativeBasis := nativeBasis)
    (dummy := dummy)
    (nativeEnough := nativeEnough)
    (nativeCapacity := nativeCapacity)
    (nativeRadius := nativeRadius)
    (nttEpsilon := nttEpsilon)
    (linearEpsilon := linearEpsilon)
    (nttEncoding := nttEncoding)
    (linearEncoding := linearEncoding)
    (hadSmall := hadSmall)
    (nttSmall := nttSmall)
    (linearSmall := linearSmall)
    (nttCalibrated := nttCalibrated)
    (linearCalibrated := linearCalibrated)
    (config := config)
    (p := p)
    (small := small)
    (domain := domain)
    (lookupEnough := lookupEnough)
    (lookupCapacity := lookupCapacity)
    (lookupRadius := lookupRadius)
    (fallback := fallback)
    (behavior := behavior)
    (pairEnough := pairEnough)
    (lookupSmall := lookupSmall)
    (build := build)
    (distanceLarge := distanceLarge)
    (distance := distance)
    (secondConfig := secondConfig)
    (secondP := secondP)
    (secondSmall := secondSmall)
    (secondDomain := secondDomain)
    (secondLookupEnough := secondLookupEnough)
    (secondLookupCapacity := secondLookupCapacity)
    (secondLookupRadius := secondLookupRadius)
    (secondFallback := secondFallback)
    (secondBehavior := secondBehavior)
    (secondPairEnough := secondPairEnough)
    (secondLookupSmall := secondLookupSmall)
    (secondBuild := secondBuild)
    (secondDistanceLarge := secondDistanceLarge)
    (secondDistance := secondDistance)
    (secondBase := secondBase)
    (secondLinearEpsilon := secondLinearEpsilon)
    (secondGeometry := secondGeometry)
    (secondLinearSmall := secondLinearSmall)
    (secondLinearCalibrated := secondLinearCalibrated)
    (accumulators := accumulators)
    (factory := factory)
    (accBasis := accBasis)
    (accEnough := accEnough)
    (accCapacity := accCapacity)
    (accRadius := accRadius)
    (accEpsilon := accEpsilon)
    (accGeometry := accGeometry)
    (accSmall := accSmall)
    (accCalibrated := accCalibrated)
    (evaluations := evaluations)
    (monoBase := monoBase)
    (zeroFirstSmall := zeroFirstSmall)
    (zeroRoundSmall := zeroRoundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (zeroBase := zeroBase)
    (monoBasis := monoBasis)
    (monoEnough := monoEnough)
    (monoCapacity := monoCapacity)
    (monoRadius := monoRadius)
    (monoEpsilon := monoEpsilon)
    (monoGeometry := monoGeometry)
    (monoSmall := monoSmall)
    (monoCalibrated := monoCalibrated)
    (zeroBasis := zeroBasis)
    (zeroEnough := zeroEnough)
    (zeroCapacity := zeroCapacity)
    (zeroRadius := zeroRadius)
    (zeroEpsilon := zeroEpsilon)
    (zeroGeometry := zeroGeometry)
    (zeroSmall := zeroSmall)
    (zeroCalibrated := zeroCalibrated)
    (restricted := restricted)
    (original := original)
    (setupParameters := setupParameters)
    (controlParameters := controlParameters)
    (controls := controls)
  have nativeEncoding : (AuthenticatedZeroCheck.nativeScheme q 2 firstSmall roundSmall hadNodes hs).encoding = hs.encoding := rfl
  simp only [nativeEncoding] at contracted
  refine contracted.trans ?_
  simp only [map_bind,bind_pure_comp,Functor.map_map]
  exact bounded

end
end FormalProof4FHE.HasteBoots.PackedPBSNativeJointBlindRiskBound
