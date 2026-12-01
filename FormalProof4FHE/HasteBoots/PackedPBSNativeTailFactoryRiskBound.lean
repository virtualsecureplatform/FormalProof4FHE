module
public import FormalProof4FHE.HasteBoots.PackedPBSNativePublicOutputBound
public import FormalProof4FHE.HasteBoots.KeySwitchExtractionSourceAssociation
public import FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry
public import FormalProof4FHE.HasteBoots.RadixComparisonParameters
@[expose] public section

/-! A native public-output arithmetic bound with canonical tail source factories.
All decoder routing, public comparison data and extraction association are
constructed. Scalar code admissions and error calibrations remain explicit. -/
namespace FormalProof4FHE.HasteBoots.PackedPBSNativeTailFactoryRiskBound
open OracleSpec OracleComp BinaryTree Matrix MerkleTreeMultiExtractability
open NativeRootMessage (Digest)
open PackedPBSFirstComparisons (priorState finalState)
open scoped Classical BigOperators
open FormalProof4FHE.HasteBoots.InteractiveAuthenticatedOpening
open FormalProof4FHE.HasteBoots.RectangularVariableWidthOpening
open FormalProof4FHE.HasteBoots.PaddedMixedWidthLookupOpeningFamily
open FormalProof4FHE.HasteBoots.MixedWidthSharedLookupPCSAlgebra
noncomputable section
variable {dimension : ℕ}
variable {q finalC bits d b c r k n front suffix m queries height : ℕ} [nativeInstance1 : Fact q.Prime]
  {Input Cfg Response Memory CommitMemory : Type}
  [nativeInstance2 : DecidableEq Input] [nativeInstance3 : DecidableEq Digest] [nativeInstance4 : SampleableType Digest]
  [nativeInstance5 : SampleableType (Fin k → Fin r → ZMod q)] [nativeInstance6 : SampleableType (Fin b → ZMod q)]
  [nativeInstance7 : SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^front) b)]
  [nativeInstance8 : SampleableType (Fin queries → Fin (2^height))]
  [nativeInstance9 : SampleableType (PackedZeroReduction.Points (ZMod q) n b)] [nativeInstance10 : SampleableType (Fin b → Fin b → ZMod q)]
variable {P : Type} [nativeInstance11 : Field P] [nativeInstance12 : Algebra (ZMod q) P] [nativeInstance13 : Fintype P] [nativeInstance14 : DecidableEq P]
  [nativeInstance15 : SampleableType (ZMod q)] [nativeInstance16 : SampleableType (Fin r → ZMod q)]
  [nativeInstance17 : SampleableType ((Fin (2^front) × Fin b) → P)]
  [nativeInstance18 : SampleableType (Fin n → ZMod q)] [nativeInstance19 : SampleableType (Fin b → ((Fin b → ZMod q) × ZMod q))]

variable {K LookupMessage LookupResponse HelperMemory : Type}
  [nativeInstance20 : Field K] [nativeInstance21 : Algebra (ZMod q) K] [nativeInstance22 : Fintype K] [nativeInstance23 : DecidableEq K] [nativeInstance24 : SampleableType K]
  {e padding helperPadding lookupC lookupRow requests : ℕ}
  {widths sizes repetitions : Fin requests → ℕ} {mode : Mode}
  {heights : Cfg → ℕ} {tag : Root (2*d+1) (∑ i, repetitions i) → Cfg}
  {g : Geometry lookupC lookupRow (2*d+1) (∑ i, repetitions i)}
  {symbolWidth : Root (2*d+1) (∑ i, repetitions i) → ℕ}
  [nativeInstance25 : SampleableType (Fin 1 → K)] [nativeInstance26 : SampleableType (Fin (lookupC+lookupRow) → K)]
  [nativeInstance27 : ∀ root, SampleableType (TestMatrix (ZMod q) (2 ^ (layout g root).front) (packedWidth (e+padding) (e+helperPadding) root))]
  [nativeInstance28 : ∀ root, SampleableType (Fin (layout g root).queries → Fin (2 ^ heights (tag root)))]
  [nativeInstance29 : ∀ root, SampleableType ((Fin (2 ^ (layout g root).front) × Fin (packedWidth (e+padding) (e+helperPadding) root)) → ZMod q)]

variable {SecondK SecondLookupMessage SecondLookupResponse SecondHelperMemory : Type}
  [nativeInstance30 : Field SecondK] [nativeInstance31 : Algebra (ZMod q) SecondK] [nativeInstance32 : Fintype SecondK] [nativeInstance33 : DecidableEq SecondK] [nativeInstance34 : SampleableType SecondK]
  {secondE secondPadding secondHelperPadding secondLookupC secondLookupRow secondRequests : ℕ}
  {secondWidths secondSizes secondRepetitions : Fin secondRequests → ℕ} {secondMode : Mode}
  {secondTag : Root (2*d+1) (∑ i, secondRepetitions i) → Cfg}
  {secondG : Geometry secondLookupC secondLookupRow (2*d+1) (∑ i, secondRepetitions i)}
  {secondSymbolWidth : Root (2*d+1) (∑ i, secondRepetitions i) → ℕ}
  [nativeInstance35 : SampleableType (Fin 1 → SecondK)] [nativeInstance36 : SampleableType (Fin (secondLookupC+secondLookupRow) → SecondK)]
  [nativeInstance37 : ∀ root, SampleableType (TestMatrix (ZMod q) (2 ^ (layout secondG root).front) (packedWidth (secondE+secondPadding) (secondE+secondHelperPadding) root))]
  [nativeInstance38 : ∀ root, SampleableType (Fin (layout secondG root).queries → Fin (2 ^ heights (secondTag root)))]
  [nativeInstance39 : ∀ root, SampleableType ((Fin (2 ^ (layout secondG root).front) × Fin (packedWidth (secondE+secondPadding) (secondE+secondHelperPadding) root)) → ZMod q)]

variable {tailQueries tailHelperQueries : ℕ}
  (tailSource : RecordedPaddedSource.Parameters (ZMod q) Cfg heights 4)
  (tailHelper : RecordedRectangularSource.Parameters (ZMod q) Cfg heights 3 4)
  (tailFits : 1+finalC ≤ tailSource.front+tailSource.suffix)
  (tailHelperFits : 2+(1+finalC) ≤ tailHelper.front+tailHelper.suffix)
variable {lanes cells rows rounds : ℕ}
variable {AccResponse AccP : Type} {accFront accSuffix accM accQueries accHeight : ℕ}
  [nativeInstance40 : Field AccP] [nativeInstance41 : Algebra (ZMod q) AccP] [nativeInstance42 : Fintype AccP] [nativeInstance43 : DecidableEq AccP]
  [nativeInstance44 : SampleableType (Fin (2^lanes) → ZMod q)]
  [nativeInstance45 : SampleableType (TestMatrix (ZMod q) (2^accFront) (2^lanes))]
  [nativeInstance46 : SampleableType (Fin accQueries → Fin (2^accHeight))]
  [nativeInstance47 : SampleableType ((Fin (2^accFront) × Fin (2^lanes)) → AccP)]

variable {MonoResponse MonoCommitMemory : Type} {monoK monoFront monoSuffix monoM monoQueries monoHeight : ℕ}
  [nativeInstance48 : SampleableType (Fin monoK → Fin (rows+1) → ZMod q)]
  [nativeInstance50 : SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^monoFront) (2^lanes))]
  [nativeInstance51 : SampleableType (Fin monoQueries → Fin (2^monoHeight))]

variable {ZeroResponse ZeroCommitMemory : Type} {zeroFront zeroSuffix zeroM zeroQueries zeroHeight : ℕ}
  [nativeInstance52 : SampleableType (Fin (cells+rows) → ZMod q)]
  [nativeInstance53 : SampleableType (PackedZeroReduction.Points (ZMod q) (cells+rows) (2^lanes))]
  [nativeInstance54 : SampleableType (Fin (2^lanes) → Fin (2^lanes) → ZMod q)]
  [nativeInstance55 : SampleableType (Fin (2^lanes) → ((Fin (2^lanes) → ZMod q) × ZMod q))]
  [nativeInstance56 : SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^zeroFront) (2^lanes))]
  [nativeInstance57 : SampleableType (Fin zeroQueries → Fin (2^zeroHeight))]

variable {MonoP ZeroP : Type}
  [nativeInstance58 : Field MonoP] [nativeInstance59 : Algebra (ZMod q) MonoP] [nativeInstance60 : Fintype MonoP] [nativeInstance61 : DecidableEq MonoP]
  [nativeInstance62 : Field ZeroP] [nativeInstance63 : Algebra (ZMod q) ZeroP] [nativeInstance64 : Fintype ZeroP] [nativeInstance65 : DecidableEq ZeroP]
  [nativeInstance66 : SampleableType (Fin (rows+1) → ZMod q)]
  [nativeInstance67 : SampleableType ((Fin (2^monoFront) × Fin (2^lanes)) → MonoP)]
  [nativeInstance68 : SampleableType ((Fin (2^zeroFront) × Fin (2^lanes)) → ZeroP)]

variable {InputResponse InputCommitMemory : Type}
  [nativeInstance69 : SampleableType (Fin 4 → ZMod q)]

variable {InputP : Type} [nativeInstance72 : Field InputP] [nativeInstance73 : Algebra (ZMod q) InputP] [nativeInstance74 : Fintype InputP] [nativeInstance75 : DecidableEq InputP]
  [nativeInstance76 : SampleableType ((Fin (2^tailSource.front) × Fin 4) → InputP)]

variable {FinalResponse FinalCommitMemory FinalP : Type} {finalD : ℕ}
  [nativeInstance77 : Field FinalP] [nativeInstance78 : Algebra (ZMod q) FinalP] [nativeInstance79 : Fintype FinalP] [nativeInstance80 : DecidableEq FinalP]
  [nativeInstance81 : SampleableType (Fin 4 → Fin 1 → ZMod q)]
  [nativeInstance83 : SampleableType (Fin 1 → ZMod q)]

variable {ProductResponse ProductCommitMemory ProductP : Type}
  [nativeInstance84 : Field ProductP] [nativeInstance85 : Algebra (ZMod q) ProductP] [nativeInstance86 : Fintype ProductP] [nativeInstance87 : DecidableEq ProductP]
  [nativeInstance88 : SampleableType (PackedZeroReduction.Points (ZMod q) finalC 4)]
  [nativeInstance89 : SampleableType (Fin 4 → Fin 4 → ZMod q)]
  [nativeInstance90 : SampleableType (Fin finalC → ZMod q)] [nativeInstance91 : SampleableType (Fin 4 → ((Fin 4 → ZMod q) × ZMod q))]

variable {ReconstructionResponse ReconstructionCommitMemory ReconstructionP : Type}
  [nativeInstance92 : Field ReconstructionP] [nativeInstance93 : Algebra (ZMod q) ReconstructionP] [nativeInstance94 : Fintype ReconstructionP] [nativeInstance95 : DecidableEq ReconstructionP]

variable {CompareK CompareMessage CompareHelperMemory CompareResponse : Type}
  [nativeInstance96 : Field CompareK] [nativeInstance97 : Algebra (ZMod q) CompareK] [nativeInstance98 : Fintype CompareK] [nativeInstance99 : DecidableEq CompareK] [nativeInstance100 : SampleableType CompareK]
  {compareRepetitions : Fin finalD → ℕ} {compareMode : Mode}
  [nativeInstance101 : SampleableType (Fin 1 → CompareK)] [nativeInstance102 : SampleableType (Fin (2+(1+finalC)) → CompareK)]

variable (brBits stride : ℕ)
  (publicKey : NativePBS.PublicKey q (2^(finalC+2)) dimension d finalD)
  (publicInput : NativePBS.Inputs q dimension)
  (claimed : NativeBlindRotation.Cipher q (2^(finalC+2)))
  (traceRounds : PackedAccumulatorTrace.Rounds rows)
  (publicLength : 2^cells*(2^lanes) = 2^(finalC+2))
  (accBehavior : Memory → AmbientAccumulator.Scheme (ZMod q) Input Digest Cfg AccResponse Memory Memory
    (2^lanes) cells rows accFront accSuffix accM accQueries accHeight)

section Native

variable [nativeInstance103 : NeZero m] [nativeInstance104 : NeZero b] [nativeInstance105 : NeZero accM] [nativeInstance106 : NeZero (2^lanes)] [nativeInstance107 : NeZero monoM] [nativeInstance108 : NeZero zeroM] [nativeInstance109 : NeZero tailSource.degree] [nativeInstance110 : NeZero 4]
    (length : 2^c*b = 2^(finalC+2)) (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^((finalC+2)+1)))
  (family : PackedPBSOriginalReferences.Family (2*d)) (inputs : PackedPBSDecompositionReferences.Inputs)
  (base : Fin (2*d+1) → Memory → AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    b c r k front suffix m queries height)
  (firstSmall : (2*b-1)*2+1 ≤ q) (roundSmall : (2*b-1)*3+1 ≤ q)
  (hadNodes : 2*b ≤ (2*b-1)*2+1)
  (hs : AuthenticatedZeroCheck.Scheme (ZMod q) (PBSHadamard.Factor (2*d)) (PBSHadamard.Term (2*d))
    (Fin b → Fin ((2*b-1)*2+1) → ZMod q) (Fin ((2*b-1)*3+1) → ZMod q) Input Digest Cfg Response Memory CommitMemory b n front suffix m queries height)
  (nodesEnough : 2*b ≤ q) (radix : ZMod q)
  (linearBase : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2*d+2) b front suffix m queries height)

variable
    (nativeBasis : Module.Basis (Fin b) (ZMod q) P) (dummy : Digest)
    (nativeEnough : m ≤ Fintype.card (Fin (2^height))) (nativeCapacity : 2^suffix ≤ m*b) (nativeRadius : ℕ)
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
      (((front+suffix : ℕ) : ENNReal)*(((((2*b-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^b))) +
      ((2*d+2 : ℕ) : ENNReal)*JointMatrixOpening.error (K := P) (m := m) (b := b) (queries := queries)
        (linearBase memory).domain nativeRadius ≤ linearEpsilon)
    [nativeInstance111 : ∀ root : Root (2*d+1) (∑ i, repetitions i), NeZero (symbolWidth root)] [nativeInstance112 : ∀ root, NeZero (layout g root).m]

variable
    (config : RectangularRequestLookup.Parameters (ZMod q) K LookupMessage Memory Cfg Input Digest Memory HelperMemory
      e padding lookupC lookupRow (2*d+1) requests widths sizes repetitions mode)
    (p : ℕ) [nativeInstance113 : CharP K p] (small : 2 * 1 ≤ p)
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
    [nativeInstance114 : ∀ root : Root (2*d+1) (∑ i, secondRepetitions i), NeZero (secondSymbolWidth root)] [nativeInstance115 : ∀ root, NeZero (layout secondG root).m]

variable
    (secondConfig : RectangularRequestLookup.Parameters (ZMod q) SecondK SecondLookupMessage Memory Cfg Input Digest Memory SecondHelperMemory
      secondE secondPadding secondLookupC secondLookupRow (2*d+1) secondRequests secondWidths secondSizes secondRepetitions secondMode)
    (secondP : ℕ) [nativeInstance116 : CharP SecondK secondP] (secondSmall : 2 * 1 ≤ secondP)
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
      (2*d+2) b front suffix m queries height)
    (secondLinearEpsilon : ENNReal)
    (secondGeometry : ∀ memory factor, heights ((secondBase memory).tag factor) = height)
    (secondLinearSmall : ∀ memory, (nativeRadius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := P) (secondBase memory).domain) m :
        Set (Fin (2^height) → P)) : ℚ≥0)/3)
    (secondLinearCalibrated : ∀ memory,
      (((front+suffix : ℕ) : ENNReal)*(((((2*b-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^b))) +
      ((2*d+2 : ℕ) : ENNReal)*JointMatrixOpening.error (K := P) (m := m) (b := b) (queries := queries)
        (secondBase memory).domain nativeRadius ≤ secondLinearEpsilon)

variable
    (accumulators : Fin 4 → NativeGoldParameterStore.Reference)

variable
    (accBasis : Module.Basis (Fin (2^lanes)) (ZMod q) AccP)

variable
    (accEnough : accM ≤ Fintype.card (Fin (2^accHeight))) (accCapacity : 2^accSuffix ≤ accM*(2^lanes))

variable
    (accRadius : ℕ) (accEpsilon : ENNReal)

variable
    (accGeometry : ∀ memory factor, heights (((PublicAccumulatorLog.factory (q := q) (Input := Input) (Digest := Digest) (Cfg := Cfg) (Response := AccResponse) (Memory := Memory) (CommitMemory := Memory) (front := accFront) (suffix := accSuffix) (m := accM) (queries := accQueries) (height := accHeight) (PublicAccumulatorLog.exponent_eq publicLength) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2)) claimed accBehavior) memory).tag factor) = accHeight)

variable
    (accSmall : ∀ memory, (accRadius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := AccP) ((PublicAccumulatorLog.factory (q := q) (Input := Input) (Digest := Digest) (Cfg := Cfg) (Response := AccResponse) (Memory := Memory) (CommitMemory := Memory) (front := accFront) (suffix := accSuffix) (m := accM) (queries := accQueries) (height := accHeight) (PublicAccumulatorLog.exponent_eq publicLength) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2)) claimed accBehavior) memory).domain) accM :
        Set (Fin (2^accHeight) → AccP)) : ℚ≥0)/3)

variable
    (accCalibrated : ∀ memory,
      ((((1+rows)+cells : ℕ) : ENNReal) * (((((2*(2^lanes)-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^(2^lanes)))) +
        7 * JointMatrixOpening.error (K := AccP) (m := accM) (b := (2^lanes)) (queries := accQueries)
          ((PublicAccumulatorLog.factory (q := q) (Input := Input) (Digest := Digest) (Cfg := Cfg) (Response := AccResponse) (Memory := Memory) (CommitMemory := Memory) (front := accFront) (suffix := accSuffix) (m := accM) (queries := accQueries) (height := accHeight) (PublicAccumulatorLog.exponent_eq publicLength) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2)) claimed accBehavior) memory).domain accRadius ≤ accEpsilon)

variable
    (monoLength : 2^cells*(2^lanes) = 2^(finalC+2)) (evaluations : PackedPBSMonomialReferences.Evaluations)
    (monoBase : Bool → Memory → (AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg MonoResponse Memory MonoCommitMemory
  (2^lanes) cells (rows+1) monoK monoFront monoSuffix monoM monoQueries monoHeight))
    (zeroFirstSmall : (2*(2^lanes)-1)*2+1 ≤ q) (zeroRoundSmall : (2*(2^lanes)-1)*3+1 ≤ q)
    (zeroNodesEnough : 2*(2^lanes) ≤ (2*(2^lanes)-1)*2+1)
    (rotations : Fin rounds → Fin (2*(2^(cells+lanes)))) (zeroBase : Memory → (AuthenticatedPublicZeroCheck.Scheme (ZMod q) Bool Unit Bool
  (Fin (2^lanes) → Fin ((2*(2^lanes)-1)*2+1) → ZMod q) (Fin ((2*(2^lanes)-1)*3+1) → ZMod q)
  Input Digest Cfg ZeroResponse Memory ZeroCommitMemory (2^lanes) (cells+rows) zeroFront zeroSuffix zeroM zeroQueries zeroHeight))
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

variable
    (accLength : 2^cells*(2^lanes) = 2^(finalC+2)) (inputReference : NativeGoldParameterStore.Reference)
    (inputLength : 2^finalC*4 = 2^(finalC+2)) (inputSmall : 2*4 ≤ q) (rawInputBase : Memory → AmbientKnownInput.Scheme (ZMod q) Input Digest Cfg InputResponse Memory InputCommitMemory
      4 (1+finalC) tailSource.front tailSource.suffix tailSource.degree tailQueries (heights tailSource.tag))
    (inputBasis : Module.Basis (Fin 4) (ZMod q) InputP)
    (inputEnough : tailSource.degree ≤ Fintype.card (Fin (2^(heights tailSource.tag))))
     (inputEpsilon : ENNReal)

    (inputSmallDistance : ∀ memory, (tailSource.radius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := InputP) ((KeySwitchSourceFactories.known tailSource hs.encoding tailFits rawInputBase) memory).domain) tailSource.degree : Set (Fin (2^(heights tailSource.tag)) → InputP)) : ℚ≥0)/3)
    (inputCalibrated : ∀ memory,
      (((1+finalC : ℕ) : ENNReal)*(((((2*4-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^4))) +
      JointMatrixOpening.error (K := InputP) (m := tailSource.degree) (b := 4) (queries := tailQueries) ((KeySwitchSourceFactories.known tailSource hs.encoding tailFits rawInputBase) memory).domain tailSource.radius ≤ inputEpsilon)

variable
    (finalFamily : PackedPBSOriginalReferences.Family finalD) (finalNodes : 2*4 ≤ q)
    (finalLength : 2^finalC*4 = 2^(finalC+2))
    (rawFinalBase : Fin (finalD+1) → Memory → PaddedNTT.Scheme (ZMod q) Input Digest Cfg FinalResponse Memory FinalCommitMemory heights 4 finalC 1 4)
    (finalBuild : (index : Fin (finalD+1)) → (memory : Memory) → ((Bool → Digest) × FinalCommitMemory) →
      AuthenticatedNTT.Packet (ZMod q) Memory finalC 4 1 4 → (side : Bool) →
        NativeBatchVerifier.Protocol (ZMod q) Input Digest Cfg FinalResponse Memory 4 tailSource.front tailSource.suffix 4
          tailSource.degree tailQueries (heights tailSource.tag))

     [nativeInstance120 : ∀ index memory side, NeZero (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code side).m]
    [nativeInstance121 : SampleableType ((Fin (2^tailSource.front) × Fin 4) → FinalP)]
    (finalBasis : Module.Basis (Fin 4) (ZMod q) FinalP)
    (finalEnough : ∀ index memory side, (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code side).m ≤
      Fintype.card (Fin (2^heights (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).tag side))))

     (finalEpsilon : Fin (finalD+1) → ENNReal)
    (finalSmall : ∀ index memory side, ((fun _ _ _ => tailSource.radius) index memory side : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := FinalP) (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).domain side))
        (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code side).m : Set (Fin (2^heights (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).tag side)) → FinalP)) : ℚ≥0)/3)
    (finalCalibrated : ∀ index memory,
      ((((1 : ENNReal)/Fintype.card (ZMod q))^4) + (finalC : ENNReal)*(((((2*4-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^4))) +
      (JointMatrixOpening.error (K := FinalP) (m := (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code false).m) (b := 4)
          (queries := (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code false).queries) (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).domain false) ((fun _ _ _ => tailSource.radius) index memory false) +
        JointMatrixOpening.error (K := FinalP) (m := (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code true).m) (b := 4)
          (queries := (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code true).queries) (((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).domain true) ((fun _ _ _ => tailSource.radius) index memory true)) ≤ finalEpsilon index)

variable
    (productFirstSmall : (2*4-1)*2+1 ≤ q) (productRoundSmall : (2*4-1)*3+1 ≤ q)
    (productNodes : 2*4 ≤ (2*4-1)*2+1)
    (rawProductBase : Memory → KeySwitchPaddedProduct.Scheme (q := q) (d := finalD) (b := 4) (n := finalC)
      (Input := Input) (Cfg := Cfg) (Response := ProductResponse) (Memory := Memory) (CommitMemory := ProductCommitMemory) (heights := heights))
    (productBuild : (memory : Memory) → ((PBSHadamard.Factor finalD → Digest) × ProductCommitMemory) →
      PreparedZeroTerminal.Packet (ZMod q) (PBSHadamard.Factor finalD) Memory 4 finalC → (factor : PBSHadamard.Factor finalD) →
        HeterogeneousSingleOpening.Protocol (ZMod q) Input Digest Cfg ProductResponse Memory 4 heights
          (fun _ => tailSource.tag) (PaddedSourceGeometry.code (KeySwitchSourceFactories.geometry tailSource
            (PBSHadamard.Factor finalD) (finalC+1) ((Nat.add_comm finalC 1).le.trans tailFits) tailQueries)) factor)

    [nativeInstance124 : ∀ memory factor, NeZero (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawProductBase productBuild) memory).code factor).m]
    [nativeInstance125 : SampleableType ((Fin (2^tailSource.front) × Fin 4) → ProductP)]
    (productBasis : Module.Basis (Fin 4) (ZMod q) ProductP)
    (productEnough : ∀ memory factor, (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawProductBase productBuild) memory).code factor).m ≤ Fintype.card (Fin (2^heights (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawProductBase productBuild) memory).tag factor))))

     (productEpsilon : ENNReal)
    (productSmall : ∀ memory factor, ((fun _ _ => tailSource.radius) memory factor : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := ProductP) (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawProductBase productBuild) memory).domain factor))
        (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawProductBase productBuild) memory).code factor).m : Set (Fin (2^heights (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawProductBase productBuild) memory).tag factor)) → ProductP)) : ℚ≥0)/3)
    (productCalibrated : ∀ memory,
      (((finalC : ENNReal)/Fintype.card (ZMod q))^4 + ((((((2*4-1)*2+1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^4)) +
        (finalC : ENNReal)*((((((2*4-1)*3 : ℕ) : ENNReal)/Fintype.card (ZMod q))^4))) +
      ((PBSHadamard.factors finalD).map (fun factor => JointMatrixOpening.error (K := ProductP) (m := (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawProductBase productBuild) memory).code factor).m)
        (b := 4) (queries := (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawProductBase productBuild) memory).code factor).queries) (((KeySwitchSourceFactories.product tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawProductBase productBuild) memory).domain factor) ((fun _ _ => tailSource.radius) memory factor))).sum ≤ productEpsilon)

variable
    (rawReconstructionBase : Memory → PaddedLinear.Scheme (ZMod q) Input Digest Cfg ReconstructionResponse Memory ReconstructionCommitMemory heights (2*finalD+2) 4 (1+finalC))
    (reconstructionBuild : (memory : Memory) → ((Fin (2*finalD+2) → Digest) × ReconstructionCommitMemory) →
      PackedLinearOracle.Packet (ZMod q) (Fin (2*finalD+2)) Memory 4 (1+finalC) → (factor : Fin (2*finalD+2)) →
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
      ((1+finalC : ℕ) : ENNReal)*(((((2*4-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^4)) +
      ((AuthenticatedLinear.factors (2*finalD+2)).map (fun factor => JointMatrixOpening.error (K := ReconstructionP) (m := (((KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild) memory).code factor).m)
        (b := 4) (queries := (((KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild) memory).code factor).queries) (((KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild) memory).domain factor) ((fun _ _ => tailSource.radius) memory factor))).sum ≤ reconstructionEpsilon)

variable
    (restricted : ∀ controlRoots : Fin (2*d) → Digest, CheckpointRecordScope.Scoped
      (fun tag => RecordedSourceCoherence.Shape Cfg height tag = Skeleton.perfect (heights tag))
      (PackedPBSFirstReconstruction.program length psi primitive (HonestControlKeySetup.withKeys family controlRoots) inputs base
        (AuthenticatedZeroCheck.nativeScheme q 2 firstSmall roundSmall hadNodes hs) nodesEnough radix linearBase))
    [nativeInstance130 : ∀ root : PaddedMixedWidthLookupOpeningFamily.Root (2*finalD+1) (∑ i, compareRepetitions i), NeZero ((LogicalRectangularSourceGeometry.symbolWidth (e := 3) (padding := 1) (symbols := 4) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i))) root)]
    [nativeInstance131 : ∀ root, NeZero (PaddedMixedWidthLookupOpeningFamily.layout (LogicalRectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper tailFits tailHelperFits tailQueries tailHelperQueries) root).m]

    (rawCompareConfig : Memory → RectangularRequestLookup.Parameters (ZMod q) CompareK CompareMessage Memory Cfg Input Digest Memory CompareHelperMemory
      3 1 2 (1+finalC) (2*finalD+1) finalD (fun _ => 3) (fun _ => (2^bits)*2) compareRepetitions compareMode)
    (compareP : ℕ) [nativeInstance135 : CharP CompareK compareP] (compareSmall : 2*1 ≤ compareP)

    (compareEnough : ∀ root, (LogicalRectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper tailFits tailHelperFits tailQueries tailHelperQueries).m root ≤ Fintype.card (Fin (2^heights ((LogicalRectangularSourceGeometry.tag (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper) root))))

    (compareFallback : PaddedMixedWidthLookupOpeningFamily.Packet (ZMod q) CompareK (3+1) (2*finalD+1) (2+(1+finalC)) (∑ i, compareRepetitions i))
    (compareBehavior : Memory → RectangularStagedSharedLookup.Emission (2*finalD+1) (∑ i, compareRepetitions i) Digest Memory
        (RequestLookupPairMiddle.Memory CompareK CompareHelperMemory compareRepetitions) →
      RectangularSharedLookupPCS.Selection (ZMod q) CompareK Memory (3+1) (2*finalD+1) (∑ i, compareRepetitions i) (2+(1+finalC)) →
      (root : PaddedMixedWidthLookupOpeningFamily.Root (2*finalD+1) (∑ i, compareRepetitions i)) →
      RectangularVariableWidthOpening.Protocol (ZMod q) Input Digest Cfg CompareResponse Memory (PaddedMixedWidthLookupOpeningFamily.packedWidth (3+1) (3+0)) (LogicalRectangularSourceGeometry.symbolWidth (e := 3) (padding := 1) (symbols := 4) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i))) heights (LogicalRectangularSourceGeometry.tag (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper) (PaddedMixedWidthLookupOpeningFamily.layout (LogicalRectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper tailFits tailHelperFits tailQueries tailHelperQueries)) root)
    (comparePairEnough : ∀ index, (fun _ => (2^bits)*2) index+1 < Fintype.card CompareK)
    (compareLookupSmall : ∀ memory index, ((fun memory => RadixComparisonParameters.configure (rawCompareConfig memory)) memory).active index < compareP)
    (compareBuild : Memory → RectangularStagedSharedLookup.SourceEmission (2*finalD+1) Digest Memory →
      RequestLookupPairs.Vector CompareK compareRepetitions → OracleComp (SharedSequence.Shared Cfg Input Digest)
        (RectangularStagedSharedLookup.HelperEmission (∑ i, compareRepetitions i) Digest CompareHelperMemory))
    (compareDistanceLarge : ∀ root, (LogicalRectangularSourceGeometry.radius tailSource.radius tailHelper.radius) root < Fintype.card (ZMod q))
    (compareDistance : ∀ root, 3*(LogicalRectangularSourceGeometry.radius tailSource.radius tailHelper.radius) root <
      Code.minDist (BlockCode.code ((LogicalRectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper) root) ((LogicalRectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper tailFits tailHelperFits tailQueries tailHelperQueries).m root) ((LogicalRectangularSourceGeometry.symbolWidth (e := 3) (padding := 1) (symbols := 4) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i))) root) :
        Set (Fin (2^heights ((LogicalRectangularSourceGeometry.tag (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper) root)) → Fin ((LogicalRectangularSourceGeometry.symbolWidth (e := 3) (padding := 1) (symbols := 4) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i))) root) → ZMod q)))

  (controlParameters : Fin (2*d) → RecordedPaddedSource.Parameters (ZMod q) Cfg heights (2^lanes))
  (controls : HonestControlKeyTable.Controls (q := q) (cells := cells) (lanes := lanes) (rows := rows) (levels := d))

    (radixLarge : 1 < 2^bits) (radixSmall : 2^bits < q) (enough : q-1 < (2^bits)^finalD)

attribute [local irreducible] prEvent MonadAttach.support PackedPBSJointSetupExtraction.witness PackedPBSJointSetupIncrement.witness RetainedCanonicalOutput.Wrong RetainedCanonicalOutput.Risk PackedPBSKeySwitchExtraction.SelectedNTT.known PackedPBSKeySwitchExtraction.SelectedNTT.ntt PackedPBSKeySwitchExtraction.Frame.comparison PaddedPublicZeroCheck.witness
variable {ExtractionResponse ExtractionCommitMemory ExtractionK : Type}
    [Field ExtractionK] [Algebra (ZMod q) ExtractionK] [Fintype ExtractionK] [DecidableEq ExtractionK]
    (extractionLog : finalC+2 = finalC+2) (positive : 0 < dimension)
    (output : NativePublic.Ciphertext q dimension)
    (extractionFirstSmall : (2*(2^2)-1)*2+1 ≤ q)
    (extractionRoundSmall : (2*(2^2)-1)*3+1 ≤ q)
    (extractionNodes : 2*(2^2) ≤ (2*(2^2)-1)*2+1)
    (rawExtractionBase : Memory → KeySwitchPaddedExtraction.Scheme (q := q) (c := finalC) (lanes := 2)
      (Input := Input) (Cfg := Cfg) (Response := ExtractionResponse) (Memory := Memory) (CommitMemory := ExtractionCommitMemory) (heights := heights))
    (extractionBuild : (memory : Memory) → ((Unit → Digest) × ExtractionCommitMemory) →
      PreparedPublicZeroTerminal.Packet (ZMod q) Unit Memory 4 finalC → (factor : Unit) →
        SingletonOpening.Protocol (ZMod q) Input Digest Cfg ExtractionResponse Memory 4 tailSource.front tailSource.suffix
          tailSource.degree tailQueries (heights tailSource.tag))
    [SampleableType ((Fin (2^tailSource.front) × Fin 4) → ExtractionK)]
    (extractionBasis : Module.Basis (Fin 4) (ZMod q) ExtractionK)
    (extractionEnough : ∀ memory factor, (((KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawExtractionBase extractionBuild) memory).code factor).m ≤ Fintype.card (Fin (2^heights (((KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawExtractionBase extractionBuild) memory).tag factor))))

    (extractionSmall : ∀ memory factor, ((fun _ _ => tailSource.radius) memory factor : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := ExtractionK) (((KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawExtractionBase extractionBuild) memory).domain factor)) (((KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawExtractionBase extractionBuild) memory).code factor).m :
        Set (Fin (2^heights (((KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawExtractionBase extractionBuild) memory).tag factor)) → ExtractionK)) : ℚ≥0)/3)
    (shape : dimension ≤ 2^(finalC+2))
variable [nativePublicDigestFinite : Fintype Digest]

/-- The safe canonical switching/extraction event at the actual full return. -/
abbrev safe_tail_probability_le :=
  letI (index : Fin (finalD+1)) (memory : Memory) (side : Bool) :
      SampleableType ((Fin (2^(((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code side).front) × Fin 4) → FinalP) := nativeInstance121
  letI (memory : Memory) (factor : PBSHadamard.Factor finalD) :
      SampleableType ((Fin (2^(((KeySwitchSourceFactories.product tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawProductBase productBuild) memory).code factor).front) × Fin 4) → ProductP) := nativeInstance125
  letI (memory : Memory) (factor : Fin (2*finalD+2)) :
      SampleableType ((Fin (2^(((KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild) memory).code factor).front) × Fin 4) → ReconstructionP) := nativeInstance129
  letI (memory : Memory) (factor : Unit) :
      NeZero (((KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawExtractionBase extractionBuild) memory).code factor).m := nativeInstance109
  letI (memory : Memory) (factor : Unit) :
      SampleableType ((Fin (2^(((KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawExtractionBase extractionBuild) memory).code factor).front) × Fin 4) → ExtractionK) := inferInstanceAs (SampleableType ((Fin (2^tailSource.front) × Fin 4) → ExtractionK))
  (PackedPBSNativePublicOutputBound.final_safe_probability_le
    (dimension := dimension)
    (q := q)
    (finalC := finalC)
    (bits := bits)
    (d := d)
    (b := b)
    (c := c)
    (r := r)
    (k := k)
    (n := n)
    (front := front)
    (suffix := suffix)
    (m := m)
    (queries := queries)
    (height := height)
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
    (e := e)
    (padding := padding)
    (helperPadding := helperPadding)
    (lookupC := lookupC)
    (lookupRow := lookupRow)
    (requests := requests)
    (widths := widths)
    (sizes := sizes)
    (repetitions := repetitions)
    (mode := mode)
    (heights := heights)
    (tag := tag)
    (g := g)
    (symbolWidth := symbolWidth)
    (SecondK := SecondK)
    (SecondLookupMessage := SecondLookupMessage)
    (SecondLookupResponse := SecondLookupResponse)
    (SecondHelperMemory := SecondHelperMemory)
    (secondE := secondE)
    (secondPadding := secondPadding)
    (secondHelperPadding := secondHelperPadding)
    (secondLookupC := secondLookupC)
    (secondLookupRow := secondLookupRow)
    (secondRequests := secondRequests)
    (secondWidths := secondWidths)
    (secondSizes := secondSizes)
    (secondRepetitions := secondRepetitions)
    (secondMode := secondMode)
    (secondTag := secondTag)
    (secondG := secondG)
    (secondSymbolWidth := secondSymbolWidth)
    (lanes := lanes)
    (cells := cells)
    (rows := rows)
    (rounds := rounds)
    (AccResponse := AccResponse)
    (AccP := AccP)
    (accFront := accFront)
    (accSuffix := accSuffix)
    (accM := accM)
    (accQueries := accQueries)
    (accHeight := accHeight)
    (MonoResponse := MonoResponse)
    (MonoCommitMemory := MonoCommitMemory)
    (monoK := monoK)
    (monoFront := monoFront)
    (monoSuffix := monoSuffix)
    (monoM := monoM)
    (monoQueries := monoQueries)
    (monoHeight := monoHeight)
    (ZeroResponse := ZeroResponse)
    (ZeroCommitMemory := ZeroCommitMemory)
    (zeroFront := zeroFront)
    (zeroSuffix := zeroSuffix)
    (zeroM := zeroM)
    (zeroQueries := zeroQueries)
    (zeroHeight := zeroHeight)
    (MonoP := MonoP)
    (ZeroP := ZeroP)
    (InputResponse := InputResponse)
    (InputCommitMemory := InputCommitMemory)
    (inputFront := tailSource.front)
    (inputSuffix := tailSource.suffix)
    (inputM := tailSource.degree)
    (inputQueries := tailQueries)
    (inputHeight := (heights tailSource.tag))
    (InputP := InputP)
    (FinalResponse := FinalResponse)
    (FinalCommitMemory := FinalCommitMemory)
    (FinalP := FinalP)
    (finalD := finalD)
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
    (compareHelperPadding := 0)
    (compareRepetitions := compareRepetitions)
    (compareMode := compareMode)
    (compareTag := (LogicalRectangularSourceGeometry.tag (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper))
    (compareG := (LogicalRectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper tailFits tailHelperFits tailQueries tailHelperQueries))
    (compareSymbolWidth := (LogicalRectangularSourceGeometry.symbolWidth (e := 3) (padding := 1) (symbols := 4) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i))))
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (claimed := claimed)
    (traceRounds := traceRounds)
    (publicLength := publicLength)
    (accBehavior := accBehavior)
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
    (accBasis := accBasis)
    (accEnough := accEnough)
    (accCapacity := accCapacity)
    (accRadius := accRadius)
    (accEpsilon := accEpsilon)
    (accGeometry := accGeometry)
    (accSmall := accSmall)
    (accCalibrated := accCalibrated)
    (monoLength := monoLength)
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
    (accLength := accLength)
    (inputReference := inputReference)
    (inputLength := inputLength)
    (inputSmall := inputSmall)
    (inputBase := (KeySwitchSourceFactories.known tailSource hs.encoding tailFits rawInputBase))
    (inputBasis := inputBasis)
    (inputEnough := inputEnough)
    (inputCapacity := tailSource.capacity)
    (inputRadius := tailSource.radius)
    (inputEpsilon := inputEpsilon)
    (inputGeometry := (fun _ => rfl))
    (inputSmallDistance := inputSmallDistance)
    (inputCalibrated := inputCalibrated)
    (finalFamily := finalFamily)
    (finalNodes := finalNodes)
    (finalLength := finalLength)
    (finalBase := (KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild))
    (finalBasis := finalBasis)
    (finalEnough := finalEnough)
    (finalCapacity := (fun _ _ _ => tailSource.capacity))
    (finalRadius := (fun _ _ _ => tailSource.radius))
    (finalEpsilon := finalEpsilon)
    (finalSmall := finalSmall)
    (finalCalibrated := finalCalibrated)
    (productFirstSmall := productFirstSmall)
    (productRoundSmall := productRoundSmall)
    (productNodes := productNodes)
    (productBase := (KeySwitchSourceFactories.product tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawProductBase productBuild))
    (productBasis := productBasis)
    (productEnough := productEnough)
    (productCapacity := (fun _ _ => tailSource.capacity))
    (productRadius := (fun _ _ => tailSource.radius))
    (productEpsilon := productEpsilon)
    (productSmall := productSmall)
    (productCalibrated := productCalibrated)
    (reconstructionBase := (KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild))
    (reconstructionBasis := reconstructionBasis)
    (reconstructionEnough := reconstructionEnough)
    (reconstructionCapacity := (fun _ _ => tailSource.capacity))
    (reconstructionRadius := (fun _ _ => tailSource.radius))
    (reconstructionEpsilon := reconstructionEpsilon)
    (reconstructionSmall := reconstructionSmall)
    (reconstructionCalibrated := reconstructionCalibrated)
    (restricted := restricted)
    (compareTags := (by intros; rfl))
    (compareConfig := (fun memory => RadixComparisonParameters.configure (rawCompareConfig memory)))
    (compareP := compareP)
    (compareSmall := compareSmall)
    (compareDomain := (LogicalRectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper))
    (compareEnough := compareEnough)
    (compareCapacity := (LogicalRectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper tailFits tailHelperFits tailQueries tailHelperQueries))
    (compareRadius := (LogicalRectangularSourceGeometry.radius tailSource.radius tailHelper.radius))
    (compareFallback := compareFallback)
    (compareBehavior := compareBehavior)
    (comparePairEnough := comparePairEnough)
    (compareLookupSmall := compareLookupSmall)
    (compareBuild := compareBuild)
    (compareDistanceLarge := compareDistanceLarge)
    (compareDistance := compareDistance)
    (setupParameters := (fun _ => tailSource))
    (controlParameters := controlParameters)
    (controls := controls)
    (compareSourceSymbols := (fun _ => rfl))
    (setupGeometry := (by intros; rfl))
    (honestDegree := (by intro level; have h := compareEnough (.inl (0 : Fin (2*finalD+1))); change tailSource.degree ≤ Fintype.card (Fin (2^heights tailSource.tag)) at h; simpa only [Fintype.card_fin] using h))
    (honestMargin := (by intro level; have h := compareDistance (.inl (0 : Fin (2*finalD+1))); change 3*tailSource.radius < _ at h; exact lt_of_le_of_lt (Nat.mul_le_mul_right tailSource.radius (by decide : 2 ≤ 3)) h))
    (honestFits := (fun _ => (Nat.add_comm finalC 1).le.trans tailFits))
    (coefficientRouting := (by intros; rfl))
    (evaluationRouting := (by intros; rfl))
    (knownRouting := (by intros; exact AmbientSourceGeometry.parameters tailSource))
    (lookupRouting := (by intros; rfl))
    (slotOrder := (by intros; rfl))
    (publicTables := (by intros; rfl))
    (full := (by intros; rfl))
    (radixLarge := radixLarge)
    (radixSmall := radixSmall)
    (enough := enough)
    (ExtractionResponse := ExtractionResponse)
    (ExtractionCommitMemory := ExtractionCommitMemory)
    (ExtractionK := ExtractionK)
    (extractionLog := extractionLog)
    (positive := positive)
    (output := output)
    (extractionFirstSmall := extractionFirstSmall)
    (extractionRoundSmall := extractionRoundSmall)
    (extractionNodes := extractionNodes)
    (extractionBase := (KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawExtractionBase extractionBuild))
    (extractionBasis := extractionBasis)
    (extractionEnough := extractionEnough)
    (extractionCapacity := (fun _ _ => tailSource.capacity))
    (extractionRadius := (fun _ _ => tailSource.radius))
    (extractionSmall := extractionSmall)
    (shape := shape)
    (associated := (KeySwitchExtractionSourceAssociation.associated
    (q := q)
    (finalC := finalC)
    (bits := bits)
    (d := d)
    (b := b)
    (c := c)
    (r := r)
    (k := k)
    (n := n)
    (front := front)
    (suffix := suffix)
    (m := m)
    (queries := queries)
    (height := height)
    (Input := Input)
    (Cfg := Cfg)
    (Response := Response)
    (Memory := Memory)
    (CommitMemory := CommitMemory)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (base := base)
    (hs := (AuthenticatedZeroCheck.nativeScheme q 2 firstSmall roundSmall hadNodes hs))
    (nodesEnough := nodesEnough)
    (radix := radix)
    (linearBase := linearBase)
    (AccResponse := AccResponse)
    (accB := (2^lanes))
    (accC := cells)
    (accR := rows)
    (accFront := accFront)
    (accSuffix := accSuffix)
    (accM := accM)
    (accQueries := accQueries)
    (accHeight := accHeight)
    (lanes := lanes)
    (cells := cells)
    (rows := rows)
    (rounds := rounds)
    (MonoResponse := MonoResponse)
    (MonoCommitMemory := MonoCommitMemory)
    (monoK := monoK)
    (monoFront := monoFront)
    (monoSuffix := monoSuffix)
    (monoM := monoM)
    (monoQueries := monoQueries)
    (monoHeight := monoHeight)
    (ZeroResponse := ZeroResponse)
    (ZeroCommitMemory := ZeroCommitMemory)
    (zeroFront := zeroFront)
    (zeroSuffix := zeroSuffix)
    (zeroM := zeroM)
    (zeroQueries := zeroQueries)
    (zeroHeight := zeroHeight)
    (InputResponse := InputResponse)
    (InputCommitMemory := InputCommitMemory)
    (inputFront := tailSource.front)
    (inputSuffix := tailSource.suffix)
    (inputM := tailSource.degree)
    (inputQueries := tailQueries)
    (inputHeight := (heights tailSource.tag))
    (FinalResponse := FinalResponse)
    (FinalCommitMemory := FinalCommitMemory)
    (finalD := finalD)
    (ProductResponse := ProductResponse)
    (ProductCommitMemory := ProductCommitMemory)
    (ReconstructionResponse := ReconstructionResponse)
    (ReconstructionCommitMemory := ReconstructionCommitMemory)
    (repetitions := compareRepetitions)
    (dimension := dimension)
    (ExtractionResponse := ExtractionResponse)
    (ExtractionCommitMemory := ExtractionCommitMemory)
    (dummy := dummy)
    (first := (RectangularPBSComparisonStage.scheme (helperPadding := helperPadding) hs.encoding config p small domain fallback behavior pairEnough build))
    (second := (RectangularPBSComparisonStage.scheme (helperPadding := secondHelperPadding) hs.encoding secondConfig secondP secondSmall secondDomain secondFallback secondBehavior secondPairEnough secondBuild))
    (source := tailSource)
    (fits := tailFits)
    (tailQueries := tailQueries)
    (secondBase := secondBase)
    (accumulators := accumulators)
    (factory := (PublicAccumulatorLog.factory (q := q) (Input := Input) (Digest := Digest) (Cfg := Cfg) (Response := AccResponse) (Memory := Memory) (CommitMemory := Memory) (front := accFront) (suffix := accSuffix) (m := accM) (queries := accQueries) (height := accHeight) (PublicAccumulatorLog.exponent_eq publicLength) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2)) claimed accBehavior))
    (monoLength := monoLength)
    (evaluations := evaluations)
    (monoBase := monoBase)
    (firstSmall := zeroFirstSmall)
    (roundSmall := zeroRoundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (zeroBase := zeroBase)
    (accLength := accLength)
    (inputReference := inputReference)
    (inputLength := inputLength)
    (inputSmall := inputSmall)
    (inputBase := (KeySwitchSourceFactories.known tailSource hs.encoding tailFits rawInputBase))
    (finalFamily := finalFamily)
    (finalNodes := finalNodes)
    (finalLength := finalLength)
    (rawFinalBase := rawFinalBase)
    (finalBuild := finalBuild)
    (productFirstSmall := productFirstSmall)
    (productRoundSmall := productRoundSmall)
    (productNodes := productNodes)
    (productBase := (KeySwitchSourceFactories.product tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawProductBase productBuild))
    (reconstructionBase := (KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild))
    (comparisonBase := (fun memory => RectangularPBSComparisonStage.scheme (helperPadding := 0) (heights := heights) hs.encoding (RadixComparisonParameters.configure (rawCompareConfig memory)) compareP compareSmall (LogicalRectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper) compareFallback (compareBehavior memory) comparePairEnough (compareBuild memory)))
    (extractionLog := extractionLog)
    (positive := positive)
    (output := output)
    (extractionFirstSmall := extractionFirstSmall)
    (extractionRoundSmall := extractionRoundSmall)
    (extractionNodes := extractionNodes)
    (rawExtractionBase := rawExtractionBase)
    (extractionBuild := extractionBuild)
    (original := publicKey.switching)
    (setupParameters := (fun _ => tailSource))
    (controlParameters := controlParameters)
    (controls := controls))))

/-- One complete history charge, the remaining blind-claim event and derived
final-stage arithmetic rates, without incoming tail routing certificates. -/
abbrev charged_output_le :=
  letI (index : Fin (finalD+1)) (memory : Memory) (side : Bool) :
      SampleableType ((Fin (2^(((KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild) index memory).code side).front) × Fin 4) → FinalP) := nativeInstance121
  letI (memory : Memory) (factor : PBSHadamard.Factor finalD) :
      SampleableType ((Fin (2^(((KeySwitchSourceFactories.product tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawProductBase productBuild) memory).code factor).front) × Fin 4) → ProductP) := nativeInstance125
  letI (memory : Memory) (factor : Fin (2*finalD+2)) :
      SampleableType ((Fin (2^(((KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild) memory).code factor).front) × Fin 4) → ReconstructionP) := nativeInstance129
  letI (memory : Memory) (factor : Unit) :
      NeZero (((KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawExtractionBase extractionBuild) memory).code factor).m := nativeInstance109
  letI (memory : Memory) (factor : Unit) :
      SampleableType ((Fin (2^(((KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawExtractionBase extractionBuild) memory).code factor).front) × Fin 4) → ExtractionK) := inferInstanceAs (SampleableType ((Fin (2^tailSource.front) × Fin 4) → ExtractionK))
  (PackedPBSNativePublicOutputBound.charged_output_le
    (dimension := dimension)
    (q := q)
    (finalC := finalC)
    (bits := bits)
    (d := d)
    (b := b)
    (c := c)
    (r := r)
    (k := k)
    (n := n)
    (front := front)
    (suffix := suffix)
    (m := m)
    (queries := queries)
    (height := height)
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
    (e := e)
    (padding := padding)
    (helperPadding := helperPadding)
    (lookupC := lookupC)
    (lookupRow := lookupRow)
    (requests := requests)
    (widths := widths)
    (sizes := sizes)
    (repetitions := repetitions)
    (mode := mode)
    (heights := heights)
    (tag := tag)
    (g := g)
    (symbolWidth := symbolWidth)
    (SecondK := SecondK)
    (SecondLookupMessage := SecondLookupMessage)
    (SecondLookupResponse := SecondLookupResponse)
    (SecondHelperMemory := SecondHelperMemory)
    (secondE := secondE)
    (secondPadding := secondPadding)
    (secondHelperPadding := secondHelperPadding)
    (secondLookupC := secondLookupC)
    (secondLookupRow := secondLookupRow)
    (secondRequests := secondRequests)
    (secondWidths := secondWidths)
    (secondSizes := secondSizes)
    (secondRepetitions := secondRepetitions)
    (secondMode := secondMode)
    (secondTag := secondTag)
    (secondG := secondG)
    (secondSymbolWidth := secondSymbolWidth)
    (lanes := lanes)
    (cells := cells)
    (rows := rows)
    (rounds := rounds)
    (AccResponse := AccResponse)
    (AccP := AccP)
    (accFront := accFront)
    (accSuffix := accSuffix)
    (accM := accM)
    (accQueries := accQueries)
    (accHeight := accHeight)
    (MonoResponse := MonoResponse)
    (MonoCommitMemory := MonoCommitMemory)
    (monoK := monoK)
    (monoFront := monoFront)
    (monoSuffix := monoSuffix)
    (monoM := monoM)
    (monoQueries := monoQueries)
    (monoHeight := monoHeight)
    (ZeroResponse := ZeroResponse)
    (ZeroCommitMemory := ZeroCommitMemory)
    (zeroFront := zeroFront)
    (zeroSuffix := zeroSuffix)
    (zeroM := zeroM)
    (zeroQueries := zeroQueries)
    (zeroHeight := zeroHeight)
    (MonoP := MonoP)
    (ZeroP := ZeroP)
    (InputResponse := InputResponse)
    (InputCommitMemory := InputCommitMemory)
    (inputFront := tailSource.front)
    (inputSuffix := tailSource.suffix)
    (inputM := tailSource.degree)
    (inputQueries := tailQueries)
    (inputHeight := (heights tailSource.tag))
    (InputP := InputP)
    (FinalResponse := FinalResponse)
    (FinalCommitMemory := FinalCommitMemory)
    (FinalP := FinalP)
    (finalD := finalD)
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
    (compareHelperPadding := 0)
    (compareRepetitions := compareRepetitions)
    (compareMode := compareMode)
    (compareTag := (LogicalRectangularSourceGeometry.tag (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper))
    (compareG := (LogicalRectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper tailFits tailHelperFits tailQueries tailHelperQueries))
    (compareSymbolWidth := (LogicalRectangularSourceGeometry.symbolWidth (e := 3) (padding := 1) (symbols := 4) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i))))
    (brBits := brBits)
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (claimed := claimed)
    (traceRounds := traceRounds)
    (publicLength := publicLength)
    (accBehavior := accBehavior)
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
    (accBasis := accBasis)
    (accEnough := accEnough)
    (accCapacity := accCapacity)
    (accRadius := accRadius)
    (accEpsilon := accEpsilon)
    (accGeometry := accGeometry)
    (accSmall := accSmall)
    (accCalibrated := accCalibrated)
    (monoLength := monoLength)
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
    (accLength := accLength)
    (inputReference := inputReference)
    (inputLength := inputLength)
    (inputSmall := inputSmall)
    (inputBase := (KeySwitchSourceFactories.known tailSource hs.encoding tailFits rawInputBase))
    (inputBasis := inputBasis)
    (inputEnough := inputEnough)
    (inputCapacity := tailSource.capacity)
    (inputRadius := tailSource.radius)
    (inputEpsilon := inputEpsilon)
    (inputGeometry := (fun _ => rfl))
    (inputSmallDistance := inputSmallDistance)
    (inputCalibrated := inputCalibrated)
    (finalFamily := finalFamily)
    (finalNodes := finalNodes)
    (finalLength := finalLength)
    (finalBase := (KeySwitchSourceFactories.ntt tailSource tailFits rawFinalBase finalBuild))
    (finalBasis := finalBasis)
    (finalEnough := finalEnough)
    (finalCapacity := (fun _ _ _ => tailSource.capacity))
    (finalRadius := (fun _ _ _ => tailSource.radius))
    (finalEpsilon := finalEpsilon)
    (finalSmall := finalSmall)
    (finalCalibrated := finalCalibrated)
    (productFirstSmall := productFirstSmall)
    (productRoundSmall := productRoundSmall)
    (productNodes := productNodes)
    (productBase := (KeySwitchSourceFactories.product tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawProductBase productBuild))
    (productBasis := productBasis)
    (productEnough := productEnough)
    (productCapacity := (fun _ _ => tailSource.capacity))
    (productRadius := (fun _ _ => tailSource.radius))
    (productEpsilon := productEpsilon)
    (productSmall := productSmall)
    (productCalibrated := productCalibrated)
    (reconstructionBase := (KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild))
    (reconstructionBasis := reconstructionBasis)
    (reconstructionEnough := reconstructionEnough)
    (reconstructionCapacity := (fun _ _ => tailSource.capacity))
    (reconstructionRadius := (fun _ _ => tailSource.radius))
    (reconstructionEpsilon := reconstructionEpsilon)
    (reconstructionSmall := reconstructionSmall)
    (reconstructionCalibrated := reconstructionCalibrated)
    (restricted := restricted)
    (compareTags := (by intros; rfl))
    (compareConfig := (fun memory => RadixComparisonParameters.configure (rawCompareConfig memory)))
    (compareP := compareP)
    (compareSmall := compareSmall)
    (compareDomain := (LogicalRectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper))
    (compareEnough := compareEnough)
    (compareCapacity := (LogicalRectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper tailFits tailHelperFits tailQueries tailHelperQueries))
    (compareRadius := (LogicalRectangularSourceGeometry.radius tailSource.radius tailHelper.radius))
    (compareFallback := compareFallback)
    (compareBehavior := compareBehavior)
    (comparePairEnough := comparePairEnough)
    (compareLookupSmall := compareLookupSmall)
    (compareBuild := compareBuild)
    (compareDistanceLarge := compareDistanceLarge)
    (compareDistance := compareDistance)
    (setupParameters := (fun _ => tailSource))
    (controlParameters := controlParameters)
    (controls := controls)
    (compareSourceSymbols := (fun _ => rfl))
    (setupGeometry := (by intros; rfl))
    (honestDegree := (by intro level; have h := compareEnough (.inl (0 : Fin (2*finalD+1))); change tailSource.degree ≤ Fintype.card (Fin (2^heights tailSource.tag)) at h; simpa only [Fintype.card_fin] using h))
    (honestMargin := (by intro level; have h := compareDistance (.inl (0 : Fin (2*finalD+1))); change 3*tailSource.radius < _ at h; exact lt_of_le_of_lt (Nat.mul_le_mul_right tailSource.radius (by decide : 2 ≤ 3)) h))
    (honestFits := (fun _ => (Nat.add_comm finalC 1).le.trans tailFits))
    (coefficientRouting := (by intros; rfl))
    (evaluationRouting := (by intros; rfl))
    (knownRouting := (by intros; exact AmbientSourceGeometry.parameters tailSource))
    (lookupRouting := (by intros; rfl))
    (slotOrder := (by intros; rfl))
    (publicTables := (by intros; rfl))
    (full := (by intros; rfl))
    (radixLarge := radixLarge)
    (radixSmall := radixSmall)
    (enough := enough)
    (ExtractionResponse := ExtractionResponse)
    (ExtractionCommitMemory := ExtractionCommitMemory)
    (ExtractionK := ExtractionK)
    (extractionLog := extractionLog)
    (positive := positive)
    (output := output)
    (extractionFirstSmall := extractionFirstSmall)
    (extractionRoundSmall := extractionRoundSmall)
    (extractionNodes := extractionNodes)
    (extractionBase := (KeySwitchSourceFactories.extraction tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawExtractionBase extractionBuild))
    (extractionBasis := extractionBasis)
    (extractionEnough := extractionEnough)
    (extractionCapacity := (fun _ _ => tailSource.capacity))
    (extractionRadius := (fun _ _ => tailSource.radius))
    (extractionSmall := extractionSmall)
    (shape := shape)
    (associated := (KeySwitchExtractionSourceAssociation.associated
    (q := q)
    (finalC := finalC)
    (bits := bits)
    (d := d)
    (b := b)
    (c := c)
    (r := r)
    (k := k)
    (n := n)
    (front := front)
    (suffix := suffix)
    (m := m)
    (queries := queries)
    (height := height)
    (Input := Input)
    (Cfg := Cfg)
    (Response := Response)
    (Memory := Memory)
    (CommitMemory := CommitMemory)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (base := base)
    (hs := (AuthenticatedZeroCheck.nativeScheme q 2 firstSmall roundSmall hadNodes hs))
    (nodesEnough := nodesEnough)
    (radix := radix)
    (linearBase := linearBase)
    (AccResponse := AccResponse)
    (accB := (2^lanes))
    (accC := cells)
    (accR := rows)
    (accFront := accFront)
    (accSuffix := accSuffix)
    (accM := accM)
    (accQueries := accQueries)
    (accHeight := accHeight)
    (lanes := lanes)
    (cells := cells)
    (rows := rows)
    (rounds := rounds)
    (MonoResponse := MonoResponse)
    (MonoCommitMemory := MonoCommitMemory)
    (monoK := monoK)
    (monoFront := monoFront)
    (monoSuffix := monoSuffix)
    (monoM := monoM)
    (monoQueries := monoQueries)
    (monoHeight := monoHeight)
    (ZeroResponse := ZeroResponse)
    (ZeroCommitMemory := ZeroCommitMemory)
    (zeroFront := zeroFront)
    (zeroSuffix := zeroSuffix)
    (zeroM := zeroM)
    (zeroQueries := zeroQueries)
    (zeroHeight := zeroHeight)
    (InputResponse := InputResponse)
    (InputCommitMemory := InputCommitMemory)
    (inputFront := tailSource.front)
    (inputSuffix := tailSource.suffix)
    (inputM := tailSource.degree)
    (inputQueries := tailQueries)
    (inputHeight := (heights tailSource.tag))
    (FinalResponse := FinalResponse)
    (FinalCommitMemory := FinalCommitMemory)
    (finalD := finalD)
    (ProductResponse := ProductResponse)
    (ProductCommitMemory := ProductCommitMemory)
    (ReconstructionResponse := ReconstructionResponse)
    (ReconstructionCommitMemory := ReconstructionCommitMemory)
    (repetitions := compareRepetitions)
    (dimension := dimension)
    (ExtractionResponse := ExtractionResponse)
    (ExtractionCommitMemory := ExtractionCommitMemory)
    (dummy := dummy)
    (first := (RectangularPBSComparisonStage.scheme (helperPadding := helperPadding) hs.encoding config p small domain fallback behavior pairEnough build))
    (second := (RectangularPBSComparisonStage.scheme (helperPadding := secondHelperPadding) hs.encoding secondConfig secondP secondSmall secondDomain secondFallback secondBehavior secondPairEnough secondBuild))
    (source := tailSource)
    (fits := tailFits)
    (tailQueries := tailQueries)
    (secondBase := secondBase)
    (accumulators := accumulators)
    (factory := (PublicAccumulatorLog.factory (q := q) (Input := Input) (Digest := Digest) (Cfg := Cfg) (Response := AccResponse) (Memory := Memory) (CommitMemory := Memory) (front := accFront) (suffix := accSuffix) (m := accM) (queries := accQueries) (height := accHeight) (PublicAccumulatorLog.exponent_eq publicLength) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2)) claimed accBehavior))
    (monoLength := monoLength)
    (evaluations := evaluations)
    (monoBase := monoBase)
    (firstSmall := zeroFirstSmall)
    (roundSmall := zeroRoundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (zeroBase := zeroBase)
    (accLength := accLength)
    (inputReference := inputReference)
    (inputLength := inputLength)
    (inputSmall := inputSmall)
    (inputBase := (KeySwitchSourceFactories.known tailSource hs.encoding tailFits rawInputBase))
    (finalFamily := finalFamily)
    (finalNodes := finalNodes)
    (finalLength := finalLength)
    (rawFinalBase := rawFinalBase)
    (finalBuild := finalBuild)
    (productFirstSmall := productFirstSmall)
    (productRoundSmall := productRoundSmall)
    (productNodes := productNodes)
    (productBase := (KeySwitchSourceFactories.product tailSource ((Nat.add_comm finalC 1).le.trans tailFits) rawProductBase productBuild))
    (reconstructionBase := (KeySwitchSourceFactories.reconstruction tailSource tailFits rawReconstructionBase reconstructionBuild))
    (comparisonBase := (fun memory => RectangularPBSComparisonStage.scheme (helperPadding := 0) (heights := heights) hs.encoding (RadixComparisonParameters.configure (rawCompareConfig memory)) compareP compareSmall (LogicalRectangularSourceGeometry.domain (e := 3) (padding := 1) (helperPadding := 0) (count := (2*finalD+1)) (jobs := (∑ i, compareRepetitions i)) tailSource tailHelper) compareFallback (compareBehavior memory) comparePairEnough (compareBuild memory)))
    (extractionLog := extractionLog)
    (positive := positive)
    (output := output)
    (extractionFirstSmall := extractionFirstSmall)
    (extractionRoundSmall := extractionRoundSmall)
    (extractionNodes := extractionNodes)
    (rawExtractionBase := rawExtractionBase)
    (extractionBuild := extractionBuild)
    (original := publicKey.switching)
    (setupParameters := (fun _ => tailSource))
    (controlParameters := controlParameters)
    (controls := controls))))

end Native
end
end FormalProof4FHE.HasteBoots.PackedPBSNativeTailFactoryRiskBound
