module
public import FormalProof4FHE.HasteBoots.PackedPBSNativeJointIncrementBound
public import FormalProof4FHE.HasteBoots.PackedPBSNativeJointOutputBound
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicOutput
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtractionAssociation
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtractionAssociatedNativeBound
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupIncrement
public import FormalProof4FHE.HasteBoots.HonestKeySetupReceipts
public import FormalProof4FHE.HasteBoots.ExecutedHonestProductKey
public import FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtractionHistoryProgram
@[expose] public section

/-! Native final-stage arithmetic bounds for the caller-visible corrected PBS
output. The remaining public blind-rotation event is retained explicitly;
there is one complete actual setup/verifier/extraction history charge. This
is not yet a full PBS security or attacker-work theorem. -/
namespace FormalProof4FHE.HasteBoots.PackedPBSNativePublicOutputBound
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

variable {lanes cells rows rounds : ℕ}
variable {AccResponse AccP : Type} {accFront accSuffix accM accQueries accHeight : ℕ}
  [nativeInstance40 : Field AccP] [nativeInstance41 : Algebra (ZMod q) AccP] [nativeInstance42 : Fintype AccP] [nativeInstance43 : DecidableEq AccP]
  [nativeInstance44 : SampleableType (Fin (2^lanes) → ZMod q)]
  [nativeInstance45 : SampleableType (TestMatrix (ZMod q) (2^accFront) (2^lanes))]
  [nativeInstance46 : SampleableType (Fin accQueries → Fin (2^accHeight))]
  [nativeInstance47 : SampleableType ((Fin (2^accFront) × Fin (2^lanes)) → AccP)]

local notation "AccScheme" => AmbientAccumulator.Scheme (ZMod q) Input Digest Cfg AccResponse Memory Memory
  (2^lanes) cells rows accFront accSuffix accM accQueries accHeight

variable {MonoResponse MonoCommitMemory : Type} {monoK monoFront monoSuffix monoM monoQueries monoHeight : ℕ}
  [nativeInstance48 : SampleableType (Fin monoK → Fin (rows+1) → ZMod q)]
  [nativeInstance50 : SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^monoFront) (2^lanes))]
  [nativeInstance51 : SampleableType (Fin monoQueries → Fin (2^monoHeight))]

local notation "MonoScheme" => AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg MonoResponse Memory MonoCommitMemory
  (2^lanes) cells (rows+1) monoK monoFront monoSuffix monoM monoQueries monoHeight

variable {ZeroResponse ZeroCommitMemory : Type} {zeroFront zeroSuffix zeroM zeroQueries zeroHeight : ℕ}
  [nativeInstance52 : SampleableType (Fin (cells+rows) → ZMod q)]
  [nativeInstance53 : SampleableType (PackedZeroReduction.Points (ZMod q) (cells+rows) (2^lanes))]
  [nativeInstance54 : SampleableType (Fin (2^lanes) → Fin (2^lanes) → ZMod q)]
  [nativeInstance55 : SampleableType (Fin (2^lanes) → ((Fin (2^lanes) → ZMod q) × ZMod q))]
  [nativeInstance56 : SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^zeroFront) (2^lanes))]
  [nativeInstance57 : SampleableType (Fin zeroQueries → Fin (2^zeroHeight))]

local notation "ZeroScheme" => AuthenticatedPublicZeroCheck.Scheme (ZMod q) Bool Unit Bool
  (Fin (2^lanes) → Fin ((2*(2^lanes)-1)*2+1) → ZMod q) (Fin ((2*(2^lanes)-1)*3+1) → ZMod q)
  Input Digest Cfg ZeroResponse Memory ZeroCommitMemory (2^lanes) (cells+rows) zeroFront zeroSuffix zeroM zeroQueries zeroHeight

variable {MonoP ZeroP : Type}
  [nativeInstance58 : Field MonoP] [nativeInstance59 : Algebra (ZMod q) MonoP] [nativeInstance60 : Fintype MonoP] [nativeInstance61 : DecidableEq MonoP]
  [nativeInstance62 : Field ZeroP] [nativeInstance63 : Algebra (ZMod q) ZeroP] [nativeInstance64 : Fintype ZeroP] [nativeInstance65 : DecidableEq ZeroP]
  [nativeInstance66 : SampleableType (Fin (rows+1) → ZMod q)]
  [nativeInstance67 : SampleableType ((Fin (2^monoFront) × Fin (2^lanes)) → MonoP)]
  [nativeInstance68 : SampleableType ((Fin (2^zeroFront) × Fin (2^lanes)) → ZeroP)]

variable {InputResponse InputCommitMemory : Type} {inputFront inputSuffix inputM inputQueries inputHeight : ℕ}
  [nativeInstance69 : SampleableType (Fin 4 → ZMod q)]
  [nativeInstance70 : SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^inputFront) 4)]
  [nativeInstance71 : SampleableType (Fin inputQueries → Fin (2^inputHeight))]
local notation "InputScheme" => AmbientKnownInput.Scheme (ZMod q) Input Digest Cfg InputResponse Memory InputCommitMemory
  4 (1+finalC) inputFront inputSuffix inputM inputQueries inputHeight

variable {InputP : Type} [nativeInstance72 : Field InputP] [nativeInstance73 : Algebra (ZMod q) InputP] [nativeInstance74 : Fintype InputP] [nativeInstance75 : DecidableEq InputP]
  [nativeInstance76 : SampleableType ((Fin (2^inputFront) × Fin 4) → InputP)]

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
  {compareHelperPadding : ℕ}
  {compareRepetitions : Fin finalD → ℕ} {compareMode : Mode}
  {compareTag : PaddedMixedWidthLookupOpeningFamily.Root (2*finalD+1) (∑ i, compareRepetitions i) → Cfg}
  {compareG : PaddedMixedWidthLookupOpeningFamily.Geometry 2 (1+finalC) (2*finalD+1) (∑ i, compareRepetitions i)}
  {compareSymbolWidth : PaddedMixedWidthLookupOpeningFamily.Root (2*finalD+1) (∑ i, compareRepetitions i) → ℕ}
  [nativeInstance101 : SampleableType (Fin 1 → CompareK)] [nativeInstance102 : SampleableType (Fin (2+(1+finalC)) → CompareK)]

local notation "PriorBefore" => PackedPBSKeySwitchReconstruction.BeforeFinalReconstruction (q := q) (Response := Response) (CommitMemory := CommitMemory)
  (b := b) (c := c) (r := r) (k := k) (n := n) (front := front) (suffix := suffix) (queries := queries) (height := height)
  (AccResponse := AccResponse) (accB := (2^lanes)) (accC := cells) (accR := rows) (accFront := accFront) (accQueries := accQueries) (accHeight := accHeight)
  (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (lanes := lanes) (cells := cells) (rows := rows)
  (monoK := monoK) (monoFront := monoFront) (monoQueries := monoQueries) (monoHeight := monoHeight)
  (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (zeroFront := zeroFront) (zeroQueries := zeroQueries) (zeroHeight := zeroHeight)
  (InputResponse := InputResponse) (InputCommitMemory := InputCommitMemory) (inputB := 4) (inputC := finalC)
  (inputFront := inputFront) (inputQueries := inputQueries) (inputHeight := inputHeight)

  (FinalResponse := FinalResponse) (FinalCommitMemory := FinalCommitMemory) (finalD := finalD) (finalB := 4) (finalC := finalC)

  (ProductResponse := ProductResponse) (ProductCommitMemory := ProductCommitMemory)

variable (brBits stride : ℕ)
  (publicKey : NativePBS.PublicKey q (2^(finalC+2)) dimension d finalD)
  (publicInput : NativePBS.Inputs q dimension)
  (claimed : NativeBlindRotation.Cipher q (2^(finalC+2)))
  (traceRounds : PackedAccumulatorTrace.Rounds rows)
  (publicLength : 2^cells*(2^lanes) = 2^(finalC+2))
  (accBehavior : Memory → AmbientAccumulator.Scheme (ZMod q) Input Digest Cfg AccResponse Memory Memory
    (2^lanes) cells rows accFront accSuffix accM accQueries accHeight)

section Native

variable [nativeInstance103 : NeZero m] [nativeInstance104 : NeZero b] [nativeInstance105 : NeZero accM] [nativeInstance106 : NeZero (2^lanes)] [nativeInstance107 : NeZero monoM] [nativeInstance108 : NeZero zeroM] [nativeInstance109 : NeZero inputM] [nativeInstance110 : NeZero 4]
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
    (inputLength : 2^finalC*4 = 2^(finalC+2)) (inputSmall : 2*4 ≤ q) (inputBase : Memory → (AmbientKnownInput.Scheme (ZMod q) Input Digest Cfg InputResponse Memory InputCommitMemory
  4 (1+finalC) inputFront inputSuffix inputM inputQueries inputHeight))
    (inputBasis : Module.Basis (Fin 4) (ZMod q) InputP)
    (inputEnough : inputM ≤ Fintype.card (Fin (2^inputHeight))) (inputCapacity : 2^inputSuffix ≤ inputM*4)
    (inputRadius : ℕ) (inputEpsilon : ENNReal)
    (inputGeometry : ∀ memory, heights (inputBase memory).tag = inputHeight)
    (inputSmallDistance : ∀ memory, (inputRadius : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := InputP) (inputBase memory).domain) inputM : Set (Fin (2^inputHeight) → InputP)) : ℚ≥0)/3)
    (inputCalibrated : ∀ memory,
      (((1+finalC : ℕ) : ENNReal)*(((((2*4-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^4))) +
      JointMatrixOpening.error (K := InputP) (m := inputM) (b := 4) (queries := inputQueries) (inputBase memory).domain inputRadius ≤ inputEpsilon)


variable
    (finalFamily : PackedPBSOriginalReferences.Family finalD) (finalNodes : 2*4 ≤ q)
    (finalLength : 2^finalC*4 = 2^(finalC+2))
    (finalBase : Fin (finalD+1) → Memory → PaddedNTT.Scheme (ZMod q) Input Digest Cfg FinalResponse Memory FinalCommitMemory heights 4 finalC 1 4)
    [nativeInstance117 : ∀ index memory side, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((finalBase index memory).code side).front) 4)]

     [nativeInstance120 : ∀ index memory side, NeZero ((finalBase index memory).code side).m]
    [nativeInstance121 : ∀ index memory side, SampleableType ((Fin (2^((finalBase index memory).code side).front) × Fin 4) → FinalP)]
    (finalBasis : Module.Basis (Fin 4) (ZMod q) FinalP)
    (finalEnough : ∀ index memory side, ((finalBase index memory).code side).m ≤
      Fintype.card (Fin (2^heights ((finalBase index memory).tag side))))
    (finalCapacity : ∀ index memory side, 2^((finalBase index memory).code side).suffix ≤ ((finalBase index memory).code side).m*4)
    (finalRadius : Fin (finalD+1) → Memory → Bool → ℕ) (finalEpsilon : Fin (finalD+1) → ENNReal)
    (finalSmall : ∀ index memory side, (finalRadius index memory side : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := FinalP) ((finalBase index memory).domain side))
        ((finalBase index memory).code side).m : Set (Fin (2^heights ((finalBase index memory).tag side)) → FinalP)) : ℚ≥0)/3)
    (finalCalibrated : ∀ index memory,
      ((((1 : ENNReal)/Fintype.card (ZMod q))^4) + (finalC : ENNReal)*(((((2*4-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^4))) +
      (JointMatrixOpening.error (K := FinalP) (m := ((finalBase index memory).code false).m) (b := 4)
          (queries := ((finalBase index memory).code false).queries) ((finalBase index memory).domain false) (finalRadius index memory false) +
        JointMatrixOpening.error (K := FinalP) (m := ((finalBase index memory).code true).m) (b := 4)
          (queries := ((finalBase index memory).code true).queries) ((finalBase index memory).domain true) (finalRadius index memory true)) ≤ finalEpsilon index)


variable
    (productFirstSmall : (2*4-1)*2+1 ≤ q) (productRoundSmall : (2*4-1)*3+1 ≤ q)
    (productNodes : 2*4 ≤ (2*4-1)*2+1)
    (productBase : Memory → KeySwitchPaddedProduct.Scheme (q := q) (d := finalD) (b := 4) (n := finalC)
      (Input := Input) (Cfg := Cfg) (Response := ProductResponse) (Memory := Memory) (CommitMemory := ProductCommitMemory) (heights := heights))
    [nativeInstance122 : ∀ memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((productBase memory).code factor).front) 4)]

    [nativeInstance124 : ∀ memory factor, NeZero ((productBase memory).code factor).m]
    [nativeInstance125 : ∀ memory factor, SampleableType ((Fin (2^((productBase memory).code factor).front) × Fin 4) → ProductP)]
    (productBasis : Module.Basis (Fin 4) (ZMod q) ProductP)
    (productEnough : ∀ memory factor, ((productBase memory).code factor).m ≤ Fintype.card (Fin (2^heights ((productBase memory).tag factor))))
    (productCapacity : ∀ memory factor, 2^((productBase memory).code factor).suffix ≤ ((productBase memory).code factor).m*4)
    (productRadius : Memory → PBSHadamard.Factor finalD → ℕ) (productEpsilon : ENNReal)
    (productSmall : ∀ memory factor, (productRadius memory factor : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := ProductP) ((productBase memory).domain factor))
        ((productBase memory).code factor).m : Set (Fin (2^heights ((productBase memory).tag factor)) → ProductP)) : ℚ≥0)/3)
    (productCalibrated : ∀ memory,
      (((finalC : ENNReal)/Fintype.card (ZMod q))^4 + ((((((2*4-1)*2+1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^4)) +
        (finalC : ENNReal)*((((((2*4-1)*3 : ℕ) : ENNReal)/Fintype.card (ZMod q))^4))) +
      ((PBSHadamard.factors finalD).map (fun factor => JointMatrixOpening.error (K := ProductP) (m := ((productBase memory).code factor).m)
        (b := 4) (queries := ((productBase memory).code factor).queries) ((productBase memory).domain factor) (productRadius memory factor))).sum ≤ productEpsilon)


variable
    (reconstructionBase : Memory → PaddedLinear.Scheme (ZMod q) Input Digest Cfg ReconstructionResponse Memory ReconstructionCommitMemory heights (2*finalD+2) 4 (1+finalC))
    [nativeInstance126 : ∀ memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((reconstructionBase memory).code factor).front) 4)]

    [nativeInstance128 : ∀ memory factor, NeZero ((reconstructionBase memory).code factor).m]
    [nativeInstance129 : ∀ memory factor, SampleableType ((Fin (2^((reconstructionBase memory).code factor).front) × Fin 4) → ReconstructionP)]
    (reconstructionBasis : Module.Basis (Fin 4) (ZMod q) ReconstructionP)
    (reconstructionEnough : ∀ memory factor, ((reconstructionBase memory).code factor).m ≤ Fintype.card (Fin (2^heights ((reconstructionBase memory).tag factor))))
    (reconstructionCapacity : ∀ memory factor, 2^((reconstructionBase memory).code factor).suffix ≤ ((reconstructionBase memory).code factor).m*4)
    (reconstructionRadius : Memory → Fin (2*finalD+2) → ℕ) (reconstructionEpsilon : ENNReal)
    (reconstructionSmall : ∀ memory factor, (reconstructionRadius memory factor : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := ReconstructionP) ((reconstructionBase memory).domain factor))
        ((reconstructionBase memory).code factor).m : Set (Fin (2^heights ((reconstructionBase memory).tag factor)) → ReconstructionP)) : ℚ≥0)/3)
    (reconstructionCalibrated : ∀ memory,
      ((1+finalC : ℕ) : ENNReal)*(((((2*4-1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^4)) +
      ((AuthenticatedLinear.factors (2*finalD+2)).map (fun factor => JointMatrixOpening.error (K := ReconstructionP) (m := ((reconstructionBase memory).code factor).m)
        (b := 4) (queries := ((reconstructionBase memory).code factor).queries) ((reconstructionBase memory).domain factor) (reconstructionRadius memory factor))).sum ≤ reconstructionEpsilon)


variable
    (restricted : ∀ controlRoots : Fin (2*d) → Digest, CheckpointRecordScope.Scoped
      (fun tag => RecordedSourceCoherence.Shape Cfg height tag = Skeleton.perfect (heights tag))
      (PackedPBSFirstReconstruction.program length psi primitive (HonestControlKeySetup.withKeys family controlRoots) inputs base
        (AuthenticatedZeroCheck.nativeScheme q 2 firstSmall roundSmall hadNodes hs) nodesEnough radix linearBase))
    [nativeInstance130 : ∀ root : PaddedMixedWidthLookupOpeningFamily.Root (2*finalD+1) (∑ i, compareRepetitions i), NeZero (compareSymbolWidth root)]
    [nativeInstance131 : ∀ root, NeZero (PaddedMixedWidthLookupOpeningFamily.layout compareG root).m]
    [nativeInstance132 : ∀ root, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^(PaddedMixedWidthLookupOpeningFamily.layout compareG root).front) (PaddedMixedWidthLookupOpeningFamily.packedWidth (3+1) (3+compareHelperPadding) root))]

    [nativeInstance134 : ∀ root, SampleableType ((Fin (2^(PaddedMixedWidthLookupOpeningFamily.layout compareG root).front) × Fin (PaddedMixedWidthLookupOpeningFamily.packedWidth (3+1) (3+compareHelperPadding) root)) → ZMod q)]

variable
    (compareTags : ∀ memory source, (reconstructionBase memory).tag (PackedPBSComparisonReferences.linearSlot source) = compareTag (.inl source))
    (compareConfig : Memory → RectangularRequestLookup.Parameters (ZMod q) CompareK CompareMessage Memory Cfg Input Digest Memory CompareHelperMemory
      3 1 2 (1+finalC) (2*finalD+1) finalD (fun _ => 3) (fun _ => (2^bits)*2) compareRepetitions compareMode)
    (compareP : ℕ) [nativeInstance135 : CharP CompareK compareP] (compareSmall : 2*1 ≤ compareP)
    (compareDomain : ∀ root, Fin (2^heights (compareTag root)) ↪ (ZMod q))
    (compareEnough : ∀ root, compareG.m root ≤ Fintype.card (Fin (2^heights (compareTag root))))
    (compareCapacity : ∀ root, 2^compareG.suffix root ≤ compareG.m root * compareSymbolWidth root)
    (compareRadius : PaddedMixedWidthLookupOpeningFamily.Root (2*finalD+1) (∑ i, compareRepetitions i) → ℕ)
    (compareFallback : PaddedMixedWidthLookupOpeningFamily.Packet (ZMod q) CompareK (3+1) (2*finalD+1) (2+(1+finalC)) (∑ i, compareRepetitions i))
    (compareBehavior : Memory → RectangularStagedSharedLookup.Emission (2*finalD+1) (∑ i, compareRepetitions i) Digest Memory
        (RequestLookupPairMiddle.Memory CompareK CompareHelperMemory compareRepetitions) →
      RectangularSharedLookupPCS.Selection (ZMod q) CompareK Memory (3+1) (2*finalD+1) (∑ i, compareRepetitions i) (2+(1+finalC)) →
      (root : PaddedMixedWidthLookupOpeningFamily.Root (2*finalD+1) (∑ i, compareRepetitions i)) →
      RectangularVariableWidthOpening.Protocol (ZMod q) Input Digest Cfg CompareResponse Memory (PaddedMixedWidthLookupOpeningFamily.packedWidth (3+1) (3+compareHelperPadding)) compareSymbolWidth heights compareTag (PaddedMixedWidthLookupOpeningFamily.layout compareG) root)
    (comparePairEnough : ∀ index, (fun _ => (2^bits)*2) index+1 < Fintype.card CompareK)
    (compareLookupSmall : ∀ memory index, (compareConfig memory).active index < compareP)
    (compareBuild : Memory → RectangularStagedSharedLookup.SourceEmission (2*finalD+1) Digest Memory →
      RequestLookupPairs.Vector CompareK compareRepetitions → OracleComp (SharedSequence.Shared Cfg Input Digest)
        (RectangularStagedSharedLookup.HelperEmission (∑ i, compareRepetitions i) Digest CompareHelperMemory))
    (compareDistanceLarge : ∀ root, compareRadius root < Fintype.card (ZMod q))
    (compareDistance : ∀ root, 3*compareRadius root <
      Code.minDist (BlockCode.code (compareDomain root) (compareG.m root) (compareSymbolWidth root) :
        Set (Fin (2^heights (compareTag root)) → Fin (compareSymbolWidth root) → ZMod q)))

variable
  (setupParameters : Fin finalD → RecordedPaddedSource.Parameters (ZMod q) Cfg heights 4)
  (controlParameters : Fin (2*d) → RecordedPaddedSource.Parameters (ZMod q) Cfg heights (2^lanes))
  (controls : HonestControlKeyTable.Controls (q := q) (cells := cells) (lanes := lanes) (rows := rows) (levels := d))

variable (compareSourceSymbols : ∀ source, compareSymbolWidth (.inl source) = 4)

variable
    (setupGeometry : ∀ memory level, setupParameters level =
      ExecutedHonestProductKey.parameters (productBase memory) (productCapacity memory) (productRadius memory) level)
    (honestDegree : ∀ level, (setupParameters level).degree ≤ 2^heights (setupParameters level).tag)
    (honestMargin : ∀ level, 2*(setupParameters level).radius <
      Code.minDist (BlockCode.code (setupParameters level).domain (setupParameters level).degree 4 :
        Set (Fin (2^heights (setupParameters level).tag) → Fin 4 → ZMod q)))
    (honestFits : ∀ level, finalC+1 ≤ (setupParameters level).front+(setupParameters level).suffix)
    (coefficientRouting : ∀ (level : Fin finalD) memory reconstructionMemory, PaddedStageSourceInterpretation.nttParameters
      (KeySwitchPaddedNTT.factory finalBase hs.encoding finalFamily finalNodes finalLength psi primitive (Fin.castSucc level) memory)
      (finalCapacity (Fin.castSucc level) memory) (finalRadius (Fin.castSucc level) memory) false =
      PaddedStageSourceInterpretation.linearParameters
        (KeySwitchPaddedReconstruction.stage (reconstructionBase reconstructionMemory) hs.encoding inputReference finalFamily finalNodes (2^bits : ZMod q))
        (reconstructionCapacity reconstructionMemory) (reconstructionRadius reconstructionMemory) (DecompositionLinear.digit level))
    (evaluationRouting : ∀ index memory productMemory, PaddedStageSourceInterpretation.nttParameters
      (KeySwitchPaddedNTT.factory finalBase hs.encoding finalFamily finalNodes finalLength psi primitive index memory)
      (finalCapacity index memory) (finalRadius index memory) true =
      PaddedStageSourceInterpretation.zeroParameters
        (KeySwitchPaddedProduct.stage (productBase productMemory) hs.encoding finalFamily productFirstSmall productRoundSmall productNodes)
        (productCapacity productMemory) (productRadius productMemory) (PackedPBSOriginalReferences.evaluationFactor index))
    (knownRouting : ∀ knownMemory reconstructionMemory, DecodedKnownInput.parameters (c := finalC) (lanes := 2) (inputBase knownMemory)
      heights (inputGeometry knownMemory) inputCapacity inputRadius =
      PaddedStageSourceInterpretation.linearParameters
        (KeySwitchPaddedReconstruction.stage (reconstructionBase reconstructionMemory) hs.encoding inputReference finalFamily finalNodes (2^bits : ZMod q))
        (reconstructionCapacity reconstructionMemory) (reconstructionRadius reconstructionMemory) DecompositionLinear.input)
    (lookupRouting : ∀ memory source, RectangularLookupSourceInterpretation.squareParameters (d := 3) (padding := 1) (g := compareG) (tag := compareTag) (symbolWidth := compareSymbolWidth) compareDomain compareCapacity compareRadius compareSourceSymbols source =
      PaddedStageSourceInterpretation.linearParameters
        (KeySwitchPaddedReconstruction.stage (reconstructionBase memory) hs.encoding inputReference finalFamily finalNodes (2^bits : ZMod q))
        (reconstructionCapacity memory) (reconstructionRadius memory) (PackedPBSComparisonReferences.linearSlot source))
    (slotOrder : ∀ memory, (compareConfig memory).slots = RadixLookupSources.comparisonSlots)
    (publicTables : ∀ memory, (compareConfig memory).tables = fun limb => RadixLookupSources.publicTable q (2^bits)
      (RadixCanonicity.modulusDigit q (2^bits) limb.val))
    (full : ∀ memory limb, (compareConfig memory).active limb = 2^(2+(1+finalC)))
    (radixLarge : 1 < 2^bits) (radixSmall : 2^bits < q) (enough : q-1 < (2^bits)^finalD)

attribute [local irreducible] prEvent MonadAttach.support PackedPBSJointSetupExtraction.witness PackedPBSJointSetupIncrement.witness RetainedCanonicalOutput.Wrong RetainedCanonicalOutput.Risk PackedPBSKeySwitchExtraction.SelectedNTT.known PackedPBSKeySwitchExtraction.SelectedNTT.ntt PackedPBSKeySwitchExtraction.Frame.comparison AcceptedKeySwitchNTT.sourceFamily PaddedPublicZeroCheck.witness
variable {ExtractionResponse ExtractionCommitMemory ExtractionK : Type}
    [Field ExtractionK] [Algebra (ZMod q) ExtractionK] [Fintype ExtractionK] [DecidableEq ExtractionK]
    (extractionLog : finalC+2 = finalC+2) (positive : 0 < dimension)
    (output : NativePublic.Ciphertext q dimension)
    (extractionFirstSmall : (2*(2^2)-1)*2+1 ≤ q)
    (extractionRoundSmall : (2*(2^2)-1)*3+1 ≤ q)
    (extractionNodes : 2*(2^2) ≤ (2*(2^2)-1)*2+1)
    (extractionBase : Memory → KeySwitchPaddedExtraction.Scheme (q := q) (c := finalC) (lanes := 2)
      (Input := Input) (Cfg := Cfg) (Response := ExtractionResponse) (Memory := Memory)
      (CommitMemory := ExtractionCommitMemory) (heights := heights))
    [∀ memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((extractionBase memory).code factor).front) 4)]
    [∀ memory factor, SampleableType (Fin ((extractionBase memory).code factor).queries → Fin (2^heights ((extractionBase memory).tag factor)))]
    [∀ memory factor, NeZero ((extractionBase memory).code factor).m]
    [∀ memory factor, SampleableType ((Fin (2^((extractionBase memory).code factor).front) × Fin 4) → ExtractionK)]
    (extractionBasis : Module.Basis (Fin 4) (ZMod q) ExtractionK)
    (extractionEnough : ∀ memory factor, ((extractionBase memory).code factor).m ≤ Fintype.card (Fin (2^heights ((extractionBase memory).tag factor))))
    (extractionCapacity : ∀ memory factor, 2^((extractionBase memory).code factor).suffix ≤ ((extractionBase memory).code factor).m*4)
    (extractionRadius : Memory → Unit → ℕ)
    (extractionSmall : ∀ memory factor, (extractionRadius memory factor : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := ExtractionK) ((extractionBase memory).domain factor)) ((extractionBase memory).code factor).m :
        Set (Fin (2^heights ((extractionBase memory).tag factor)) → ExtractionK)) : ℚ≥0)/3)
    (shape : dimension ≤ 2^(finalC+2))
variable (associated : PackedPBSJointSetupExtractionAssociation.SourceAssociation (bits := bits) length psi primitive family inputs base (AuthenticatedZeroCheck.nativeScheme q 2 firstSmall roundSmall hadNodes hs) nodesEnough radix linearBase dummy (RectangularPBSComparisonStage.scheme (helperPadding := helperPadding) hs.encoding config p small domain fallback behavior pairEnough build) (RectangularPBSComparisonStage.scheme (helperPadding := secondHelperPadding) hs.encoding secondConfig secondP secondSmall secondDomain secondFallback secondBehavior secondPairEnough secondBuild) secondBase accumulators (PublicAccumulatorLog.factory (q := q) (Input := Input) (Digest := Digest) (Cfg := Cfg) (Response := AccResponse) (Memory := Memory) (CommitMemory := Memory) (front := accFront) (suffix := accSuffix) (m := accM) (queries := accQueries) (height := accHeight) (PublicAccumulatorLog.exponent_eq publicLength) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2)) claimed accBehavior) monoLength evaluations monoBase zeroFirstSmall zeroRoundSmall zeroNodesEnough rotations zeroBase accLength inputReference inputLength inputSmall inputBase finalFamily finalNodes finalLength finalBase productFirstSmall productRoundSmall productNodes productBase reconstructionBase (fun memory => RectangularPBSComparisonStage.scheme (helperPadding := compareHelperPadding) (heights := heights) (AuthenticatedZeroCheck.nativeScheme q 2 firstSmall roundSmall hadNodes hs).encoding (compareConfig memory) compareP compareSmall compareDomain compareFallback (compareBehavior memory) comparePairEnough (compareBuild memory)) extractionLog positive output extractionFirstSmall extractionRoundSmall extractionNodes extractionBase publicKey.switching setupParameters controlParameters controls finalCapacity finalRadius extractionCapacity extractionRadius)

variable [nativePublicDigestFinite : Fintype Digest]

/-- The public output reduction before substituting native final-stage rates. -/
abbrev public_probability_le :=
  (PackedPBSJointSetupPublicOutput.charged_probability_le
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
    (lanes := lanes)
    (cells := cells)
    (rows := rows)
    (rounds := rounds)
    (AccResponse := AccResponse)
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
    (InputResponse := InputResponse)
    (InputCommitMemory := InputCommitMemory)
    (inputFront := inputFront)
    (inputSuffix := inputSuffix)
    (inputM := inputM)
    (inputQueries := inputQueries)
    (inputHeight := inputHeight)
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
    (secondBase := secondBase)
    (accumulators := accumulators)
    (accLength := accLength)
    (traceRounds := traceRounds)
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (claimed := claimed)
    (behavior := accBehavior)
    (monoLength := monoLength)
    (evaluations := evaluations)
    (monoBase := monoBase)
    (firstSmall := zeroFirstSmall)
    (roundSmall := zeroRoundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (zeroBase := zeroBase)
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
    (comparisonBase := (fun memory => RectangularPBSComparisonStage.scheme (helperPadding := compareHelperPadding) (heights := heights) (AuthenticatedZeroCheck.nativeScheme q 2 firstSmall roundSmall hadNodes hs).encoding (compareConfig memory) compareP compareSmall compareDomain compareFallback (compareBehavior memory) comparePairEnough (compareBuild memory)))
    (extractionLog := extractionLog)
    (positive := positive)
    (output := output)
    (extractionFirstSmall := extractionFirstSmall)
    (extractionRoundSmall := extractionRoundSmall)
    (extractionNodes := extractionNodes)
    (extractionBase := extractionBase)
    (setupParameters := setupParameters)
    (controlParameters := controlParameters)
    (controls := controls)
    (brBits := brBits) shape restricted)

/-- Native final-stage rate at the same public-bound accumulator factory. -/
abbrev final_safe_probability_le :=
  (PackedPBSNativeJointOutputBound.safe_output_le (q := q) (finalC := finalC) (bits := bits) (d := d) (b := b) (c := c) (r := r) (k := k) (n := n) (front := front) (suffix := suffix) (m := m) (queries := queries) (height := height) (nativeInstance1 := nativeInstance1) (Input := Input) (Cfg := Cfg) (Response := Response) (Memory := Memory) (CommitMemory := CommitMemory) (nativeInstance2 := nativeInstance2) (nativeInstance3 := nativeInstance3) (nativeInstance4 := nativeInstance4) (nativeInstance5 := nativeInstance5) (nativeInstance6 := nativeInstance6) (nativeInstance7 := nativeInstance7) (nativeInstance8 := nativeInstance8) (nativeInstance9 := nativeInstance9) (nativeInstance10 := nativeInstance10) (P := P) (nativeInstance11 := nativeInstance11) (nativeInstance12 := nativeInstance12) (nativeInstance13 := nativeInstance13) (nativeInstance14 := nativeInstance14) (nativeInstance15 := nativeInstance15) (nativeInstance16 := nativeInstance16) (nativeInstance17 := nativeInstance17) (nativeInstance18 := nativeInstance18) (nativeInstance19 := nativeInstance19) (K := K) (LookupMessage := LookupMessage) (LookupResponse := LookupResponse) (HelperMemory := HelperMemory) (nativeInstance20 := nativeInstance20) (nativeInstance21 := nativeInstance21) (nativeInstance22 := nativeInstance22) (nativeInstance23 := nativeInstance23) (nativeInstance24 := nativeInstance24) (e := e) (padding := padding) (helperPadding := helperPadding) (lookupC := lookupC) (lookupRow := lookupRow) (requests := requests) (widths := widths) (sizes := sizes) (repetitions := repetitions) (mode := mode) (heights := heights) (tag := tag) (g := g) (symbolWidth := symbolWidth) (nativeInstance25 := nativeInstance25) (nativeInstance26 := nativeInstance26) (nativeInstance27 := nativeInstance27) (nativeInstance28 := nativeInstance28) (nativeInstance29 := nativeInstance29) (SecondK := SecondK) (SecondLookupMessage := SecondLookupMessage) (SecondLookupResponse := SecondLookupResponse) (SecondHelperMemory := SecondHelperMemory) (nativeInstance30 := nativeInstance30) (nativeInstance31 := nativeInstance31) (nativeInstance32 := nativeInstance32) (nativeInstance33 := nativeInstance33) (nativeInstance34 := nativeInstance34) (secondE := secondE) (secondPadding := secondPadding) (secondHelperPadding := secondHelperPadding) (secondLookupC := secondLookupC) (secondLookupRow := secondLookupRow) (secondRequests := secondRequests) (secondWidths := secondWidths) (secondSizes := secondSizes) (secondRepetitions := secondRepetitions) (secondMode := secondMode) (secondTag := secondTag) (secondG := secondG) (secondSymbolWidth := secondSymbolWidth) (nativeInstance35 := nativeInstance35) (nativeInstance36 := nativeInstance36) (nativeInstance37 := nativeInstance37) (nativeInstance38 := nativeInstance38) (nativeInstance39 := nativeInstance39) (AccResponse := AccResponse) (AccP := AccP) (accB := (2^lanes)) (accC := cells) (accR := rows) (accFront := accFront) (accSuffix := accSuffix) (accM := accM) (accQueries := accQueries) (accHeight := accHeight) (nativeInstance40 := nativeInstance40) (nativeInstance41 := nativeInstance41) (nativeInstance42 := nativeInstance42) (nativeInstance43 := nativeInstance43) (nativeInstance44 := nativeInstance44) (nativeInstance45 := nativeInstance45) (nativeInstance46 := nativeInstance46) (nativeInstance47 := nativeInstance47) (lanes := lanes) (cells := cells) (rows := rows) (rounds := rounds) (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (monoK := monoK) (monoFront := monoFront) (monoSuffix := monoSuffix) (monoM := monoM) (monoQueries := monoQueries) (monoHeight := monoHeight) (nativeInstance48 := nativeInstance48) (nativeInstance49 := nativeInstance44) (nativeInstance50 := nativeInstance50) (nativeInstance51 := nativeInstance51) (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (zeroFront := zeroFront) (zeroSuffix := zeroSuffix) (zeroM := zeroM) (zeroQueries := zeroQueries) (zeroHeight := zeroHeight) (nativeInstance52 := nativeInstance52) (nativeInstance53 := nativeInstance53) (nativeInstance54 := nativeInstance54) (nativeInstance55 := nativeInstance55) (nativeInstance56 := nativeInstance56) (nativeInstance57 := nativeInstance57) (MonoP := MonoP) (ZeroP := ZeroP) (nativeInstance58 := nativeInstance58) (nativeInstance59 := nativeInstance59) (nativeInstance60 := nativeInstance60) (nativeInstance61 := nativeInstance61) (nativeInstance62 := nativeInstance62) (nativeInstance63 := nativeInstance63) (nativeInstance64 := nativeInstance64) (nativeInstance65 := nativeInstance65) (nativeInstance66 := nativeInstance66) (nativeInstance67 := nativeInstance67) (nativeInstance68 := nativeInstance68) (InputResponse := InputResponse) (InputCommitMemory := InputCommitMemory) (inputFront := inputFront) (inputSuffix := inputSuffix) (inputM := inputM) (inputQueries := inputQueries) (inputHeight := inputHeight) (nativeInstance69 := nativeInstance69) (nativeInstance70 := nativeInstance70) (nativeInstance71 := nativeInstance71) (InputP := InputP) (nativeInstance72 := nativeInstance72) (nativeInstance73 := nativeInstance73) (nativeInstance74 := nativeInstance74) (nativeInstance75 := nativeInstance75) (nativeInstance76 := nativeInstance76) (FinalResponse := FinalResponse) (FinalCommitMemory := FinalCommitMemory) (FinalP := FinalP) (finalD := finalD) (nativeInstance77 := nativeInstance77) (nativeInstance78 := nativeInstance78) (nativeInstance79 := nativeInstance79) (nativeInstance80 := nativeInstance80) (nativeInstance81 := nativeInstance81) (nativeInstance83 := nativeInstance83) (ProductResponse := ProductResponse) (ProductCommitMemory := ProductCommitMemory) (ProductP := ProductP) (nativeInstance84 := nativeInstance84) (nativeInstance85 := nativeInstance85) (nativeInstance86 := nativeInstance86) (nativeInstance87 := nativeInstance87) (nativeInstance88 := nativeInstance88) (nativeInstance89 := nativeInstance89) (nativeInstance90 := nativeInstance90) (nativeInstance91 := nativeInstance91) (ReconstructionResponse := ReconstructionResponse) (ReconstructionCommitMemory := ReconstructionCommitMemory) (ReconstructionP := ReconstructionP) (nativeInstance92 := nativeInstance92) (nativeInstance93 := nativeInstance93) (nativeInstance94 := nativeInstance94) (nativeInstance95 := nativeInstance95) (CompareK := CompareK) (CompareMessage := CompareMessage) (CompareHelperMemory := CompareHelperMemory) (CompareResponse := CompareResponse) (nativeInstance96 := nativeInstance96) (nativeInstance97 := nativeInstance97) (nativeInstance98 := nativeInstance98) (nativeInstance99 := nativeInstance99) (nativeInstance100 := nativeInstance100) (compareHelperPadding := compareHelperPadding) (compareRepetitions := compareRepetitions) (compareMode := compareMode) (compareTag := compareTag) (compareG := compareG) (compareSymbolWidth := compareSymbolWidth) (nativeInstance101 := nativeInstance101) (nativeInstance102 := nativeInstance102) (nativeInstance103 := nativeInstance103) (nativeInstance104 := nativeInstance104) (nativeInstance105 := nativeInstance105) (nativeInstance106 := inferInstance) (nativeInstance107 := nativeInstance107) (nativeInstance108 := nativeInstance108) (nativeInstance109 := nativeInstance109) (nativeInstance110 := nativeInstance110) (length := length) (psi := psi) (primitive := primitive) (family := family) (inputs := inputs) (base := base) (firstSmall := firstSmall) (roundSmall := roundSmall) (hadNodes := hadNodes) (hs := hs) (nodesEnough := nodesEnough) (radix := radix) (linearBase := linearBase) (nativeBasis := nativeBasis) (dummy := dummy) (nativeEnough := nativeEnough) (nativeCapacity := nativeCapacity) (nativeRadius := nativeRadius) (nttEpsilon := nttEpsilon) (linearEpsilon := linearEpsilon) (nttEncoding := nttEncoding) (linearEncoding := linearEncoding) (hadSmall := hadSmall) (nttSmall := nttSmall) (linearSmall := linearSmall) (nttCalibrated := nttCalibrated) (linearCalibrated := linearCalibrated) (nativeInstance111 := nativeInstance111) (nativeInstance112 := nativeInstance112) (config := config) (p := p) (nativeInstance113 := nativeInstance113) (small := small) (domain := domain) (lookupEnough := lookupEnough) (lookupCapacity := lookupCapacity) (lookupRadius := lookupRadius) (fallback := fallback) (behavior := behavior) (pairEnough := pairEnough) (lookupSmall := lookupSmall) (build := build) (distanceLarge := distanceLarge) (distance := distance) (nativeInstance114 := nativeInstance114) (nativeInstance115 := nativeInstance115) (secondConfig := secondConfig) (secondP := secondP) (nativeInstance116 := nativeInstance116) (secondSmall := secondSmall) (secondDomain := secondDomain) (secondLookupEnough := secondLookupEnough) (secondLookupCapacity := secondLookupCapacity) (secondLookupRadius := secondLookupRadius) (secondFallback := secondFallback) (secondBehavior := secondBehavior) (secondPairEnough := secondPairEnough) (secondLookupSmall := secondLookupSmall) (secondBuild := secondBuild) (secondDistanceLarge := secondDistanceLarge) (secondDistance := secondDistance) (secondBase := secondBase) (secondLinearEpsilon := secondLinearEpsilon) (secondGeometry := secondGeometry) (secondLinearSmall := secondLinearSmall) (secondLinearCalibrated := secondLinearCalibrated) (accumulators := accumulators) (factory := (PublicAccumulatorLog.factory (q := q) (Input := Input) (Digest := Digest) (Cfg := Cfg) (Response := AccResponse) (Memory := Memory) (CommitMemory := Memory) (front := accFront) (suffix := accSuffix) (m := accM) (queries := accQueries) (height := accHeight) (PublicAccumulatorLog.exponent_eq publicLength) traceRounds (NativePBS.initial (NativePublic.frontend (n := 2^(finalC+2)) stride publicInput.1 publicInput.2)) claimed accBehavior)) (accBasis := accBasis) (accEnough := accEnough) (accCapacity := accCapacity) (accRadius := accRadius) (accEpsilon := accEpsilon) (accGeometry := accGeometry) (accSmall := accSmall) (accCalibrated := accCalibrated) (monoLength := monoLength) (evaluations := evaluations) (monoBase := monoBase) (zeroFirstSmall := zeroFirstSmall) (zeroRoundSmall := zeroRoundSmall) (zeroNodesEnough := zeroNodesEnough) (rotations := rotations) (zeroBase := zeroBase) (monoBasis := monoBasis) (monoEnough := monoEnough) (monoCapacity := monoCapacity) (monoRadius := monoRadius) (monoEpsilon := monoEpsilon) (monoGeometry := monoGeometry) (monoSmall := monoSmall) (monoCalibrated := monoCalibrated) (zeroBasis := zeroBasis) (zeroEnough := zeroEnough) (zeroCapacity := zeroCapacity) (zeroRadius := zeroRadius) (zeroEpsilon := zeroEpsilon) (zeroGeometry := zeroGeometry) (zeroSmall := zeroSmall) (zeroCalibrated := zeroCalibrated) (accLength := accLength) (inputReference := inputReference) (inputLength := inputLength) (inputSmall := inputSmall) (inputBase := inputBase) (inputBasis := inputBasis) (inputEnough := inputEnough) (inputCapacity := inputCapacity) (inputRadius := inputRadius) (inputEpsilon := inputEpsilon) (inputGeometry := inputGeometry) (inputSmallDistance := inputSmallDistance) (inputCalibrated := inputCalibrated) (finalFamily := finalFamily) (finalNodes := finalNodes) (finalLength := finalLength) (finalBase := finalBase) (nativeInstance117 := nativeInstance117) (nativeInstance120 := nativeInstance120) (nativeInstance121 := nativeInstance121) (finalBasis := finalBasis) (finalEnough := finalEnough) (finalCapacity := finalCapacity) (finalRadius := finalRadius) (finalEpsilon := finalEpsilon) (finalSmall := finalSmall) (finalCalibrated := finalCalibrated) (productFirstSmall := productFirstSmall) (productRoundSmall := productRoundSmall) (productNodes := productNodes) (productBase := productBase) (nativeInstance122 := nativeInstance122) (nativeInstance124 := nativeInstance124) (nativeInstance125 := nativeInstance125) (productBasis := productBasis) (productEnough := productEnough) (productCapacity := productCapacity) (productRadius := productRadius) (productEpsilon := productEpsilon) (productSmall := productSmall) (productCalibrated := productCalibrated) (reconstructionBase := reconstructionBase) (nativeInstance126 := nativeInstance126) (nativeInstance128 := nativeInstance128) (nativeInstance129 := nativeInstance129) (reconstructionBasis := reconstructionBasis) (reconstructionEnough := reconstructionEnough) (reconstructionCapacity := reconstructionCapacity) (reconstructionRadius := reconstructionRadius) (reconstructionEpsilon := reconstructionEpsilon) (reconstructionSmall := reconstructionSmall) (reconstructionCalibrated := reconstructionCalibrated) (restricted := restricted) (nativeInstance130 := nativeInstance130) (nativeInstance131 := nativeInstance131) (nativeInstance132 := nativeInstance132) (nativeInstance134 := nativeInstance134) (compareTags := compareTags) (compareConfig := compareConfig) (compareP := compareP) (nativeInstance135 := nativeInstance135) (compareSmall := compareSmall) (compareDomain := compareDomain) (compareEnough := compareEnough) (compareCapacity := compareCapacity) (compareRadius := compareRadius) (compareFallback := compareFallback) (compareBehavior := compareBehavior) (comparePairEnough := comparePairEnough) (compareLookupSmall := compareLookupSmall) (compareBuild := compareBuild) (compareDistanceLarge := compareDistanceLarge) (compareDistance := compareDistance) (original := publicKey.switching) (setupParameters := setupParameters) (controlParameters := controlParameters) (controls := controls) (compareSourceSymbols := compareSourceSymbols) (setupGeometry := setupGeometry) (honestDegree := honestDegree) (honestMargin := honestMargin) (honestFits := honestFits) (coefficientRouting := coefficientRouting) (evaluationRouting := evaluationRouting) (knownRouting := knownRouting) (lookupRouting := lookupRouting) (slotOrder := slotOrder) (publicTables := publicTables) (full := full) (radixLarge := radixLarge) (radixSmall := radixSmall) (enough := enough)  (extractionLog := extractionLog) (positive := positive) (output := output) (extractionFirstSmall := extractionFirstSmall) (extractionRoundSmall := extractionRoundSmall) (extractionNodes := extractionNodes) (extractionBase := extractionBase) (extractionBasis := extractionBasis) (extractionEnough := extractionEnough) (extractionCapacity := extractionCapacity) (extractionRadius := extractionRadius) (extractionSmall := extractionSmall) (shape := shape) (associated := associated))

/-- The final-stage probability has been replaced by its derived native rate. -/
abbrev charged_output_le :=
  (public_probability_le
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
    (helperPadding := helperPadding)
    (heights := heights)
    (secondHelperPadding := secondHelperPadding)
    (lanes := lanes)
    (cells := cells)
    (rows := rows)
    (rounds := rounds)
    (AccResponse := AccResponse)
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
    (InputResponse := InputResponse)
    (InputCommitMemory := InputCommitMemory)
    (inputFront := inputFront)
    (inputSuffix := inputSuffix)
    (inputM := inputM)
    (inputQueries := inputQueries)
    (inputHeight := inputHeight)
    (FinalResponse := FinalResponse)
    (FinalCommitMemory := FinalCommitMemory)
    (finalD := finalD)
    (ProductResponse := ProductResponse)
    (ProductCommitMemory := ProductCommitMemory)
    (ReconstructionResponse := ReconstructionResponse)
    (ReconstructionCommitMemory := ReconstructionCommitMemory)
    (compareHelperPadding := compareHelperPadding)
    (compareRepetitions := compareRepetitions)
    (brBits := brBits)
    (stride := stride)
    (publicKey := publicKey)
    (publicInput := publicInput)
    (claimed := claimed)
    (traceRounds := traceRounds)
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
    (dummy := dummy)
    (config := config)
    (p := p)
    (small := small)
    (domain := domain)
    (fallback := fallback)
    (behavior := behavior)
    (pairEnough := pairEnough)
    (build := build)
    (secondConfig := secondConfig)
    (secondP := secondP)
    (secondSmall := secondSmall)
    (secondDomain := secondDomain)
    (secondFallback := secondFallback)
    (secondBehavior := secondBehavior)
    (secondPairEnough := secondPairEnough)
    (secondBuild := secondBuild)
    (secondBase := secondBase)
    (accumulators := accumulators)
    (monoLength := monoLength)
    (evaluations := evaluations)
    (monoBase := monoBase)
    (zeroFirstSmall := zeroFirstSmall)
    (zeroRoundSmall := zeroRoundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (zeroBase := zeroBase)
    (accLength := accLength)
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
    (restricted := restricted)
    (compareConfig := compareConfig)
    (compareP := compareP)
    (compareSmall := compareSmall)
    (compareDomain := compareDomain)
    (compareFallback := compareFallback)
    (compareBehavior := compareBehavior)
    (comparePairEnough := comparePairEnough)
    (compareBuild := compareBuild)
    (setupParameters := setupParameters)
    (controlParameters := controlParameters)
    (controls := controls)
    (ExtractionResponse := ExtractionResponse)
    (ExtractionCommitMemory := ExtractionCommitMemory)
    (extractionLog := extractionLog)
    (positive := positive)
    (output := output)
    (extractionFirstSmall := extractionFirstSmall)
    (extractionRoundSmall := extractionRoundSmall)
    (extractionNodes := extractionNodes)
    (extractionBase := extractionBase)
    (shape := shape)).trans
    (add_le_add le_rfl (add_le_add le_rfl
      (final_safe_probability_le
    (publicKey := publicKey)
    (publicInput := publicInput)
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
    (nativeInstance1 := nativeInstance1)
    (Input := Input)
    (Cfg := Cfg)
    (Response := Response)
    (Memory := Memory)
    (CommitMemory := CommitMemory)
    (nativeInstance2 := nativeInstance2)
    (nativeInstance3 := nativeInstance3)
    (nativeInstance4 := nativeInstance4)
    (nativeInstance5 := nativeInstance5)
    (nativeInstance6 := nativeInstance6)
    (nativeInstance7 := nativeInstance7)
    (nativeInstance8 := nativeInstance8)
    (nativeInstance9 := nativeInstance9)
    (nativeInstance10 := nativeInstance10)
    (P := P)
    (nativeInstance11 := nativeInstance11)
    (nativeInstance12 := nativeInstance12)
    (nativeInstance13 := nativeInstance13)
    (nativeInstance14 := nativeInstance14)
    (nativeInstance15 := nativeInstance15)
    (nativeInstance16 := nativeInstance16)
    (nativeInstance17 := nativeInstance17)
    (nativeInstance18 := nativeInstance18)
    (nativeInstance19 := nativeInstance19)
    (K := K)
    (LookupMessage := LookupMessage)
    (LookupResponse := LookupResponse)
    (HelperMemory := HelperMemory)
    (nativeInstance20 := nativeInstance20)
    (nativeInstance21 := nativeInstance21)
    (nativeInstance22 := nativeInstance22)
    (nativeInstance23 := nativeInstance23)
    (nativeInstance24 := nativeInstance24)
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
    (nativeInstance25 := nativeInstance25)
    (nativeInstance26 := nativeInstance26)
    (nativeInstance27 := nativeInstance27)
    (nativeInstance28 := nativeInstance28)
    (nativeInstance29 := nativeInstance29)
    (SecondK := SecondK)
    (SecondLookupMessage := SecondLookupMessage)
    (SecondLookupResponse := SecondLookupResponse)
    (SecondHelperMemory := SecondHelperMemory)
    (nativeInstance30 := nativeInstance30)
    (nativeInstance31 := nativeInstance31)
    (nativeInstance32 := nativeInstance32)
    (nativeInstance33 := nativeInstance33)
    (nativeInstance34 := nativeInstance34)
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
    (nativeInstance35 := nativeInstance35)
    (nativeInstance36 := nativeInstance36)
    (nativeInstance37 := nativeInstance37)
    (nativeInstance38 := nativeInstance38)
    (nativeInstance39 := nativeInstance39)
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
    (nativeInstance40 := nativeInstance40)
    (nativeInstance41 := nativeInstance41)
    (nativeInstance42 := nativeInstance42)
    (nativeInstance43 := nativeInstance43)
    (nativeInstance44 := nativeInstance44)
    (nativeInstance45 := nativeInstance45)
    (nativeInstance46 := nativeInstance46)
    (nativeInstance47 := nativeInstance47)
    (MonoResponse := MonoResponse)
    (MonoCommitMemory := MonoCommitMemory)
    (monoK := monoK)
    (monoFront := monoFront)
    (monoSuffix := monoSuffix)
    (monoM := monoM)
    (monoQueries := monoQueries)
    (monoHeight := monoHeight)
    (nativeInstance48 := nativeInstance48)
    (nativeInstance50 := nativeInstance50)
    (nativeInstance51 := nativeInstance51)
    (ZeroResponse := ZeroResponse)
    (ZeroCommitMemory := ZeroCommitMemory)
    (zeroFront := zeroFront)
    (zeroSuffix := zeroSuffix)
    (zeroM := zeroM)
    (zeroQueries := zeroQueries)
    (zeroHeight := zeroHeight)
    (nativeInstance52 := nativeInstance52)
    (nativeInstance53 := nativeInstance53)
    (nativeInstance54 := nativeInstance54)
    (nativeInstance55 := nativeInstance55)
    (nativeInstance56 := nativeInstance56)
    (nativeInstance57 := nativeInstance57)
    (MonoP := MonoP)
    (ZeroP := ZeroP)
    (nativeInstance58 := nativeInstance58)
    (nativeInstance59 := nativeInstance59)
    (nativeInstance60 := nativeInstance60)
    (nativeInstance61 := nativeInstance61)
    (nativeInstance62 := nativeInstance62)
    (nativeInstance63 := nativeInstance63)
    (nativeInstance64 := nativeInstance64)
    (nativeInstance65 := nativeInstance65)
    (nativeInstance66 := nativeInstance66)
    (nativeInstance67 := nativeInstance67)
    (nativeInstance68 := nativeInstance68)
    (InputResponse := InputResponse)
    (InputCommitMemory := InputCommitMemory)
    (inputFront := inputFront)
    (inputSuffix := inputSuffix)
    (inputM := inputM)
    (inputQueries := inputQueries)
    (inputHeight := inputHeight)
    (nativeInstance69 := nativeInstance69)
    (nativeInstance70 := nativeInstance70)
    (nativeInstance71 := nativeInstance71)
    (InputP := InputP)
    (nativeInstance72 := nativeInstance72)
    (nativeInstance73 := nativeInstance73)
    (nativeInstance74 := nativeInstance74)
    (nativeInstance75 := nativeInstance75)
    (nativeInstance76 := nativeInstance76)
    (FinalResponse := FinalResponse)
    (FinalCommitMemory := FinalCommitMemory)
    (FinalP := FinalP)
    (finalD := finalD)
    (nativeInstance77 := nativeInstance77)
    (nativeInstance78 := nativeInstance78)
    (nativeInstance79 := nativeInstance79)
    (nativeInstance80 := nativeInstance80)
    (nativeInstance81 := nativeInstance81)
    (nativeInstance83 := nativeInstance83)
    (ProductResponse := ProductResponse)
    (ProductCommitMemory := ProductCommitMemory)
    (ProductP := ProductP)
    (nativeInstance84 := nativeInstance84)
    (nativeInstance85 := nativeInstance85)
    (nativeInstance86 := nativeInstance86)
    (nativeInstance87 := nativeInstance87)
    (nativeInstance88 := nativeInstance88)
    (nativeInstance89 := nativeInstance89)
    (nativeInstance90 := nativeInstance90)
    (nativeInstance91 := nativeInstance91)
    (ReconstructionResponse := ReconstructionResponse)
    (ReconstructionCommitMemory := ReconstructionCommitMemory)
    (ReconstructionP := ReconstructionP)
    (nativeInstance92 := nativeInstance92)
    (nativeInstance93 := nativeInstance93)
    (nativeInstance94 := nativeInstance94)
    (nativeInstance95 := nativeInstance95)
    (CompareK := CompareK)
    (CompareMessage := CompareMessage)
    (CompareHelperMemory := CompareHelperMemory)
    (CompareResponse := CompareResponse)
    (nativeInstance96 := nativeInstance96)
    (nativeInstance97 := nativeInstance97)
    (nativeInstance98 := nativeInstance98)
    (nativeInstance99 := nativeInstance99)
    (nativeInstance100 := nativeInstance100)
    (compareHelperPadding := compareHelperPadding)
    (compareRepetitions := compareRepetitions)
    (compareMode := compareMode)
    (compareTag := compareTag)
    (compareG := compareG)
    (compareSymbolWidth := compareSymbolWidth)
    (nativeInstance101 := nativeInstance101)
    (nativeInstance102 := nativeInstance102)
    (stride := stride)
    (claimed := claimed)
    (traceRounds := traceRounds)
    (publicLength := publicLength)
    (accBehavior := accBehavior)
    (nativeInstance103 := nativeInstance103)
    (nativeInstance104 := nativeInstance104)
    (nativeInstance105 := nativeInstance105)
    (nativeInstance107 := nativeInstance107)
    (nativeInstance108 := nativeInstance108)
    (nativeInstance109 := nativeInstance109)
    (nativeInstance110 := nativeInstance110)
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
    (nativeInstance111 := nativeInstance111)
    (nativeInstance112 := nativeInstance112)
    (config := config)
    (p := p)
    (nativeInstance113 := nativeInstance113)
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
    (nativeInstance114 := nativeInstance114)
    (nativeInstance115 := nativeInstance115)
    (secondConfig := secondConfig)
    (secondP := secondP)
    (nativeInstance116 := nativeInstance116)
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
    (inputBase := inputBase)
    (inputBasis := inputBasis)
    (inputEnough := inputEnough)
    (inputCapacity := inputCapacity)
    (inputRadius := inputRadius)
    (inputEpsilon := inputEpsilon)
    (inputGeometry := inputGeometry)
    (inputSmallDistance := inputSmallDistance)
    (inputCalibrated := inputCalibrated)
    (finalFamily := finalFamily)
    (finalNodes := finalNodes)
    (finalLength := finalLength)
    (finalBase := finalBase)
    (nativeInstance117 := nativeInstance117)
    (nativeInstance120 := nativeInstance120)
    (nativeInstance121 := nativeInstance121)
    (finalBasis := finalBasis)
    (finalEnough := finalEnough)
    (finalCapacity := finalCapacity)
    (finalRadius := finalRadius)
    (finalEpsilon := finalEpsilon)
    (finalSmall := finalSmall)
    (finalCalibrated := finalCalibrated)
    (productFirstSmall := productFirstSmall)
    (productRoundSmall := productRoundSmall)
    (productNodes := productNodes)
    (productBase := productBase)
    (nativeInstance122 := nativeInstance122)
    (nativeInstance124 := nativeInstance124)
    (nativeInstance125 := nativeInstance125)
    (productBasis := productBasis)
    (productEnough := productEnough)
    (productCapacity := productCapacity)
    (productRadius := productRadius)
    (productEpsilon := productEpsilon)
    (productSmall := productSmall)
    (productCalibrated := productCalibrated)
    (reconstructionBase := reconstructionBase)
    (nativeInstance126 := nativeInstance126)
    (nativeInstance128 := nativeInstance128)
    (nativeInstance129 := nativeInstance129)
    (reconstructionBasis := reconstructionBasis)
    (reconstructionEnough := reconstructionEnough)
    (reconstructionCapacity := reconstructionCapacity)
    (reconstructionRadius := reconstructionRadius)
    (reconstructionEpsilon := reconstructionEpsilon)
    (reconstructionSmall := reconstructionSmall)
    (reconstructionCalibrated := reconstructionCalibrated)
    (restricted := restricted)
    (nativeInstance130 := nativeInstance130)
    (nativeInstance131 := nativeInstance131)
    (nativeInstance132 := nativeInstance132)
    (nativeInstance134 := nativeInstance134)
    (compareTags := compareTags)
    (compareConfig := compareConfig)
    (compareP := compareP)
    (nativeInstance135 := nativeInstance135)
    (compareSmall := compareSmall)
    (compareDomain := compareDomain)
    (compareEnough := compareEnough)
    (compareCapacity := compareCapacity)
    (compareRadius := compareRadius)
    (compareFallback := compareFallback)
    (compareBehavior := compareBehavior)
    (comparePairEnough := comparePairEnough)
    (compareLookupSmall := compareLookupSmall)
    (compareBuild := compareBuild)
    (compareDistanceLarge := compareDistanceLarge)
    (compareDistance := compareDistance)
    (setupParameters := setupParameters)
    (controlParameters := controlParameters)
    (controls := controls)
    (compareSourceSymbols := compareSourceSymbols)
    (setupGeometry := setupGeometry)
    (honestDegree := honestDegree)
    (honestMargin := honestMargin)
    (honestFits := honestFits)
    (coefficientRouting := coefficientRouting)
    (evaluationRouting := evaluationRouting)
    (knownRouting := knownRouting)
    (lookupRouting := lookupRouting)
    (slotOrder := slotOrder)
    (publicTables := publicTables)
    (full := full)
    (radixLarge := radixLarge)
    (radixSmall := radixSmall)
    (enough := enough)
    (extractionLog := extractionLog)
    (positive := positive)
    (output := output)
    (extractionFirstSmall := extractionFirstSmall)
    (extractionRoundSmall := extractionRoundSmall)
    (extractionNodes := extractionNodes)
    (extractionBase := extractionBase)
    (extractionBasis := extractionBasis)
    (extractionEnough := extractionEnough)
    (extractionCapacity := extractionCapacity)
    (extractionRadius := extractionRadius)
    (extractionSmall := extractionSmall)
    (shape := shape)
    (associated := associated))))

end Native
end
end FormalProof4FHE.HasteBoots.PackedPBSNativePublicOutputBound
