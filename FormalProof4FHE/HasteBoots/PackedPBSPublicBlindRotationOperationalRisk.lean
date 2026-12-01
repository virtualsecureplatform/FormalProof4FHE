module
public import FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationAtLog
public import FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskTransport
public import FormalProof4FHE.HasteBoots.PackedPBSMonomialAccumulatorFrame
public import FormalProof4FHE.HasteBoots.PackedPBSAccumulatorRotationCoverage
public import FormalProof4FHE.HasteBoots.PackedPBSDecompositionAccumulatorInputs
public import FormalProof4FHE.HasteBoots.PackedPBSAccumulatorMonomialSources
public import FormalProof4FHE.HasteBoots.PackedPBSMonomialProduct
public import FormalProof4FHE.HasteBoots.MonomialSourceAssociation
public import FormalProof4FHE.HasteBoots.PackedPBSMonomialBlindRotationCoverage
public import FormalProof4FHE.HasteBoots.PackedPBSMonomialQueryHistory
public import FormalProof4FHE.HasteBoots.PublicAccumulatorContext
public import FormalProof4FHE.HasteBoots.HonestSetupContinuation
public import FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotation
public import FormalProof4FHE.HasteBoots.PublicBlindRotationLog
public import FormalProof4FHE.HasteBoots.HonestJointKeySetup
@[expose] public section

/-! Public blind-rotation coverage by the exact native arithmetic event.
The original public endpoint, both actual honest setups and the complete
authentication exception are retained across the logical ring equality. -/
namespace FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationOperationalRisk
open OracleSpec OracleComp
open NativeRootMessage (Digest)
open PackedPBSPublicBlindRotationAtLog
open scoped BigOperators
open PaddedMixedWidthLookupOpeningFamily MixedWidthSharedLookupPCSAlgebra
noncomputable section
attribute [local irreducible] MonadAttach.support
variable {q cells lanes rows log d c r k n front suffix m queries height : ℕ} [Fact q.Prime]
  {Input Cfg Response Memory CommitMemory FirstMessage Message : Type}
  [DecidableEq Input] [DecidableEq Digest] [SampleableType Digest]
  [SampleableType (Fin k → Fin r → ZMod q)] [SampleableType (Fin (2^lanes) → ZMod q)]
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^front) (2^lanes))]
  [SampleableType (Fin queries → Fin (2^height))]
  [SampleableType (PackedZeroReduction.Points (ZMod q) n (2^lanes))] [SampleableType (Fin (2^lanes) → Fin (2^lanes) → ZMod q)]

variable (sameLog : cells+lanes = log) (length : 2^c*(2^lanes) = 2^log) (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^(log+1)))
  (family : PackedPBSOriginalReferences.Family (2*d)) (inputs : PackedPBSDecompositionReferences.Inputs)
  (base : Fin (2*d+1) → Memory → AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2^lanes) c r k front suffix m queries height)
  (hs : AuthenticatedZeroCheck.Scheme (ZMod q) (PBSHadamard.Factor (2*d)) (PBSHadamard.Term (2*d))
    FirstMessage Message Input Digest Cfg Response Memory CommitMemory (2^lanes) n front suffix m queries height)
  (nodesEnough : 2*(2^lanes) ≤ q) (radix : ℕ)
  (linearBase : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2*d+2) (2^lanes) front suffix m queries height)

variable {FirstRetained Selection FirstRoot Data : Type} {firstRepetitions : Fin d → ℕ}

variable {SecondRetained SecondSelection SecondRoot SecondData : Type} {secondRepetitions : Fin d → ℕ}

variable {AccResponse : Type} {accFront accSuffix accM accQueries accHeight : ℕ}

  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^accFront) (2^lanes))]
  [SampleableType (Fin accQueries → Fin (2^accHeight))]

variable {MonoResponse MonoCommitMemory : Type} {monoK monoFront monoSuffix monoM monoQueries monoHeight : ℕ}
  [SampleableType (Fin monoK → Fin (rows+1) → ZMod q)]
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^monoFront) (2^lanes))]
  [SampleableType (Fin monoQueries → Fin (2^monoHeight))]


variable (dummy : Digest)
  (first : PackedPBSComparisonStage.Scheme Cfg Input Memory ((Fin (∑ i, firstRepetitions i) → Digest) × FirstRetained)
    (Selection × ShortCircuitSequence.Outcome FirstRoot Data Memory) d)
  (second : PackedPBSComparisonStage.Scheme Cfg Input Memory ((Fin (∑ i, secondRepetitions i) → Digest) × SecondRetained)
    (SecondSelection × ShortCircuitSequence.Outcome SecondRoot SecondData Memory) d)
  (secondBase : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2*d+2) (2^lanes) front suffix m queries height)
  (accumulators : Fin 4 → NativeGoldParameterStore.Reference)
  (traceRounds : PackedAccumulatorTrace.Rounds rows)
  (publicInitial claimed : NativeBlindRotation.Cipher q (2^log))
  (behavior : Memory → AmbientAccumulator.Scheme (ZMod q) Input Digest Cfg AccResponse Memory Memory
    (2^lanes) cells rows accFront accSuffix accM accQueries accHeight)
  (evaluations : PackedPBSMonomialReferences.Evaluations)
  (monoBase : Bool → Memory → AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg MonoResponse Memory MonoCommitMemory
    (2^lanes) cells (rows+1) monoK monoFront monoSuffix monoM monoQueries monoHeight)
  (initial : CheckpointExecution.State (Input := Input) (Digest := Digest) (RecordedSourceCoherence.Shape Cfg height))
  (before : PackedPBSMonomialNTT.AfterAccumulator (q := q) (Input := Input) (Cfg := Cfg) (Response := Response)
    (Memory := Memory) (CommitMemory := CommitMemory) (b := 2^lanes) (c := c) (r := r) (k := k) (n := n) (d := d)
    (front := front) (suffix := suffix) (queries := queries) (height := height) (AccResponse := AccResponse)
    (accB := 2^lanes) (accC := cells) (accR := rows) (accFront := accFront) (accQueries := accQueries) (accHeight := accHeight)
    first second)
  (ntts : PackedPBSMonomialNTT.MonomialOutcome (q := q) (Input := Input) (Cfg := Cfg)
    (Memory := Memory) (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (monoB := 2^lanes)
    (monoC := cells) (monoR := rows+1) (monoK := monoK) (monoFront := monoFront) (monoQueries := monoQueries)
    (monoHeight := monoHeight) first.heights)
variable {ZeroResponse ZeroCommitMemory : Type} {zeroFront zeroSuffix zeroM zeroQueries zeroHeight : ℕ}
  [SampleableType (PackedZeroReduction.Points (ZMod q) (cells+rows) (2^lanes))]
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^zeroFront) (2^lanes))]
  [SampleableType (Fin zeroQueries → Fin (2^zeroHeight))]
variable (firstSmall : (2*(2^lanes)-1)*2+1 ≤ q) (roundSmall : (2*(2^lanes)-1)*3+1 ≤ q)
  (zeroNodesEnough : 2*(2^lanes) ≤ (2*(2^lanes)-1)*2+1)
  (rotations : Fin traceRounds.count → Fin (2*(2^(cells+lanes))))
  (zeroBase : Memory → AuthenticatedPublicZeroCheck.Scheme (ZMod q) Bool Unit Bool
    (Fin (2^lanes) → Fin ((2*(2^lanes)-1)*2+1) → ZMod q) (Fin ((2*(2^lanes)-1)*3+1) → ZMod q)
    Input Digest Cfg ZeroResponse Memory ZeroCommitMemory (2^lanes) (cells+rows) zeroFront zeroSuffix zeroM zeroQueries zeroHeight)
  (product : PackedPBSMonomialProduct.ProductOutcome (q := q) (Input := Input) (Cfg := Cfg) (Memory := Memory)
    (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (lanes := lanes) (cells := cells) (rows := rows)
    (zeroFront := zeroFront) (zeroQueries := zeroQueries) (zeroHeight := zeroHeight) first.heights)
  (supported : ((before,some ntts),some product) ∈ support (PackedPBSMonomialProduct.witness length psi primitive family inputs base hs nodesEnough (radix : ZMod q) linearBase dummy first second secondBase accumulators (PublicAccumulatorLog.factory sameLog traceRounds publicInitial claimed behavior) (PublicBlindRotationLog.packedLength sameLog) evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase initial))

local notation "sourceLength" => PublicBlindRotationLog.sourceLength sameLog length
local notation "sourcePrimitive" => PublicBlindRotationLog.primitive sameLog psi primitive
local notation "publicFactory" => PublicAccumulatorLog.factory sameLog traceRounds publicInitial claimed behavior
local notation "physicalSupported" => physical_supported (sameLog := sameLog) (length := length) (psi := psi) (primitive := primitive) (family := family) (inputs := inputs) (base := base) (hs := hs) (nodesEnough := nodesEnough) (radix := radix) (linearBase := linearBase) (dummy := dummy) (first := first) (second := second) (secondBase := secondBase) (accumulators := accumulators) (traceRounds := traceRounds) (publicInitial := publicInitial) (claimed := claimed) (behavior := behavior) (evaluations := evaluations) (monoBase := monoBase) (initial := initial) (before := before) (ntts := ntts) (firstSmall := firstSmall) (roundSmall := roundSmall) (zeroNodesEnough := zeroNodesEnough) (rotations := rotations) (zeroBase := zeroBase) (product := product) (supported := supported)
local notation "accChild" => PackedPBSMonomialAccumulatorFrame.accumulatorChild sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory evaluations monoBase initial before ntts traceRounds firstSmall roundSmall zeroNodesEnough rotations zeroBase product physicalSupported
local notation "accSupported" => PackedPBSMonomialAccumulatorFrame.accumulatorSupported sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory evaluations monoBase initial before ntts traceRounds firstSmall roundSmall zeroNodesEnough rotations zeroBase product physicalSupported
local notation "firstScheme" => PackedPBSDecompositionAccumulatorInputs.firstLinearScheme sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial (Prod.fst before) accChild accSupported
local notation "secondScheme" => PackedPBSDecompositionAccumulatorInputs.secondLinearScheme sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial (Prod.fst before) accChild accSupported
local notation "accScheme" => PackedPBSDecompositionAccumulatorInputs.accumulatorScheme sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial (Prod.fst before) accChild accSupported
local notation "originalLoop" => PackedPBSResultAccumulatorSource.originalLoop sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial (Prod.fst before) accChild accSupported

variable {firstE firstPadding firstLookupC : ℕ}
  {FirstK FirstLookupMessage FirstLookupMemory FirstConfigHelperMemory : Type} [Field FirstK] [Algebra (ZMod q) FirstK]
  {firstMode : Mode}
  {firstTag : Root (2*d+1) (∑ i, firstRepetitions i) → Cfg}
  {firstG : Geometry firstLookupC (front+suffix) (2*d+1) (∑ i, firstRepetitions i)}
  {firstSymbolWidth : Root (2*d+1) (∑ i, firstRepetitions i) → ℕ}
  (firstConfig : RectangularRequestLookup.Parameters (ZMod q) FirstK FirstLookupMessage FirstLookupMemory Cfg Input Digest Memory FirstConfigHelperMemory
    firstE firstPadding firstLookupC (front+suffix) (2*d+1) d (fun _ => 3) (fun _ => radix*2) firstRepetitions firstMode)
  (firstDomain : ∀ root, Fin (2^first.heights (firstTag root)) ↪ ZMod q)
  (firstLookupCapacity : ∀ root, 2^firstG.suffix root ≤ firstG.m root * firstSymbolWidth root)
  (firstLookupRadius : Root (2*d+1) (∑ i, firstRepetitions i) → ℕ)
  (firstSourceSymbols : ∀ source, firstSymbolWidth (.inl source) = firstE+firstPadding)
  (firstWidth : 2^lanes = firstE+firstPadding)

variable {secondE secondPadding secondLookupC : ℕ}
  {SecondK SecondLookupMessage SecondLookupMemory SecondConfigHelperMemory : Type} [Field SecondK] [Algebra (ZMod q) SecondK]
  {secondMode : Mode}
  {secondTag : Root (2*d+1) (∑ i, secondRepetitions i) → Cfg}
  {secondG : Geometry secondLookupC (front+suffix) (2*d+1) (∑ i, secondRepetitions i)}
  {secondSymbolWidth : Root (2*d+1) (∑ i, secondRepetitions i) → ℕ}
  (secondConfig : RectangularRequestLookup.Parameters (ZMod q) SecondK SecondLookupMessage SecondLookupMemory Cfg Input Digest Memory SecondConfigHelperMemory
    secondE secondPadding secondLookupC (front+suffix) (2*d+1) d (fun _ => 3) (fun _ => radix*2) secondRepetitions secondMode)
  (secondDomain : ∀ root, Fin (2^first.heights (secondTag root)) ↪ ZMod q)
  (secondLookupCapacity : ∀ root, 2^secondG.suffix root ≤ secondG.m root * secondSymbolWidth root)
  (secondLookupRadius : Root (2*d+1) (∑ i, secondRepetitions i) → ℕ)
  (secondSourceSymbols : ∀ source, secondSymbolWidth (.inl source) = secondE+secondPadding)
  (secondWidth : 2^lanes = secondE+secondPadding)


include length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators behavior publicInitial claimed evaluations monoBase initial before ntts traceRounds firstSmall roundSmall zeroNodesEnough rotations zeroBase product supported in
/-- Public output correctness or the native bounded arithmetic event or the
actual final authentication exception. The two honest setups supply readiness
and control binding; no component failure bound is assumed. -/
theorem output_from_joint_setup_or_risk
    (coefficients : c = cells) (rounds : r = rows+1) (dimensions : (rows+1)+cells = n+1)
    (linearEncoding : (firstScheme).encoding = hs.encoding)
    (nativeCapacity : 2^suffix ≤ m*(2^lanes))  (nativeRadius : ℕ)
    (hadamardGeometry : ∀ factor, first.heights (hs.tag factor) = height)
    (nttGeometry : ∀ (entry : Fin (2*d+1) × Memory × NTTSequence.Child (F := ZMod q) (Input := Input) (Digest := Digest)
    (Cfg := Cfg) (Response := Response) (Memory := Memory) (CommitMemory := CommitMemory)
    (b := 2^lanes) (c := c) (r := r) (k := k) (front := front) (queries := queries) (height := height)), entry ∈ (originalLoop).1.results →
      ∀ side, first.heights ((base entry.1 entry.2.1).tag side) = height)
    (nttEncoding : ∀ entry, entry ∈ (originalLoop).1.results → (base entry.1 entry.2.1).encoding = hs.encoding)
    (evaluationAssociated : ∀ entry member,
      TransportedOriginalNTTSource.parameters base entry first.heights nativeCapacity ((fun _ => nativeRadius) entry.1) (nttGeometry entry member) true =
        TransportedOriginalHadamardSource.parameters hs first.heights nativeCapacity nativeRadius hadamardGeometry
          (PackedPBSOriginalReferences.evaluationFactor entry.1))

    (firstGeometry : ∀ factor, first.heights ((firstScheme).tag factor) = height)
    (firstComparisonTags : ∀ source, first.sourceTag source = firstTag (.inl source))
    (firstRouting : ∀ source, RectangularLookupSourceInterpretation.squareParameters firstDomain firstLookupCapacity firstLookupRadius firstSourceSymbols source =
      (RecordedSourceWidth.family firstWidth (PackedPBSDecompositionAccumulatorInputs.firstFamily sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported nativeCapacity nativeRadius firstGeometry)).parameters (PackedPBSComparisonReferences.linearSlot source))
    (firstSlotOrder : firstConfig.slots = RadixLookupSources.comparisonSlots)
    (firstPublicTables : firstConfig.tables = fun limb => RadixLookupSources.publicTable q radix
      (RadixCanonicity.modulusDigit q radix limb.val))
    (firstFull : ∀ limb, firstConfig.active limb = 2^(firstLookupC+(front+suffix)))

    (secondGeometry : ∀ factor, first.heights ((secondScheme).tag factor) = height)
    (secondComparisonTags : ∀ source, second.sourceTag source = secondTag (.inl source))
    (secondRouting : ∀ source, RectangularLookupSourceInterpretation.squareParameters secondDomain secondLookupCapacity secondLookupRadius secondSourceSymbols source =
      (RecordedSourceWidth.family secondWidth (PackedPBSDecompositionAccumulatorInputs.secondFamily sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported nativeCapacity nativeRadius secondGeometry)).parameters (PackedPBSComparisonReferences.linearSlot source))
    (secondSlotOrder : secondConfig.slots = RadixLookupSources.comparisonSlots)
    (secondPublicTables : secondConfig.tables = fun limb => RadixLookupSources.publicTable q radix
      (RadixCanonicity.modulusDigit q radix limb.val))
    (secondFull : ∀ limb, secondConfig.active limb = 2^(secondLookupC+(front+suffix)))
    (accCapacity : 2^accSuffix ≤ accM*(2^lanes)) (accRadius : ℕ)
    (accGeometry : ∀ factor, first.heights ((accScheme).tag factor) = accHeight)
    (firstInputAssociated : ExecutedAccumulatorInputs.parameters first.heights accScheme accCapacity accRadius accGeometry
      (PackedPBSAccumulatorReferences.inputSlot false) = (PackedPBSDecompositionAccumulatorInputs.firstFamily sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported nativeCapacity nativeRadius firstGeometry).parameters DecompositionLinear.input)
    (secondInputAssociated : ExecutedAccumulatorInputs.parameters first.heights accScheme accCapacity accRadius accGeometry
      (PackedPBSAccumulatorReferences.inputSlot true) = (PackedPBSDecompositionAccumulatorInputs.secondFamily sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported nativeCapacity nativeRadius secondGeometry).parameters DecompositionLinear.input)
    (firstDigitAssociated : ∀ level,
      TransportedOriginalNTTSource.parameters base (PackedPBSDifferenceDigitNTT.digitEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported false level) first.heights nativeCapacity ((fun _ => nativeRadius) (PackedPBSDifferenceDigitNTT.digitEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported false level).1)
        (nttGeometry (PackedPBSDifferenceDigitNTT.digitEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported false level) (PackedPBSDifferenceDigitNTT.digitEntry_member sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported false level)) false =
      (PackedPBSDecompositionAccumulatorInputs.firstFamily sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported nativeCapacity nativeRadius firstGeometry).parameters (DecompositionLinear.digit level))
    (secondDigitAssociated : ∀ level,
      TransportedOriginalNTTSource.parameters base (PackedPBSDifferenceDigitNTT.digitEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported true level) first.heights nativeCapacity ((fun _ => nativeRadius) (PackedPBSDifferenceDigitNTT.digitEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported true level).1)
        (nttGeometry (PackedPBSDifferenceDigitNTT.digitEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported true level) (PackedPBSDifferenceDigitNTT.digitEntry_member sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported true level)) false =
      (PackedPBSDecompositionAccumulatorInputs.secondFamily sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported nativeCapacity nativeRadius secondGeometry).parameters (DecompositionLinear.digit level))
    (resultAssociated : TransportedOriginalNTTSource.parameters base (PackedPBSResultAccumulatorSource.resultEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported) first.heights nativeCapacity ((fun _ => nativeRadius) (PackedPBSResultAccumulatorSource.resultEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported).1)
      (nttGeometry (PackedPBSResultAccumulatorSource.resultEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported) (PackedPBSResultAccumulatorSource.resultEntry_member sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported)) false =
      PackedPBSResultAccumulatorSource.externalParameters sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported accCapacity accRadius accGeometry)
    (radixLarge : 1 < radix) (radixSmall : radix < q) (enough : q-1 < radix^d)
    (bits : ℕ) (radix_eq : radix = 2^bits)
    (controls : HonestControlKeyTable.Controls (q := q) (cells := cells) (lanes := lanes) (rows := rows) (levels := d))



    {keyC keyLevels : ℕ}
    (original : NativeKeySwitch.Key q (2^(keyC+2)) keyLevels)
    (setupParameters : Fin keyLevels → RecordedPaddedSource.Parameters (ZMod q) Cfg first.heights 4)
    (built : HonestJointKeySetup.Result (levels := d) (keyLevels := keyLevels) (Input := Input) (Digest := Digest) (RecordedSourceCoherence.Shape Cfg height))
    (setupSupported : built ∈ support (HonestJointKeySetup.witness (PackedPBSHonestControlKeys.parameters hs first nativeCapacity nativeRadius hadamardGeometry) setupParameters hs.encoding psi controls original
      (QueryImpl.ofLift unifSpec ProbComp) dummy (RecordedSourceCoherence.Shape Cfg height)))
    (initial_eq : initial = built.2.2)
    (controlRoots : family.keys = built.1.1)
    (keyEnough : ∀ slot, (PackedPBSHonestControlKeys.parameters hs first nativeCapacity nativeRadius hadamardGeometry slot).degree ≤ 2^first.heights (PackedPBSHonestControlKeys.parameters hs first nativeCapacity nativeRadius hadamardGeometry slot).tag)
    (keyMargin : ∀ slot, 2*(PackedPBSHonestControlKeys.parameters hs first nativeCapacity nativeRadius hadamardGeometry slot).radius <
      Code.minDist (BlockCode.code (PackedPBSHonestControlKeys.parameters hs first nativeCapacity nativeRadius hadamardGeometry slot).domain
        (PackedPBSHonestControlKeys.parameters hs first nativeCapacity nativeRadius hadamardGeometry slot).degree (2^lanes) :
          Set (Fin (2^first.heights (PackedPBSHonestControlKeys.parameters hs first nativeCapacity nativeRadius hadamardGeometry slot).tag) → Fin (2^lanes) → ZMod q)))

    (monoCapacity : 2^monoSuffix ≤ monoM*(2^lanes)) (monoRadius : Bool → ℕ)
    (zeroCapacity : 2^zeroSuffix ≤ zeroM*(2^lanes)) (zeroRadius : ℕ)
    (monoGeometry : ∀ side incoming source, first.heights ((monoBase side incoming).tag source) = monoHeight)
    (zeroGeometry : ∀ incoming factor, first.heights ((zeroBase incoming).tag factor) = zeroHeight)
    (monomialCoefficientAssociated : ∀ side,
      PackedPBSAccumulatorRotationCoverage.coefficientParameters sourceLength psi sourcePrimitive family inputs base hs nodesEnough (radix : ZMod q) linearBase dummy first second secondBase accumulators publicFactory evaluations monoBase initial before ntts firstSmall roundSmall zeroNodesEnough rotations zeroBase product physicalSupported monoCapacity monoRadius (fun side incoming => monoGeometry side incoming false) side =
      PackedPBSAccumulatorRotationCoverage.accumulatorParameters sourceLength psi sourcePrimitive family inputs base hs nodesEnough (radix : ZMod q) linearBase dummy first second secondBase accumulators publicFactory evaluations monoBase initial before ntts firstSmall roundSmall zeroNodesEnough rotations zeroBase product physicalSupported accCapacity accRadius accGeometry side)
    (monomialEvaluationAssociated : ∀ side,
      PackedPBSAccumulatorRotationCoverage.evaluationParameters sourceLength psi sourcePrimitive family inputs base hs nodesEnough (radix : ZMod q) linearBase dummy first second secondBase accumulators publicFactory evaluations monoBase initial before ntts firstSmall roundSmall zeroNodesEnough rotations zeroBase product physicalSupported monoCapacity monoRadius (fun side incoming => monoGeometry side incoming true) side =
      PackedPBSAccumulatorRotationCoverage.productParameters (zeroBase := zeroBase) (first := first) (ntts := ntts) zeroCapacity zeroRadius zeroGeometry side)
    (restricted : CheckpointRecordScope.Scoped
      (fun tag => RecordedSourceCoherence.Shape Cfg height tag = BinaryTree.Skeleton.perfect (first.heights tag))
      (PackedPBSFirstReconstruction.program sourceLength psi sourcePrimitive family inputs base hs nodesEnough (radix : ZMod q) linearBase))
    (productPassed : AmbientPublicZeroCheck.accepted product.2.1 = true) :
    (claimed = PublicAccumulatorLog.cast sameLog
      (NativeBlindRotation.run bits (List.ofFn (fun round : Fin traceRounds.count =>
        (controls (AccumulatorTrace.active traceRounds.shape round),(rotations round).val)))
        (PublicAccumulatorLog.cast sameLog.symm publicInitial))) ∨
      PackedPBSMonomialRiskTransport.Risk sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory evaluations monoBase traceRounds firstSmall roundSmall zeroNodesEnough rotations zeroBase nativeCapacity nativeRadius accCapacity accRadius monoCapacity monoRadius zeroCapacity zeroRadius (RectangularOwnedRequestSources.OriginalFalse hs.encoding dummy firstConfig firstDomain firstLookupCapacity firstLookupRadius) (RectangularOwnedRequestSources.OriginalFalse hs.encoding dummy secondConfig secondDomain secondLookupCapacity secondLookupRadius) ((before,some ntts),some product) ∨
      CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights) product.2.2 := by
  have covered := PackedPBSPublicBlindRotationAtLog.output_from_joint_setup_or_risks
    (sameLog := sameLog)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (base := base)
    (hs := hs)
    (nodesEnough := nodesEnough)
    (radix := radix)
    (linearBase := linearBase)
    (dummy := dummy)
    (first := first)
    (second := second)
    (secondBase := secondBase)
    (accumulators := accumulators)
    (behavior := behavior)
    (publicInitial := publicInitial)
    (claimed := claimed)
    (evaluations := evaluations)
    (monoBase := monoBase)
    (initial := initial)
    (before := before)
    (ntts := ntts)
    (traceRounds := traceRounds)
    (firstSmall := firstSmall)
    (roundSmall := roundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (zeroBase := zeroBase)
    (product := product)
    (supported := supported)
    (coefficients := coefficients)
    (rounds := rounds)
    (dimensions := dimensions)
    (linearEncoding := linearEncoding)
    (nttCapacity := nativeCapacity)
    (nttRadius := (fun _ => nativeRadius))
    (hadamardRadius := nativeRadius)
    (hadamardGeometry := hadamardGeometry)
    (nttGeometry := nttGeometry)
    (nttEncoding := nttEncoding)
    (evaluationAssociated := evaluationAssociated)
    (firstCapacity := nativeCapacity)
    (firstRadius := nativeRadius)
    (firstGeometry := firstGeometry)
    (firstComparisonTags := firstComparisonTags)
    (firstRouting := firstRouting)
    (firstSlotOrder := firstSlotOrder)
    (firstPublicTables := firstPublicTables)
    (firstFull := firstFull)
    (secondCapacity := nativeCapacity)
    (secondRadius := nativeRadius)
    (secondGeometry := secondGeometry)
    (secondComparisonTags := secondComparisonTags)
    (secondRouting := secondRouting)
    (secondSlotOrder := secondSlotOrder)
    (secondPublicTables := secondPublicTables)
    (secondFull := secondFull)
    (accCapacity := accCapacity)
    (accRadius := accRadius)
    (accGeometry := accGeometry)
    (firstInputAssociated := firstInputAssociated)
    (secondInputAssociated := secondInputAssociated)
    (firstDigitAssociated := firstDigitAssociated)
    (secondDigitAssociated := secondDigitAssociated)
    (resultAssociated := resultAssociated)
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
    (keyEnough := keyEnough)
    (keyMargin := keyMargin)
    (monoCapacity := monoCapacity)
    (monoRadius := monoRadius)
    (zeroCapacity := zeroCapacity)
    (zeroRadius := zeroRadius)
    (monoGeometry := monoGeometry)
    (zeroGeometry := zeroGeometry)
    (monomialCoefficientAssociated := monomialCoefficientAssociated)
    (monomialEvaluationAssociated := monomialEvaluationAssociated)
    (restricted := restricted)
    (productPassed := productPassed)
  have transport := PackedPBSMonomialRiskTransport.risk_of_sources sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory evaluations monoBase initial before ntts traceRounds firstSmall roundSmall zeroNodesEnough rotations zeroBase product (physical_supported
      (sameLog := sameLog)
      (length := length)
      (psi := psi)
      (primitive := primitive)
      (family := family)
      (inputs := inputs)
      (base := base)
      (hs := hs)
      (nodesEnough := nodesEnough)
      (radix := radix)
      (linearBase := linearBase)
      (dummy := dummy)
      (first := first)
      (second := second)
      (secondBase := secondBase)
      (accumulators := accumulators)
      (behavior := behavior)
      (publicInitial := publicInitial)
      (claimed := claimed)
      (evaluations := evaluations)
      (monoBase := monoBase)
      (initial := initial)
      (before := before)
      (ntts := ntts)
      (traceRounds := traceRounds)
      (firstSmall := firstSmall)
      (roundSmall := roundSmall)
      (zeroNodesEnough := zeroNodesEnough)
      (rotations := rotations)
      (zeroBase := zeroBase)
      (product := product)
      (supported := supported) ) nativeCapacity nativeRadius accCapacity accRadius monoCapacity monoRadius zeroCapacity zeroRadius (RectangularOwnedRequestSources.OriginalFalse hs.encoding dummy firstConfig firstDomain firstLookupCapacity firstLookupRadius) (RectangularOwnedRequestSources.OriginalFalse hs.encoding dummy secondConfig secondDomain secondLookupCapacity secondLookupRadius)
  rcases covered with correct | firstFalseEvent | firstLinearEvent | secondFalseEvent | secondLinearEvent |
    accumulatorEvent | hadamardEvent | nttEvent | monomialEvent | productEvent | authenticationEvent
  · exact Or.inl correct
  · exact Or.inr (Or.inl (transport (Or.inl firstFalseEvent)))
  · exact Or.inr (Or.inl (transport (Or.inr (Or.inl firstLinearEvent))))
  · exact Or.inr (Or.inl (transport (Or.inr (Or.inr (Or.inl secondFalseEvent)))))
  · exact Or.inr (Or.inl (transport (Or.inr (Or.inr (Or.inr (Or.inl secondLinearEvent))))))
  · exact Or.inr (Or.inl (transport (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl accumulatorEvent)))))))
  · exact Or.inr (Or.inl (transport (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hadamardEvent))))))))
  · exact Or.inr (Or.inl (transport (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl nttEvent)))))))))
  · exact Or.inr (Or.inl (transport (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl monomialEvent))))))))))
  · exact Or.inr (Or.inl (transport (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr productEvent))))))))))
  · exact Or.inr (Or.inr authenticationEvent)


include length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators behavior publicInitial claimed evaluations monoBase initial before ntts traceRounds firstSmall roundSmall zeroNodesEnough rotations zeroBase product supported in
/-- A wrong original public blind-rotation claim on an authentication-safe
prefix is in the derived native arithmetic event. The controls, rotations and
initial accumulator are the public constructors used by the actual verifier. -/
theorem risk_of_safe_public_claim
    (coefficients : c = cells) (rounds : r = rows+1) (dimensions : (rows+1)+cells = n+1)
    (linearEncoding : (firstScheme).encoding = hs.encoding)
    (nativeCapacity : 2^suffix ≤ m*(2^lanes))  (nativeRadius : ℕ)
    (hadamardGeometry : ∀ factor, first.heights (hs.tag factor) = height)
    (nttGeometry : ∀ (entry : Fin (2*d+1) × Memory × NTTSequence.Child (F := ZMod q) (Input := Input) (Digest := Digest)
    (Cfg := Cfg) (Response := Response) (Memory := Memory) (CommitMemory := CommitMemory)
    (b := 2^lanes) (c := c) (r := r) (k := k) (front := front) (queries := queries) (height := height)), entry ∈ (originalLoop).1.results →
      ∀ side, first.heights ((base entry.1 entry.2.1).tag side) = height)
    (nttEncoding : ∀ entry, entry ∈ (originalLoop).1.results → (base entry.1 entry.2.1).encoding = hs.encoding)
    (evaluationAssociated : ∀ entry member,
      TransportedOriginalNTTSource.parameters base entry first.heights nativeCapacity ((fun _ => nativeRadius) entry.1) (nttGeometry entry member) true =
        TransportedOriginalHadamardSource.parameters hs first.heights nativeCapacity nativeRadius hadamardGeometry
          (PackedPBSOriginalReferences.evaluationFactor entry.1))

    (firstGeometry : ∀ factor, first.heights ((firstScheme).tag factor) = height)
    (firstComparisonTags : ∀ source, first.sourceTag source = firstTag (.inl source))
    (firstRouting : ∀ source, RectangularLookupSourceInterpretation.squareParameters firstDomain firstLookupCapacity firstLookupRadius firstSourceSymbols source =
      (RecordedSourceWidth.family firstWidth (PackedPBSDecompositionAccumulatorInputs.firstFamily sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported nativeCapacity nativeRadius firstGeometry)).parameters (PackedPBSComparisonReferences.linearSlot source))
    (firstSlotOrder : firstConfig.slots = RadixLookupSources.comparisonSlots)
    (firstPublicTables : firstConfig.tables = fun limb => RadixLookupSources.publicTable q radix
      (RadixCanonicity.modulusDigit q radix limb.val))
    (firstFull : ∀ limb, firstConfig.active limb = 2^(firstLookupC+(front+suffix)))

    (secondGeometry : ∀ factor, first.heights ((secondScheme).tag factor) = height)
    (secondComparisonTags : ∀ source, second.sourceTag source = secondTag (.inl source))
    (secondRouting : ∀ source, RectangularLookupSourceInterpretation.squareParameters secondDomain secondLookupCapacity secondLookupRadius secondSourceSymbols source =
      (RecordedSourceWidth.family secondWidth (PackedPBSDecompositionAccumulatorInputs.secondFamily sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported nativeCapacity nativeRadius secondGeometry)).parameters (PackedPBSComparisonReferences.linearSlot source))
    (secondSlotOrder : secondConfig.slots = RadixLookupSources.comparisonSlots)
    (secondPublicTables : secondConfig.tables = fun limb => RadixLookupSources.publicTable q radix
      (RadixCanonicity.modulusDigit q radix limb.val))
    (secondFull : ∀ limb, secondConfig.active limb = 2^(secondLookupC+(front+suffix)))
    (accCapacity : 2^accSuffix ≤ accM*(2^lanes)) (accRadius : ℕ)
    (accGeometry : ∀ factor, first.heights ((accScheme).tag factor) = accHeight)
    (firstInputAssociated : ExecutedAccumulatorInputs.parameters first.heights accScheme accCapacity accRadius accGeometry
      (PackedPBSAccumulatorReferences.inputSlot false) = (PackedPBSDecompositionAccumulatorInputs.firstFamily sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported nativeCapacity nativeRadius firstGeometry).parameters DecompositionLinear.input)
    (secondInputAssociated : ExecutedAccumulatorInputs.parameters first.heights accScheme accCapacity accRadius accGeometry
      (PackedPBSAccumulatorReferences.inputSlot true) = (PackedPBSDecompositionAccumulatorInputs.secondFamily sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported nativeCapacity nativeRadius secondGeometry).parameters DecompositionLinear.input)
    (firstDigitAssociated : ∀ level,
      TransportedOriginalNTTSource.parameters base (PackedPBSDifferenceDigitNTT.digitEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported false level) first.heights nativeCapacity ((fun _ => nativeRadius) (PackedPBSDifferenceDigitNTT.digitEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported false level).1)
        (nttGeometry (PackedPBSDifferenceDigitNTT.digitEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported false level) (PackedPBSDifferenceDigitNTT.digitEntry_member sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported false level)) false =
      (PackedPBSDecompositionAccumulatorInputs.firstFamily sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported nativeCapacity nativeRadius firstGeometry).parameters (DecompositionLinear.digit level))
    (secondDigitAssociated : ∀ level,
      TransportedOriginalNTTSource.parameters base (PackedPBSDifferenceDigitNTT.digitEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported true level) first.heights nativeCapacity ((fun _ => nativeRadius) (PackedPBSDifferenceDigitNTT.digitEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported true level).1)
        (nttGeometry (PackedPBSDifferenceDigitNTT.digitEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported true level) (PackedPBSDifferenceDigitNTT.digitEntry_member sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported true level)) false =
      (PackedPBSDecompositionAccumulatorInputs.secondFamily sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported nativeCapacity nativeRadius secondGeometry).parameters (DecompositionLinear.digit level))
    (resultAssociated : TransportedOriginalNTTSource.parameters base (PackedPBSResultAccumulatorSource.resultEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported) first.heights nativeCapacity ((fun _ => nativeRadius) (PackedPBSResultAccumulatorSource.resultEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported).1)
      (nttGeometry (PackedPBSResultAccumulatorSource.resultEntry sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported) (PackedPBSResultAccumulatorSource.resultEntry_member sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported)) false =
      PackedPBSResultAccumulatorSource.externalParameters sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory initial before.1 accChild accSupported accCapacity accRadius accGeometry)
    (radixLarge : 1 < radix) (radixSmall : radix < q) (enough : q-1 < radix^d)
    (bits : ℕ) (radix_eq : radix = 2^bits)
    (controls : HonestControlKeyTable.Controls (q := q) (cells := cells) (lanes := lanes) (rows := rows) (levels := d))



    {keyC keyLevels : ℕ}
    (original : NativeKeySwitch.Key q (2^(keyC+2)) keyLevels)
    (setupParameters : Fin keyLevels → RecordedPaddedSource.Parameters (ZMod q) Cfg first.heights 4)
    (built : HonestJointKeySetup.Result (levels := d) (keyLevels := keyLevels) (Input := Input) (Digest := Digest) (RecordedSourceCoherence.Shape Cfg height))
    (setupSupported : built ∈ support (HonestJointKeySetup.witness (PackedPBSHonestControlKeys.parameters hs first nativeCapacity nativeRadius hadamardGeometry) setupParameters hs.encoding psi controls original
      (QueryImpl.ofLift unifSpec ProbComp) dummy (RecordedSourceCoherence.Shape Cfg height)))
    (initial_eq : initial = built.2.2)
    (controlRoots : family.keys = built.1.1)
    (keyEnough : ∀ slot, (PackedPBSHonestControlKeys.parameters hs first nativeCapacity nativeRadius hadamardGeometry slot).degree ≤ 2^first.heights (PackedPBSHonestControlKeys.parameters hs first nativeCapacity nativeRadius hadamardGeometry slot).tag)
    (keyMargin : ∀ slot, 2*(PackedPBSHonestControlKeys.parameters hs first nativeCapacity nativeRadius hadamardGeometry slot).radius <
      Code.minDist (BlockCode.code (PackedPBSHonestControlKeys.parameters hs first nativeCapacity nativeRadius hadamardGeometry slot).domain
        (PackedPBSHonestControlKeys.parameters hs first nativeCapacity nativeRadius hadamardGeometry slot).degree (2^lanes) :
          Set (Fin (2^first.heights (PackedPBSHonestControlKeys.parameters hs first nativeCapacity nativeRadius hadamardGeometry slot).tag) → Fin (2^lanes) → ZMod q)))

    (monoCapacity : 2^monoSuffix ≤ monoM*(2^lanes)) (monoRadius : Bool → ℕ)
    (zeroCapacity : 2^zeroSuffix ≤ zeroM*(2^lanes)) (zeroRadius : ℕ)
    (monoGeometry : ∀ side incoming source, first.heights ((monoBase side incoming).tag source) = monoHeight)
    (zeroGeometry : ∀ incoming factor, first.heights ((zeroBase incoming).tag factor) = zeroHeight)
    (monomialCoefficientAssociated : ∀ side,
      PackedPBSAccumulatorRotationCoverage.coefficientParameters sourceLength psi sourcePrimitive family inputs base hs nodesEnough (radix : ZMod q) linearBase dummy first second secondBase accumulators publicFactory evaluations monoBase initial before ntts firstSmall roundSmall zeroNodesEnough rotations zeroBase product physicalSupported monoCapacity monoRadius (fun side incoming => monoGeometry side incoming false) side =
      PackedPBSAccumulatorRotationCoverage.accumulatorParameters sourceLength psi sourcePrimitive family inputs base hs nodesEnough (radix : ZMod q) linearBase dummy first second secondBase accumulators publicFactory evaluations monoBase initial before ntts firstSmall roundSmall zeroNodesEnough rotations zeroBase product physicalSupported accCapacity accRadius accGeometry side)
    (monomialEvaluationAssociated : ∀ side,
      PackedPBSAccumulatorRotationCoverage.evaluationParameters sourceLength psi sourcePrimitive family inputs base hs nodesEnough (radix : ZMod q) linearBase dummy first second secondBase accumulators publicFactory evaluations monoBase initial before ntts firstSmall roundSmall zeroNodesEnough rotations zeroBase product physicalSupported monoCapacity monoRadius (fun side incoming => monoGeometry side incoming true) side =
      PackedPBSAccumulatorRotationCoverage.productParameters (zeroBase := zeroBase) (first := first) (ntts := ntts) zeroCapacity zeroRadius zeroGeometry side)
    (restricted : CheckpointRecordScope.Scoped
      (fun tag => RecordedSourceCoherence.Shape Cfg height tag = BinaryTree.Skeleton.perfect (first.heights tag))
      (PackedPBSFirstReconstruction.program sourceLength psi sourcePrimitive family inputs base hs nodesEnough (radix : ZMod q) linearBase))
    (productPassed : AmbientPublicZeroCheck.accepted product.2.1 = true)
    {dimension publicKeyLevels : ℕ}
    (count : traceRounds.count = dimension) (stride : ℕ)
    (publicKey : NativePBS.PublicKey q (2^log) dimension d publicKeyLevels)
    (publicInput : NativePBS.Inputs q dimension)
    (controls_eq : controls = PublicBlindRotationLog.publicControls sameLog publicKey)
    (rotations_eq : rotations = PublicBlindRotationLog.publicRotations sameLog traceRounds count stride publicInput)
    (publicInitial_eq : publicInitial = NativePBS.initial (NativePublic.frontend (n := 2^log) stride publicInput.1 publicInput.2))
    (incorrect : claimed ≠ NativeBlindRotation.run bits
      (NativePBS.controls publicKey (NativePublic.frontend (n := 2^log) stride publicInput.1 publicInput.2))
      (NativePBS.initial (NativePublic.frontend (n := 2^log) stride publicInput.1 publicInput.2)))
    (clear : ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape first.heights) product.2.2) :
    PackedPBSMonomialRiskTransport.Risk sourceLength psi sourcePrimitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators publicFactory evaluations monoBase traceRounds firstSmall roundSmall zeroNodesEnough rotations zeroBase nativeCapacity nativeRadius accCapacity accRadius monoCapacity monoRadius zeroCapacity zeroRadius (RectangularOwnedRequestSources.OriginalFalse hs.encoding dummy firstConfig firstDomain firstLookupCapacity firstLookupRadius) (RectangularOwnedRequestSources.OriginalFalse hs.encoding dummy secondConfig secondDomain secondLookupCapacity secondLookupRadius) ((before,some ntts),some product) := by
  have covered := output_from_joint_setup_or_risk
    (sameLog := sameLog)
    (length := length)
    (psi := psi)
    (primitive := primitive)
    (family := family)
    (inputs := inputs)
    (base := base)
    (hs := hs)
    (nodesEnough := nodesEnough)
    (radix := radix)
    (linearBase := linearBase)
    (dummy := dummy)
    (first := first)
    (second := second)
    (secondBase := secondBase)
    (accumulators := accumulators)
    (behavior := behavior)
    (publicInitial := publicInitial)
    (claimed := claimed)
    (evaluations := evaluations)
    (monoBase := monoBase)
    (initial := initial)
    (before := before)
    (ntts := ntts)
    (traceRounds := traceRounds)
    (firstSmall := firstSmall)
    (roundSmall := roundSmall)
    (zeroNodesEnough := zeroNodesEnough)
    (rotations := rotations)
    (zeroBase := zeroBase)
    (product := product)
    (supported := supported)
    (coefficients := coefficients)
    (rounds := rounds)
    (dimensions := dimensions)
    (linearEncoding := linearEncoding)
    (nativeCapacity := nativeCapacity)
    (nativeRadius := nativeRadius)
    (hadamardGeometry := hadamardGeometry)
    (nttGeometry := nttGeometry)
    (nttEncoding := nttEncoding)
    (evaluationAssociated := evaluationAssociated)
    (firstGeometry := firstGeometry)
    (firstComparisonTags := firstComparisonTags)
    (firstRouting := firstRouting)
    (firstSlotOrder := firstSlotOrder)
    (firstPublicTables := firstPublicTables)
    (firstFull := firstFull)
    (secondGeometry := secondGeometry)
    (secondComparisonTags := secondComparisonTags)
    (secondRouting := secondRouting)
    (secondSlotOrder := secondSlotOrder)
    (secondPublicTables := secondPublicTables)
    (secondFull := secondFull)
    (accCapacity := accCapacity)
    (accRadius := accRadius)
    (accGeometry := accGeometry)
    (firstInputAssociated := firstInputAssociated)
    (secondInputAssociated := secondInputAssociated)
    (firstDigitAssociated := firstDigitAssociated)
    (secondDigitAssociated := secondDigitAssociated)
    (resultAssociated := resultAssociated)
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
    (keyEnough := keyEnough)
    (keyMargin := keyMargin)
    (monoCapacity := monoCapacity)
    (monoRadius := monoRadius)
    (zeroCapacity := zeroCapacity)
    (zeroRadius := zeroRadius)
    (monoGeometry := monoGeometry)
    (zeroGeometry := zeroGeometry)
    (monomialCoefficientAssociated := monomialCoefficientAssociated)
    (monomialEvaluationAssociated := monomialEvaluationAssociated)
    (restricted := restricted)
    (productPassed := productPassed)
  rcases covered with correct | risk | authentication
  · rw [controls_eq,rotations_eq,publicInitial_eq] at correct
    exact False.elim (incorrect (correct.trans
      (PublicBlindRotationLog.public_run sameLog traceRounds count bits stride publicKey publicInput)))
  · exact risk
  · exact False.elim (clear authentication)

end
end FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationOperationalRisk
