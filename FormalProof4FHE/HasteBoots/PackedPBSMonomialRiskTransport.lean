module
public import FormalProof4FHE.HasteBoots.PackedPBSDecompositionRiskTransport
public import FormalProof4FHE.HasteBoots.PackedPBSMonomialAccumulatorFrame
public import FormalProof4FHE.HasteBoots.PackedPBSAccumulatorRotationCoverage
public import FormalProof4FHE.HasteBoots.PackedPBSDecompositionAccumulatorInputs
public import FormalProof4FHE.HasteBoots.PackedPBSAccumulatorMonomialSources
public import FormalProof4FHE.HasteBoots.PackedPBSMonomialProduct
public import FormalProof4FHE.HasteBoots.MonomialSourceAssociation
@[expose] public section

/-! Semantic blind-rotation arithmetic errors belong to the exact native
bounded event. All selected predecessor returns and acceptance gates come from
the same supported monomial verifier prefix. -/
namespace FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskTransport
open OracleSpec OracleComp
open NativeRootMessage (Digest)
open scoped BigOperators
noncomputable section
attribute [local irreducible] MonadAttach.support
variable {q cells lanes rows d c r k n front suffix m queries height : ℕ} [Fact q.Prime]
  {Input Cfg Response Memory CommitMemory FirstMessage Message : Type}
  [DecidableEq Input] [DecidableEq Digest] [SampleableType Digest]
  [SampleableType (Fin k → Fin r → ZMod q)] [SampleableType (Fin (2^lanes) → ZMod q)]
  [SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^front) (2^lanes))]
  [SampleableType (Fin queries → Fin (2^height))]
  [SampleableType (PackedZeroReduction.Points (ZMod q) n (2^lanes))] [SampleableType (Fin (2^lanes) → Fin (2^lanes) → ZMod q)]

variable (length : 2^c*(2^lanes) = 2^(cells+lanes)) (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^((cells+lanes)+1)))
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
  (factory : Memory → AmbientAccumulator.Scheme (ZMod q) Input Digest Cfg AccResponse Memory Memory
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
variable (traceRounds : PackedAccumulatorTrace.Rounds rows)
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
  (supported : ((before,some ntts),some product) ∈ support (PackedPBSMonomialProduct.witness length psi primitive family inputs base hs nodesEnough (radix : ZMod q) linearBase dummy first second secondBase accumulators factory (Nat.pow_add 2 cells lanes).symm evaluations monoBase firstSmall roundSmall zeroNodesEnough rotations zeroBase initial))

local notation "prefixSupported" => PackedPBSMonomialAccumulatorFrame.prefixSupported length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory evaluations monoBase initial before ntts traceRounds firstSmall roundSmall zeroNodesEnough rotations zeroBase product supported
local notation "accChild" => PackedPBSMonomialAccumulatorFrame.accumulatorChild length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory evaluations monoBase initial before ntts traceRounds firstSmall roundSmall zeroNodesEnough rotations zeroBase product supported
local notation "accSupported" => PackedPBSMonomialAccumulatorFrame.accumulatorSupported length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory evaluations monoBase initial before ntts traceRounds firstSmall roundSmall zeroNodesEnough rotations zeroBase product supported
local notation "firstChosen" => PackedPBSDecompositionAccumulatorInputs.firstComparison length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial (Prod.fst before) accChild accSupported
local notation "firstSupported" => PackedPBSDecompositionAccumulatorInputs.firstSupported length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial (Prod.fst before) accChild accSupported
local notation "secondChosen" => PackedPBSDecompositionAccumulatorInputs.secondComparison length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial (Prod.fst before) accChild accSupported
local notation "secondSupported" => PackedPBSDecompositionAccumulatorInputs.secondSupported length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial (Prod.fst before) accChild accSupported
local notation "firstScheme" => PackedPBSDecompositionAccumulatorInputs.firstLinearScheme length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial (Prod.fst before) accChild accSupported
local notation "secondScheme" => PackedPBSDecompositionAccumulatorInputs.secondLinearScheme length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial (Prod.fst before) accChild accSupported
local notation "accScheme" => PackedPBSDecompositionAccumulatorInputs.accumulatorScheme length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial (Prod.fst before) accChild accSupported
local notation "firstLinear" => PackedPBSFirstCanonicalDigits.linearChild (e := 2^lanes) (padding := 0) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first initial (Prod.fst (Prod.fst (Prod.fst (Prod.fst before)))) firstChosen firstSupported
local notation "secondLinear" => PackedPBSSecondCanonicalDigits.linearChild (e := 2^lanes) (padding := 0) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase initial (Prod.fst (Prod.fst before)) secondChosen secondSupported
local notation "originalLoop" => PackedPBSResultAccumulatorSource.originalLoop length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial (Prod.fst before) accChild accSupported

/-- A complete returned monomial prefix, including every skipped branch. -/
abbrev Outcome :=
  PackedPBSMonomialProduct.BeforeProduct (q := q) (Input := Input) (Cfg := Cfg) (Response := Response)
    (Memory := Memory) (CommitMemory := CommitMemory) (b := 2^lanes) (c := c) (r := r) (k := k) (n := n)
    (front := front) (suffix := suffix) (queries := queries) (height := height) (AccResponse := AccResponse)
    (accB := 2^lanes) (accC := cells) (accR := rows) (accFront := accFront) (accQueries := accQueries) (accHeight := accHeight)
    (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory) (lanes := lanes) (cells := cells) (rows := rows)
    (monoK := monoK) (monoFront := monoFront) (monoQueries := monoQueries) (monoHeight := monoHeight) first second ×
  Option (PackedPBSMonomialProduct.ProductOutcome (q := q) (Input := Input) (Cfg := Cfg) (Memory := Memory)
    (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory) (lanes := lanes) (cells := cells) (rows := rows)
    (zeroFront := zeroFront) (zeroQueries := zeroQueries) (zeroHeight := zeroHeight) first.heights)

local notation "WholeOutcome" => Outcome (q := q) (Response := Response) (CommitMemory := CommitMemory)
  (c := c) (r := r) (k := k) (n := n) (front := front) (suffix := suffix) (queries := queries) (height := height)
  (AccResponse := AccResponse) (cells := cells) (lanes := lanes) (rows := rows)
  (accFront := accFront) (accQueries := accQueries) (accHeight := accHeight)
  (MonoResponse := MonoResponse) (MonoCommitMemory := MonoCommitMemory)
  (monoK := monoK) (monoFront := monoFront) (monoQueries := monoQueries) (monoHeight := monoHeight)
  (ZeroResponse := ZeroResponse) (ZeroCommitMemory := ZeroCommitMemory)
  (zeroFront := zeroFront) (zeroQueries := zeroQueries) (zeroHeight := zeroHeight) first second

/-- The native bound's arithmetic union, with the complete returned prefix as
its argument. It includes earlier failures on rejected and skipped paths. -/
def Risk (capacity : 2^suffix ≤ m*(2^lanes)) (radius : ℕ)
    (accCapacity : 2^accSuffix ≤ accM*(2^lanes)) (accRadius : ℕ)
    (monoCapacity : 2^monoSuffix ≤ monoM*(2^lanes)) (monoRadius : Bool → ℕ)
    (zeroCapacity : 2^zeroSuffix ≤ zeroM*(2^lanes)) (zeroRadius : ℕ)
    (firstFalse : PackedPBSComparisonStage.Outcome first → Prop)
    (secondFalse : PackedPBSSecondComparisons.ComparisonOutcome first second → Prop)
    (returned : WholeOutcome) : Prop :=
  PackedPBSDecompositionRiskTransport.Risk length psi primitive family inputs base hs nodesEnough radix
    linearBase dummy first second secondBase accumulators factory returned.1.1.1
    capacity radius accCapacity accRadius firstFalse secondFalse returned.1.1.2 ∨
  ((∃ selected, returned.1.2 = some selected ∧
    AmbientNTTSequenceSoundness.AnyOriginalRisk
      (AmbientMonomialNTT.factory hs.encoding (Nat.pow_add 2 cells lanes).symm psi primitive
        (PackedPBSMonomialReferences.coefficients accumulators) evaluations.roots monoBase)
      first.heights dummy monoCapacity monoRadius selected.1) ∨
   (∃ selected child, returned.1.2 = some selected ∧ returned.2 = some child ∧
    AmbientPublicZeroCheck.OriginalRisk first.heights
      (MonomialPublicZeroCheck.stage firstSmall roundSmall zeroNodesEnough hs.encoding psi
        rotations evaluations.roots (zeroBase selected.1.memory)) dummy zeroCapacity zeroRadius child))

include length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory evaluations monoBase initial before ntts traceRounds firstSmall roundSmall zeroNodesEnough rotations zeroBase product supported in
/-- The chosen accumulator is the literal optional child retained by the NTT prefix. -/
theorem accumulator_reached : before.2 = some accChild := by
  exact (Classical.choose_spec (PackedPBSMonomialNTT.reached_ntt length psi primitive family inputs base hs
    nodesEnough (radix : ZMod q) linearBase dummy first second secondBase accumulators factory
    (Nat.pow_add 2 cells lanes).symm evaluations monoBase initial before ntts prefixSupported)).1

include length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory evaluations monoBase initial before ntts traceRounds firstSmall roundSmall zeroNodesEnough rotations zeroBase product supported in
/-- Every semantic blind-rotation arithmetic error maps to an event already
charged by the native prefix bound, without adding component failure premises. -/
theorem risk_of_sources
    (capacity : 2^suffix ≤ m*(2^lanes)) (radius : ℕ)
    (accCapacity : 2^accSuffix ≤ accM*(2^lanes)) (accRadius : ℕ)
    (monoCapacity : 2^monoSuffix ≤ monoM*(2^lanes)) (monoRadius : Bool → ℕ)
    (zeroCapacity : 2^zeroSuffix ≤ zeroM*(2^lanes)) (zeroRadius : ℕ)
    (firstFalse : PackedPBSComparisonStage.Outcome first → Prop)
    (secondFalse : PackedPBSSecondComparisons.ComparisonOutcome first second → Prop)
    (error : firstFalse firstChosen ∨
      OwnedLinearSoundness.OriginalRisk firstScheme dummy capacity radius firstLinear ∨
      secondFalse secondChosen ∨
      AmbientLinear.OriginalRisk first.heights secondScheme dummy capacity radius secondLinear ∨
      OwnedAmbientAccumulator.OriginalRisk first.heights accScheme dummy accCapacity accRadius accChild ∨
      OriginalFactorExceptionUnion.OriginalRisk (PackedPBSHadamardNTT.hadamard family hs)
        dummy capacity radius before.1.1.1.1.1.1 ∨
      NTTLoopProbability.AnyRisk (PackedPBSNTTLoop.factory length psi primitive family base)
        dummy capacity (fun _ => radius) originalLoop.1 ∨
      AmbientNTTSequenceSoundness.AnyOriginalRisk
        (AmbientMonomialNTT.factory hs.encoding (Nat.pow_add 2 cells lanes).symm psi primitive
          (PackedPBSMonomialReferences.coefficients accumulators) evaluations.roots monoBase)
        first.heights dummy monoCapacity monoRadius ntts.1 ∨
      AmbientPublicZeroCheck.OriginalRisk first.heights
        (MonomialPublicZeroCheck.stage firstSmall roundSmall zeroNodesEnough hs.encoding psi
          rotations evaluations.roots (zeroBase ntts.1.memory)) dummy zeroCapacity zeroRadius product) :
    Risk length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second
      secondBase accumulators factory evaluations monoBase traceRounds firstSmall roundSmall zeroNodesEnough
      rotations zeroBase capacity radius accCapacity accRadius monoCapacity monoRadius zeroCapacity zeroRadius
      firstFalse secondFalse ((before,some ntts),some product) := by
  rcases error with firstFalseEvent | firstLinearEvent | secondFalseEvent | secondLinearEvent |
    accumulatorEvent | hadamardEvent | nttEvent | monomialEvent | productEvent
  case inr.inr.inr.inr.inr.inr.inr.inl => exact Or.inr (Or.inl ⟨ntts,rfl,monomialEvent⟩)
  case inr.inr.inr.inr.inr.inr.inr.inr => exact Or.inr (Or.inr ⟨ntts,product,rfl,rfl,productEvent⟩)
  all_goals
    apply Or.inl
    have accumulatorReached := accumulator_reached length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory evaluations monoBase initial before ntts traceRounds firstSmall roundSmall zeroNodesEnough rotations zeroBase product supported
    change PackedPBSDecompositionRiskTransport.Risk length psi primitive family inputs base hs nodesEnough
      radix linearBase dummy first second secondBase accumulators factory before.1 capacity radius
      accCapacity accRadius firstFalse secondFalse before.2
    rw [accumulatorReached]
    apply PackedPBSDecompositionRiskTransport.risk_of_sources length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before.1 accChild accSupported capacity radius accCapacity accRadius firstFalse secondFalse
  · exact Or.inl firstFalseEvent
  · exact Or.inr (Or.inl firstLinearEvent)
  · exact Or.inr (Or.inr (Or.inl secondFalseEvent))
  · exact Or.inr (Or.inr (Or.inr (Or.inl secondLinearEvent)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl accumulatorEvent))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hadamardEvent)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr nttEvent)))))

end
end FormalProof4FHE.HasteBoots.PackedPBSMonomialRiskTransport
