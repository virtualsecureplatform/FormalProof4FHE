module
public import FormalProof4FHE.HasteBoots.PackedPBSDecompositionAccumulatorInputs
public import FormalProof4FHE.HasteBoots.PackedPBSResultAccumulatorSource
public import FormalProof4FHE.HasteBoots.PackedPBSReconstructionJointBound
public import FormalProof4FHE.HasteBoots.PackedPBSSecondDigitNTTAssociation
public import FormalProof4FHE.HasteBoots.PackedPBSFirstCanonicalDigits
public import FormalProof4FHE.HasteBoots.ExecutedAccumulatorInputs
public import FormalProof4FHE.HasteBoots.OwnedAmbientAccumulator
public import FormalProof4FHE.HasteBoots.AmbientSourceDescriptor
public import FormalProof4FHE.HasteBoots.DecodedAccumulatorRows
public import FormalProof4FHE.HasteBoots.CheckpointHistoryChain
@[expose] public section

/-! Transport semantic decomposition errors to the exact arithmetic events
charged by the native probability bounds. Every selected comparison and linear
child is identified with its position in the same supported execution. -/
namespace FormalProof4FHE.HasteBoots.PackedPBSDecompositionRiskTransport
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
  (initial : CheckpointExecution.State (Input := Input) (Digest := Digest) (RecordedSourceCoherence.Shape Cfg height))
  (before : PackedPBSAccumulator.BeforeAccumulator (q := q) (Input := Input) (Cfg := Cfg) (Response := Response)
    (Memory := Memory) (CommitMemory := CommitMemory) (b := 2^lanes) (c := c) (r := r) (k := k) (n := n)
    (front := front) (suffix := suffix) (queries := queries) (height := height) first second)
  (outcome : PackedPBSAccumulator.AccumulatorOutcome (q := q) (Input := Input) (Cfg := Cfg)
    (Memory := Memory) (AccResponse := AccResponse) (accB := 2^lanes) (accC := cells) (accR := rows)
    (accFront := accFront) (accQueries := accQueries) (accHeight := accHeight) first.heights)
  (supported : (before,some outcome) ∈ support (PackedPBSAccumulator.witness length psi primitive family inputs base hs nodesEnough (radix : ZMod q) linearBase
    dummy first second secondBase accumulators factory initial))

local notation "secondChosen" => PackedPBSDecompositionAccumulatorInputs.secondComparison length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported
local notation "secondSupported" => PackedPBSDecompositionAccumulatorInputs.secondSupported length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported
local notation "firstChosen" => PackedPBSDecompositionAccumulatorInputs.firstComparison length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported
local notation "firstSupported" => PackedPBSDecompositionAccumulatorInputs.firstSupported length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported
local notation "firstLinear" => PackedPBSFirstCanonicalDigits.linearChild (e := 2^lanes) (padding := 0) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first initial (Prod.fst (Prod.fst (Prod.fst before))) firstChosen firstSupported
local notation "firstLinearSupported" => PackedPBSFirstCanonicalDigits.reconstructionSupported (e := 2^lanes) (padding := 0) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first initial (Prod.fst (Prod.fst (Prod.fst before))) firstChosen firstSupported
local notation "secondLinear" => PackedPBSSecondCanonicalDigits.linearChild (e := 2^lanes) (padding := 0) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase initial (Prod.fst before) secondChosen secondSupported
local notation "secondLinearSupported" => PackedPBSSecondCanonicalDigits.reconstructionSupported (e := 2^lanes) (padding := 0) length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase initial (Prod.fst before) secondChosen secondSupported
local notation "originalLoop" => PackedPBSResultAccumulatorSource.originalLoop length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported
local notation "firstScheme" => PackedPBSDecompositionAccumulatorInputs.firstLinearScheme length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported
local notation "secondScheme" => PackedPBSDecompositionAccumulatorInputs.secondLinearScheme length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported
local notation "accScheme" => PackedPBSDecompositionAccumulatorInputs.accumulatorScheme length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported

include length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported in
/-- The selected second comparison is the literal accepted predecessor. -/
theorem second_reached : before.2 = some secondChosen ∧ secondChosen.2.2.1.2.accepted = true := by
  have reached := Classical.choose_spec (PackedPBSAccumulator.reached_accumulator
    length psi primitive family inputs base hs nodesEnough (radix : ZMod q) linearBase
    dummy first second secondBase accumulators factory initial before outcome supported)
  exact ⟨reached.1,reached.2.1⟩

include length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported in
/-- The selected first comparison is the literal accepted predecessor. -/
theorem first_reached : before.1.1.2 = some firstChosen ∧ firstChosen.2.2.1.2.accepted = true := by
  have reached := Classical.choose_spec (PackedPBSSecondReconstruction.reached_reconstruction
    length psi primitive family inputs base hs nodesEnough (radix : ZMod q) linearBase
    dummy first secondBase initial before.1.1 secondLinear secondLinearSupported)
  exact ⟨reached.1,reached.2.1⟩

include length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported in
/-- Identify both original linear returns in the accumulated prefix. -/
theorem linear_reached : before.1.1.1.2 = some firstLinear ∧ before.1.2 = some secondLinear := by
  have firstReached := Classical.choose_spec (PackedPBSFirstComparisons.reached_comparisons
    length psi primitive family inputs base hs nodesEnough (radix : ZMod q) linearBase
    dummy first initial before.1.1.1 firstChosen firstSupported)
  have secondReached := Classical.choose_spec (PackedPBSSecondComparisons.reached_comparisons
    length psi primitive family inputs base hs nodesEnough (radix : ZMod q) linearBase
    dummy first second secondBase initial before.1 secondChosen secondSupported)
  exact ⟨firstReached.1,secondReached.1⟩

include length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported in
/-- Identify the completed original NTT loop at its actual stored position. -/
theorem original_reached : before.1.1.1.1.2 = some originalLoop := by
  exact (Classical.choose_spec (PackedPBSFirstReconstruction.reached_reconstruction
    length psi primitive family inputs base hs nodesEnough (radix : ZMod q) linearBase
    dummy initial before.1.1.1.1 firstLinear firstLinearSupported)).1

/-- The exact nested event used by the native accumulator-prefix bound. The
comparison predicates are instantiated by the original lookup false events. -/
def Risk (capacity : 2^suffix ≤ m*(2^lanes)) (radius : ℕ)
    (accCapacity : 2^accSuffix ≤ accM*(2^lanes)) (accRadius : ℕ)
    (firstFalse : PackedPBSComparisonStage.Outcome first → Prop)
    (secondFalse : PackedPBSSecondComparisons.ComparisonOutcome first second → Prop)
    (completed : Option (PackedPBSAccumulator.AccumulatorOutcome (q := q) (Input := Input) (Cfg := Cfg)
      (Memory := Memory) (AccResponse := AccResponse) (accB := 2^lanes) (accC := cells) (accR := rows)
      (accFront := accFront) (accQueries := accQueries) (accHeight := accHeight) first.heights)) : Prop :=
  (((PackedPBSReconstructionJointBound.Risk length psi primitive family inputs base hs nodesEnough
      (radix : ZMod q) linearBase dummy capacity radius before.1.1.1 ∨
    (∃ compared, before.1.1.2 = some compared ∧ firstFalse compared ∧ compared.2.2.1.2.accepted = true)) ∨
    (∃ compared child, before.1.1.2 = some compared ∧ before.1.2 = some child ∧
      AmbientLinear.OriginalRisk first.heights
        (PackedPBSSecondReconstruction.reconstruction family inputs hs nodesEnough (radix : ZMod q)
          secondBase compared.2.2.1.2.memory) dummy capacity radius child)) ∨
    (∃ compared, before.2 = some compared ∧ secondFalse compared ∧ compared.2.2.1.2.accepted = true)) ∨
    (∃ compared child, before.2 = some compared ∧ completed = some child ∧
      OwnedAmbientAccumulator.OriginalRisk first.heights
        (PackedPBSAccumulator.accumulator family inputs hs accumulators factory compared.2.2.1.2.memory)
        dummy accCapacity accRadius child)

include length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported in
/-- All seven semantic decomposition errors are already in the native
operational event. Acceptance and predecessor identities are derived from support. -/
theorem risk_of_sources
    (capacity : 2^suffix ≤ m*(2^lanes)) (radius : ℕ)
    (accCapacity : 2^accSuffix ≤ accM*(2^lanes)) (accRadius : ℕ)
    (firstFalse : PackedPBSComparisonStage.Outcome first → Prop)
    (secondFalse : PackedPBSSecondComparisons.ComparisonOutcome first second → Prop)
    (error : firstFalse firstChosen ∨
      OwnedLinearSoundness.OriginalRisk firstScheme dummy capacity radius firstLinear ∨
      secondFalse secondChosen ∨
      AmbientLinear.OriginalRisk first.heights secondScheme dummy capacity radius secondLinear ∨
      OwnedAmbientAccumulator.OriginalRisk first.heights accScheme dummy accCapacity accRadius outcome ∨
      OriginalFactorExceptionUnion.OriginalRisk (PackedPBSHadamardNTT.hadamard family hs)
        dummy capacity radius before.1.1.1.1.1 ∨
      NTTLoopProbability.AnyRisk (PackedPBSNTTLoop.factory length psi primitive family base)
        dummy capacity (fun _ => radius) originalLoop.1) :
    Risk length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second
      secondBase accumulators factory before capacity radius accCapacity accRadius firstFalse secondFalse (some outcome) := by
  have secondReached := second_reached length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported
  have firstReached := first_reached length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported
  have linearReached := linear_reached length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported
  have originalReached := original_reached length psi primitive family inputs base hs nodesEnough radix linearBase dummy first second secondBase accumulators factory initial before outcome supported
  rcases error with firstFalseEvent | firstLinearEvent | secondFalseEvent | secondLinearEvent |
    accumulatorEvent | hadamardEvent | nttEvent
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨firstChosen,firstReached.1,firstFalseEvent,firstReached.2⟩)))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨originalLoop,firstLinear,originalReached,linearReached.1,firstLinearEvent⟩))))
  · exact Or.inl (Or.inr ⟨secondChosen,secondReached.1,secondFalseEvent,secondReached.2⟩)
  · exact Or.inl (Or.inl (Or.inr ⟨firstChosen,secondLinear,firstReached.1,linearReached.2,secondLinearEvent⟩))
  · exact Or.inr ⟨secondChosen,outcome,secondReached.1,rfl,accumulatorEvent⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hadamardEvent)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨originalLoop,originalReached,nttEvent⟩)))))

end
end FormalProof4FHE.HasteBoots.PackedPBSDecompositionRiskTransport
