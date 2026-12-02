module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsHidingKernel
public import FormalProof4FHE.HasteBoots.NativeGoldRelationCandidates
@[expose] public section

/-! Kernel for the first-round hiding event of a finished single native
ZeroCheck, parametric in a relation instance
(`NativeGoldRelationCandidates.Candidates`). A witness at a prefix position
for a candidate (shape and factor tables) is a finished run on that shape
inside the program history whose first-reduction stream is first read at that
position, such that the candidate is listed by the instance at the prefix
history and the stream input, with the hiding relation for the candidate. On
the receipt-completed fibre the candidate list, the sent first messages and
the equality points of all witnesses agree, so for each listed candidate the
event is one fixed vector event of the stream.

Claimed: the conditional bound `input bytes * rate` for `Hazard` outside the
receipt coverage and collision events (which every witness excludes), for any
instance with at most `input.length` candidates and any `rate` dominating
`((degree+1)/q)^width` of every witness; persistence of a witness through
continuation. Not claimed: that any accepted verifier run yields a witness;
no bound for the receipt events. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRelationHidingKernel
open NativeGoldRelationCandidates (Member Candidates)
open NativeGoldSingleZeroVerifier (execute initial)
open NativeGoldPackedShape (Shape Admitted)
open NativeGoldPackedZeroWire (Instance First)
open NativeGoldPackedZeroVerifier (Draw Subclaim)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeGoldSingleZeroFrameBounds (Small)
open NativeGoldSingleFirstMeaning (challengeWords)
open NativeGoldPackedFirstReduction (polynomials mixingValue pointValue)
open NativeGoldVectorEventLaw (Collected rows)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (GoldWord)
open NativeFields (Goldilocks)
open NativeTranscript (Transcript Observation)
open NativeTranscriptFraming (Framed)
open CompletedFirstReadKernel (completed)
open InputIndexedOracle (Input World law)
open OracleProgram (Program bind run runPrefix)
open MeasureTheory ProbabilityTheory
noncomputable section

/-- Sent first polynomials minus the honest first polynomials of a source. -/
def difference (shape : Shape) (degree : ℕ) (first : First) (count : first.val.length = shape.width.val)
    (widths : ∀ message ∈ first.val, message.val.length = degree+1) (admitted : Admitted shape)
    (points : List (List GoldWord)) (pointCount : points.length = shape.width.val)
    (pointWidths : ∀ point ∈ points, point.length = shape.numVariables.val-1)
    (table : NativeGoldRelationRecovery.Source shape) :
    Fin shape.width.val → Polynomial Goldilocks :=
  fun component => polynomials shape.width.val degree first count widths component -
    NativeGoldSingleFirstHealing.honest shape admitted points pointCount pointWidths
      (NativeGoldTailSource.roundTables shape.width.val (shape.numVariables.val-1) table) component

theorem difference_congr (shape : Shape) {degree otherDegree : ℕ} {first otherFirst : First}
    (count : first.val.length = shape.width.val) (otherCount : otherFirst.val.length = shape.width.val)
    (widths : ∀ message ∈ first.val, message.val.length = degree+1)
    (otherWidths : ∀ message ∈ otherFirst.val, message.val.length = otherDegree+1)
    (admitted otherAdmitted : Admitted shape) {points otherPoints : List (List GoldWord)}
    (pointCount : points.length = shape.width.val) (otherPointCount : otherPoints.length = shape.width.val)
    (pointWidths : ∀ point ∈ points, point.length = shape.numVariables.val-1)
    (otherPointWidths : ∀ point ∈ otherPoints, point.length = shape.numVariables.val-1)
    (table : NativeGoldRelationRecovery.Source shape)
    (sameDegree : degree = otherDegree) (sameFirst : first = otherFirst) (samePoints : points = otherPoints) :
    difference shape degree first count widths admitted points pointCount pointWidths table =
      difference shape otherDegree otherFirst otherCount otherWidths otherAdmitted otherPoints otherPointCount
        otherPointWidths table := by
  subst sameDegree sameFirst samePoints
  rfl

/-- A finished ZeroCheck on `shape` inside the program history whose
first-reduction stream is first read at `position`, with the hiding relation
for the candidate `table` listed by the instance at the prefix history,
outside the receipt coverage and collision events of the program. -/
structure Witness {A : Type} (program : Program A) (candidates : Candidates) (rate : ENNReal) (position : ℕ)
    (shape : Shape) (table : NativeGoldRelationRecovery.Source shape) (world : World) where
  parent : Transcript
  proof : Instance
  fuel : ℕ
  output : List Subclaim
  finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output
  framed : Framed parent
  small : Small shape
  positive : 0 < shape.width.val
  history : (execute shape proof fuel (initial parent shape proof) world).2.Sublist (run program world).run.2
  draw : Draw
  first : Pair
  claim : List GoldWord
  points : List (List GoldWord)
  facts : NativeGoldSingleFirstData.Facts world shape proof
    (execute shape proof fuel (initial parent shape proof) world).1.inner draw first claim points
  read : ProgramFirstStreamRead.First program world (fieldPhase draw.request).pending.input
  atPosition : read.position = position
  listed : (⟨shape,table⟩ : Member) ∈ candidates (runPrefix position program world).run.2 (fieldPhase draw.request).pending.input
  degree : ℕ
  count : proof.first.val.length = shape.width.val
  widths : ∀ message ∈ proof.first.val, message.val.length = degree+1
  charge : (((degree+1 : ℕ) : ENNReal)/Fintype.card Goldilocks)^shape.width.val ≤ rate
  admitted : Admitted shape
  nonzero : ∃ component, difference shape degree proof.first count widths admitted points facts.equalityCount
    facts.equalityWidths table component ≠ 0
  bounded : ∀ component, (difference shape degree proof.first count widths admitted points facts.equalityCount
    facts.equalityWidths table component).natDegree ≤ degree
  hides : ∀ lane, PackedZeroMixing.RowHides (difference shape degree proof.first count widths admitted points
      facts.equalityCount facts.equalityWidths table)
    (mixingValue shape.width.val
        (execute shape proof fuel (initial parent shape proof) world).1.inner.state.mixing facts.mixingSize lane,
      pointValue shape.width.val (challengeWords shape draw) facts.pointSize lane)
  safe : ¬ProgramReceiptCoverage.Bad program world
  collisionSafe : ¬ProgramReceiptCollision.Bad program world

/-- Some candidate has a witness at the position. -/
def Hazard {A : Type} (program : Program A) (candidates : Candidates) (rate : ENNReal) (position : ℕ) (world : World) : Prop :=
  ∃ member : Member, Nonempty (Witness program candidates rate position member.1 member.2 world)

theorem checked {A : Type} {program : Program A} {candidates : Candidates} {rate : ENNReal} {position : ℕ} {shape : Shape}
    {table : NativeGoldRelationRecovery.Source shape} {world : World}
    (witness : Witness program candidates rate position shape table world) :
    NativeGoldPackedChecks.checkFirst shape witness.proof.first = true := by
  obtain ⟨_,_,begun,_⟩ := NativeGoldSingleZeroReturned.returned witness.parent shape witness.proof witness.fuel world
    witness.output witness.finished
  exact (NativeGoldSingleZeroWire.begin_spec _ _ _ _ _ begun).2.1

/-- On the receipt-completed fibre, another witness for the same candidate
realises the vector event of the reference witness on the reference stream input. -/
theorem fixed {A : Type} {program : Program A} {candidates : Candidates} {rate : ENNReal} {position : ℕ} {shape : Shape}
    {table : NativeGoldRelationRecovery.Source shape} {world other : World}
    (left : Witness program candidates rate position shape table world)
    (right : Witness program candidates rate position shape table other)
    (fiber : (completed program position other).run = (completed program position world).run) :
    Collected (shape.width.val*shape.width.val+shape.width.val)
      (fun values => ∀ lane, PackedZeroMixing.RowHides (difference shape left.degree left.proof.first left.count left.widths
        left.admitted left.points left.facts.equalityCount left.facts.equalityWidths table)
        (rows shape.width.val values lane))
      (fieldPhase left.draw.request).pending.input other := by
  have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other fiber
  have same : (fieldPhase left.draw.request).pending.input = (fieldPhase right.draw.request).pending.input := by
    have first := left.read.selected
    have second := right.read.selected
    rw [left.atPosition] at first
    rw [right.atPosition,old] at second
    exact Option.some.inj (first.symm.trans second)
  have firstEq : left.proof.first = right.proof.first :=
    NativeGoldSingleZeroFirstFixation.first_message_eq left.parent right.parent shape shape left.proof right.proof
      left.fuel right.fuel world other left.small right.small left.framed right.framed (checked left) (checked right)
      left.draw right.draw left.facts.member right.facts.member _ _ left.facts.purpose right.facts.purpose same
  obtain ⟨leftEquality,leftPoints,leftFacts⟩ := NativeGoldSingleEqualityData.initialized left.parent shape left.proof
    left.fuel world left.output left.finished
  obtain ⟨rightEquality,rightPoints,rightFacts⟩ := NativeGoldSingleEqualityData.initialized right.parent shape right.proof
    right.fuel other right.output right.finished
  have leftStored : leftPoints = left.points := (List.cons.inj (leftFacts.stored.symm.trans left.facts.equalities)).1
  have rightStored : rightPoints = right.points := (List.cons.inj (rightFacts.stored.symm.trans right.facts.equalities)).1
  have atFirst : (completed program left.read.position other).run = (completed program left.read.position world).run := by
    rw [left.atPosition]
    exact fiber
  have values := (NativeGoldSingleZeroFirstFixation.equality_on_fiber program left.parent right.parent shape shape
    left.proof right.proof left.fuel right.fuel world other left.small right.small left.framed right.framed
    left.history right.history left.output right.output left.finished right.finished leftEquality rightEquality
    left.draw right.draw leftFacts.member rightFacts.member left.facts.member right.facts.member
    leftFacts.header.1 rightFacts.header.1 left.facts.purpose right.facts.purpose same left.read atFirst
    left.safe right.safe).resolve_right left.collisionSafe
  have pointsEq : right.points = left.points := by
    rw [← leftStored,← rightStored,leftFacts.drawn,rightFacts.drawn,values]
  have degreeEq : right.degree = left.degree := by
    obtain ⟨message,member⟩ := List.exists_mem_of_length_pos (l := left.proof.first.val) (by
      rw [left.count]
      exact left.positive)
    have leftSize := left.widths message member
    have rightSize := right.widths message (firstEq ▸ member)
    omega
  have differenceEq := difference_congr shape right.count left.count right.widths left.widths right.admitted left.admitted
    right.facts.equalityCount left.facts.equalityCount right.facts.equalityWidths left.facts.equalityWidths table
    degreeEq firstEq.symm pointsEq
  have collected := NativeGoldSingleZeroFirstFixation.hiding_collected other shape right.proof _ right.draw right.first
    right.claim right.points right.facts _ right.hides
  rw [differenceEq,← same] at collected
  exact collected

/-- For a fixed candidate the witnesses of a receipt-completed fibre have
conditional probability at most `rate`. -/
theorem keyed {A : Type} (program : Program A) (candidates : Candidates) (rate : ENNReal) (position : ℕ) (shape : Shape)
    (table : NativeGoldRelationRecovery.Source shape) (world : World) :
    (law[|{other | (completed program position other).run = (completed program position world).run}])
      {other | Nonempty (Witness program candidates rate position shape table other)} ≤ rate := by
  have replay : ObservationReplay.Replayable (completed program position) :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  by_cases hit : ∃ base, (completed program position base).run = (completed program position world).run ∧
      Nonempty (Witness program candidates rate position shape table base)
  · obtain ⟨base,baseEq,⟨left⟩⟩ := hit
    have fibers : {other | (completed program position other).run = (completed program position world).run} =
        {other | (completed program position other).run = (completed program position base).run} := by
      rw [baseEq]
    rw [fibers]
    obtain ⟨frames,encoded,_⟩ := NativeTranscriptFraming.of_extension left.framed
      (NativeGoldSingleZeroTranscriptExtension.draw_request_pending_extension left.parent shape left.proof left.fuel base
        left.small left.draw left.facts.member)
    have bound := NativeGoldVectorEventLaw.conditional program base _ left.read frames encoded _
      (fun values => ∀ lane, PackedZeroMixing.RowHides (difference shape left.degree left.proof.first left.count left.widths
        left.admitted left.points left.facts.equalityCount left.facts.equalityWidths table)
        (rows shape.width.val values lane))
      (fun other => Nonempty (Witness program candidates rate position shape table other)) (by
        rintro other inside ⟨right⟩
        rw [left.atPosition] at inside
        exact fixed left right inside)
    rw [left.atPosition] at bound
    apply bound.trans
    exact (NativeGoldVectorEventLaw.hiding_bound _ left.degree _ left.nonzero left.bounded).trans left.charge
  · have empty := FactorPosteriorMismatch.conditional_mono replay world
      (fun other => Nonempty (Witness program candidates rate position shape table other)) (fun _ => False) (by
        intro other inside occurred
        exact hit ⟨other,inside,occurred⟩)
    simp only [Set.ofPred_false,measure_empty] at empty
    exact empty.trans zero_le

/-- The hazard at a position is charged to the bytes of the stream input first
read there. -/
theorem conditional {A : Type} (program : Program A) (candidates : Candidates)
    (size : ∀ history input, (candidates history input).length ≤ input.length) (rate : ENNReal) (position : ℕ) (world : World) :
    (law[|{other | (completed program position other).run = (completed program position world).run}])
      {other | Hazard program candidates rate position other} ≤
        CompletedFirstReadKernel.score rate (runPrefix position program world).run := by
  have replay : ObservationReplay.Replayable (completed program position) :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  unfold CompletedFirstReadKernel.score ScalarEquationWork.selectedBytes
  cases selected : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run with
  | none =>
    have empty := FactorPosteriorMismatch.conditional_mono replay world (Hazard program candidates rate position) (fun _ => False) (by
      rintro other inside ⟨member,⟨right⟩⟩
      have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other inside
      have read := right.read.selected
      rw [right.atPosition,old,selected] at read
      cases read)
    simp only [Set.ofPred_false,measure_empty] at empty
    exact empty.trans zero_le
  | some input =>
    apply (FactorPosteriorMismatch.conditional_mono replay world (Hazard program candidates rate position)
      (fun other => ∃ member ∈ candidates (runPrefix position program world).run.2 input,
        Nonempty (Witness program candidates rate position member.1 member.2 other)) (by
        rintro other inside ⟨member,⟨right⟩⟩
        have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other inside
        have read := right.read.selected
        rw [right.atPosition,old,selected] at read
        cases Option.some.inj read
        have listed := right.listed
        rw [congrArg Prod.snd old] at listed
        exact ⟨member,listed,⟨right⟩⟩)).trans
    apply (ConstructedGoldPbsHidingKernel.list_bound _ rate _ _
      (fun member _ => keyed program candidates rate position member.1 member.2 world)).trans
    exact mul_le_mul' (Nat.cast_le.mpr (size _ input)) le_rfl

/-- A witness persists through continuation when the continued program avoids
the receipt events. -/
theorem continued {A B : Type} {program : Program A} {candidates : Candidates} {rate : ENNReal} {position : ℕ} {shape : Shape}
    {table : NativeGoldRelationRecovery.Source shape} {world : World}
    (witness : Witness program candidates rate position shape table world) (next : A → Program B)
    (safe : ¬ProgramReceiptCoverage.Bad (bind program next) world)
    (collisionSafe : ¬ProgramReceiptCollision.Bad (bind program next) world) :
    Nonempty (Witness (bind program next) candidates rate position shape table world) := by
  have active := witness.read.active
  rw [witness.atPosition] at active
  have same : (runPrefix position (bind program next) world).run.2 = (runPrefix position program world).run.2 :=
    congrArg Prod.snd (ProgramContinuationPrefix.active_bind program next position world _ active)
  have included : (run program world).run.2.Sublist (run (bind program next) world).run.2 := by
    rw [OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  exact ⟨{
    parent := witness.parent
    proof := witness.proof
    fuel := witness.fuel
    output := witness.output
    finished := witness.finished
    framed := witness.framed
    small := witness.small
    positive := witness.positive
    history := witness.history.trans included
    draw := witness.draw
    first := witness.first
    claim := witness.claim
    points := witness.points
    facts := witness.facts
    read := ProgramContinuationPrefix.first witness.read next
    atPosition := witness.atPosition
    listed := by rw [same]; exact witness.listed
    degree := witness.degree
    count := witness.count
    widths := witness.widths
    charge := witness.charge
    admitted := witness.admitted
    nonzero := witness.nonzero
    bounded := witness.bounded
    hides := witness.hides
    safe := safe
    collisionSafe := collisionSafe }⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldRelationHidingKernel
