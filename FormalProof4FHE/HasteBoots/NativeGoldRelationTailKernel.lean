module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsTailKernel
public import FormalProof4FHE.HasteBoots.NativeGoldRelationHidingKernel
@[expose] public section

/-! Kernel for the tail-round root event of a finished single native
ZeroCheck, parametric in a relation instance
(`NativeGoldRelationCandidates.Candidates`). A witness at a prefix position
for a candidate (shape and factor tables) and a tail round is a finished run
on that shape inside the program history whose stream of that round is first
read at that position, such that the candidate is listed by the instance at
the prefix history and the stream input, with the root relation for the
candidate. On the receipt-completed fibre the candidate list, the sent round
message, the earlier round challenges, the first reduction and the equality
points of all witnesses agree, so for each listed candidate and round the
event is one fixed root event of the stream.

Claimed: the conditional bound `input bytes * (rounds * roundRate)` for
`Hazard` outside the receipt coverage and collision events (which every
witness excludes), for any instance with at most `input.length` candidates,
any `rounds` bounding the number of tail rounds of every witness and any
`roundRate` dominating `(degree/q)^width` of every witness; persistence of a
witness through continuation. Not claimed: that any accepted verifier run
yields a witness; no bound for the receipt events. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRelationTailKernel
open NativeGoldRelationCandidates (Member Candidates)
open ConstructedGoldPbsHidingKernel (list_bound)
open NativeGoldSingleZeroRoundFixation (difference)
open NativeGoldSingleZeroVerifier (execute initial certificate)
open NativeGoldPackedShape (Shape Admitted)
open NativeGoldPackedZeroWire (Instance Row)
open NativeGoldPackedZeroVerifier (Draw Subclaim CompletedRound)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeGoldSingleZeroFrameBounds (Small)
open NativeGoldPackedTerminalMeaning (fieldVector)
open NativeGoldSingleFirstTailSource (reduced)
open NativeGoldVectorEventLaw (Collected)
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

/-- A finished ZeroCheck on `shape` inside the program history whose stream of
tail round `round` is first read at `position`, with the root relation for
the candidate `table` listed by the instance at the prefix history, outside
the receipt coverage and collision events of the program. -/
structure Witness {A : Type} (program : Program A) (candidates : Candidates) (rounds : ℕ) (roundRate : ENNReal)
    (position : ℕ) (shape : Shape) (table : NativeGoldRelationRecovery.Source shape) (round : ℕ) (world : World) where
  parent : Transcript
  proof : Instance
  fuel : ℕ
  output : List Subclaim
  finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output
  framed : Framed parent
  small : Small shape
  inRange : shape.numVariables.val-1 ≤ rounds
  history : (execute shape proof fuel (initial parent shape proof) world).2.Sublist (run program world).run.2
  draw : Draw
  first : Pair
  claim : List GoldWord
  points : List (List GoldWord)
  facts : NativeGoldSingleFirstData.Facts world shape proof
    (execute shape proof fuel (initial parent shape proof) world).1.inner draw first claim points
  front : List CompletedRound
  entry : CompletedRound
  later : List CompletedRound
  ordered : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds = front++entry::later
  atRound : front.length = round
  message : Row
  prior : List GoldWord
  next : List GoldWord
  roundFacts : NativeGoldSingleRoundData.Facts shape proof front.length entry message prior next
  read : ProgramFirstStreamRead.First program world (fieldPhase entry.draw.request).pending.input
  atPosition : read.position = position
  listed : (⟨shape,table⟩ : Member) ∈
    candidates (runPrefix position program world).run.2 (fieldPhase entry.draw.request).pending.input
  degree : ℕ
  messageSize : message.val.length = degree+1
  charge : ((degree : ENNReal)/Fintype.card Goldilocks)^shape.width.val ≤ roundRate
  admitted : Admitted shape
  nonzero : difference shape degree message messageSize admitted (front.map CompletedRound.pair) later.length
    (reduced world shape proof (execute shape proof fuel (initial parent shape proof) world).1.inner
      draw first claim points facts table) ≠ 0
  bounded : (difference shape degree message messageSize admitted (front.map CompletedRound.pair) later.length
    (reduced world shape proof (execute shape proof fuel (initial parent shape proof) world).1.inner
      draw first claim points facts table)).natDegree ≤ degree
  roots : ∀ lane, (difference shape degree message messageSize admitted (front.map CompletedRound.pair) later.length
    (reduced world shape proof (execute shape proof fuel (initial parent shape proof) world).1.inner
      draw first claim points facts table)).eval
        (fieldVector shape.width.val entry.challenges roundFacts.sampleSize lane) = 0
  safe : ¬ProgramReceiptCoverage.Bad program world
  collisionSafe : ¬ProgramReceiptCollision.Bad program world

/-- Some candidate and tail round have a witness at the position. -/
def Hazard {A : Type} (program : Program A) (candidates : Candidates) (rounds : ℕ) (roundRate : ENNReal) (position : ℕ)
    (world : World) : Prop :=
  ∃ (member : Member) (round : ℕ),
    Nonempty (Witness program candidates rounds roundRate position member.1 member.2 round world)

variable {A : Type} {program : Program A} {candidates : Candidates} {rounds : ℕ} {roundRate : ENNReal} {position : ℕ}
  {shape : Shape} {table : NativeGoldRelationRecovery.Source shape} {round : ℕ} {world : World}

theorem found (witness : Witness program candidates rounds roundRate position shape table round world) :
    (execute shape witness.proof witness.fuel (initial witness.parent shape witness.proof) world).1.inner.rounds[round]? =
      some witness.entry := by
  have located (index : ℕ) (equal : witness.front.length = index) :
      (witness.front++witness.entry::witness.later)[index]? = some witness.entry := by
    subst equal
    simp
  rw [witness.ordered]
  exact located round witness.atRound

theorem round_valid (witness : Witness program candidates rounds roundRate position shape table round world) :
    NativeGoldPackedZeroProgress.RoundValid (certificate witness.proof) shape.width.val round witness.entry ∧
      NativeGoldPackedZeroFieldInvariant.DrawValid world witness.entry.draw :=
  have valid := NativeGoldSingleZeroReturned.completed_round witness.parent shape witness.proof witness.fuel world
    witness.output witness.finished round witness.entry (found witness)
  ⟨valid.1,valid.2.1⟩

theorem member (witness : Witness program candidates rounds roundRate position shape table round world) :
    witness.entry.draw ∈
      (execute shape witness.proof witness.fuel (initial witness.parent shape witness.proof) world).1.inner.draws :=
  List.mem_of_getElem? (NativeGoldSingleZeroRoundFixation.round_at witness.parent shape witness.proof witness.fuel world
    witness.output witness.finished round witness.entry (found witness))

theorem head (witness : Witness program candidates rounds roundRate position shape table round world) :
    witness.entry.packet.messages.val.head? = some witness.message := by
  rw [witness.roundFacts.packet]
  rfl

/-- The sent round message of a small shape fits the native round frame. -/
theorem message_small (witness : Witness program candidates rounds roundRate position shape table round world) :
    witness.message.val.length ≤ 7176 := by
  have bound := NativeGoldSingleZeroRoundFixation.message_length_le witness.parent shape witness.proof witness.fuel world
    witness.output witness.finished witness.front.length witness.entry witness.message witness.prior witness.next
    witness.roundFacts 1024 witness.small.2.2
  have width := witness.small.1
  have scaled : (2*shape.width.val-1)*(1024+1) ≤ 7*(1024+1) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem round_count (witness : Witness program candidates rounds roundRate position shape table round world) :
    witness.front.length+witness.later.length+1 = shape.numVariables.val-1 := by
  have count := NativeGoldSingleFirstTailSource.round_count witness.parent shape witness.proof witness.fuel world
    witness.output witness.finished witness.draw witness.first witness.claim witness.points witness.facts
  rw [witness.ordered] at count
  simp only [List.length_append,List.length_cons] at count
  omega

theorem round_lt (witness : Witness program candidates rounds roundRate position shape table round world) : round < rounds := by
  have count := round_count witness
  have index := witness.atRound
  have range := witness.inRange
  omega

/-- On the receipt-completed fibre, another witness for the same candidate and
round realises the root event of the reference witness on the reference
stream input. -/
theorem fixed {other : World} (left : Witness program candidates rounds roundRate position shape table round world)
    (right : Witness program candidates rounds roundRate position shape table round other)
    (fiber : (completed program position other).run = (completed program position world).run) :
    Collected shape.width.val
      (fun values => ∀ lane, (difference shape left.degree left.message left.messageSize left.admitted
        (left.front.map CompletedRound.pair) left.later.length
        (reduced world shape left.proof
          (execute shape left.proof left.fuel (initial left.parent shape left.proof) world).1.inner
          left.draw left.first left.claim left.points left.facts table)).eval (values lane) = 0)
      (fieldPhase left.entry.draw.request).pending.input other := by
  have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other fiber
  have same : (fieldPhase left.entry.draw.request).pending.input = (fieldPhase right.entry.draw.request).pending.input := by
    have first := left.read.selected
    have second := right.read.selected
    rw [left.atPosition] at first
    rw [right.atPosition,old] at second
    exact Option.some.inj (first.symm.trans second)
  have atFirst : (completed program left.read.position other).run = (completed program left.read.position world).run := by
    rw [left.atPosition]
    exact fiber
  have messageEq : left.message = right.message :=
    NativeGoldSingleZeroRoundFixation.round_message_eq left.parent right.parent shape shape left.proof right.proof
      left.fuel right.fuel world other left.small right.small left.framed right.framed
      left.entry.draw right.entry.draw (member left) (member right) _ _ _ _ (round_valid left).1.purpose (round_valid right).1.purpose
      left.message right.message (head left) (head right) (message_small left) (message_small right) same
  have prefixEq := (NativeGoldSingleZeroReturned.completed_round_prefix_on_fiber program left.parent right.parent shape
    shape left.proof right.proof left.fuel right.fuel world other left.small right.small
    left.framed right.framed left.history right.history left.output right.output left.finished right.finished
    round left.entry right.entry (found left) (found right) same left.read atFirst left.safe right.safe).resolve_right
    left.collisionSafe
  have pairsEq : right.front.map CompletedRound.pair = left.front.map CompletedRound.pair := by
    rw [left.ordered,right.ordered,List.take_left' left.atRound,List.take_left' right.atRound] at prefixEq
    exact prefixEq.symm
  have reduction := (NativeGoldSingleZeroReturned.first_reduction_on_tail_fiber program left.parent right.parent shape
    shape left.proof right.proof left.fuel right.fuel world other left.small right.small
    left.framed right.framed left.history right.history left.output right.output left.finished right.finished
    round left.entry right.entry (found left) (found right) same left.read atFirst rfl left.safe right.safe).resolve_right
    left.collisionSafe
  have firstEq : right.first = left.first :=
    Option.some.inj (right.facts.firstAt.symm.trans (reduction.1.symm.trans left.facts.firstAt))
  obtain ⟨leftEquality,leftPoints,leftFacts⟩ := NativeGoldSingleEqualityData.initialized left.parent shape left.proof
    left.fuel world left.output left.finished
  obtain ⟨rightEquality,rightPoints,rightFacts⟩ := NativeGoldSingleEqualityData.initialized right.parent shape right.proof
    right.fuel other right.output right.finished
  have leftStored : leftPoints = left.points := (List.cons.inj (leftFacts.stored.symm.trans left.facts.equalities)).1
  have rightStored : rightPoints = right.points := (List.cons.inj (rightFacts.stored.symm.trans right.facts.equalities)).1
  have values := (NativeGoldSingleZeroRoundFixation.equality_on_tail_fiber program left.parent right.parent shape
    shape left.proof right.proof left.fuel right.fuel world other left.small right.small
    left.framed right.framed left.history right.history left.output right.output left.finished right.finished
    leftEquality rightEquality leftFacts.member rightFacts.member leftFacts.header.1 rightFacts.header.1
    round left.entry right.entry (found left) (found right) same left.read atFirst left.safe right.safe).resolve_right
    left.collisionSafe
  have pointsEq : right.points = left.points := by
    rw [← leftStored,← rightStored,leftFacts.drawn,rightFacts.drawn,values]
  have degreeEq : right.degree = left.degree := by
    have leftSize := left.messageSize
    have rightSize := right.messageSize
    rw [← messageEq] at rightSize
    omega
  have laterEq : right.later.length = left.later.length := by
    have leftCount := round_count left
    have rightCount := round_count right
    have leftIndex := left.atRound
    have rightIndex := right.atRound
    omega
  have sourceEq := NativeGoldSingleZeroRoundFixation.reduced_congr other world shape right.proof left.proof
    (execute shape right.proof right.fuel (initial right.parent shape right.proof) other).1.inner
    (execute shape left.proof left.fuel (initial left.parent shape left.proof) world).1.inner
    right.draw left.draw right.claim left.claim right.facts left.facts (source := table) (otherSource := table)
    firstEq pointsEq reduction.2.symm rfl
  have differenceEq := NativeGoldSingleZeroRoundFixation.difference_congr shape right.messageSize left.messageSize
    right.admitted left.admitted degreeEq messageEq.symm pairsEq laterEq sourceEq
  have collected := NativeGoldSingleZeroRoundFixation.root_collected other shape.width.val (certificate right.proof)
    round right.entry (round_valid right).1 (round_valid right).2 right.roundFacts.sampleSize _ right.roots
  rw [differenceEq,← same] at collected
  exact collected

/-- For a fixed candidate and round the witnesses of a receipt-completed fibre
have conditional probability at most `roundRate`. -/
theorem keyed (program : Program A) (candidates : Candidates) (rounds : ℕ) (roundRate : ENNReal) (position : ℕ)
    (shape : Shape) (table : NativeGoldRelationRecovery.Source shape) (round : ℕ) (world : World) :
    (law[|{other | (completed program position other).run = (completed program position world).run}])
      {other | Nonempty (Witness program candidates rounds roundRate position shape table round other)} ≤ roundRate := by
  have replay : ObservationReplay.Replayable (completed program position) :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  by_cases hit : ∃ base, (completed program position base).run = (completed program position world).run ∧
      Nonempty (Witness program candidates rounds roundRate position shape table round base)
  · obtain ⟨base,baseEq,⟨left⟩⟩ := hit
    have fibers : {other | (completed program position other).run = (completed program position world).run} =
        {other | (completed program position other).run = (completed program position base).run} := by
      rw [baseEq]
    rw [fibers]
    obtain ⟨frames,encoded,_⟩ := NativeTranscriptFraming.of_extension left.framed
      (NativeGoldSingleZeroTranscriptExtension.draw_request_pending_extension left.parent shape left.proof left.fuel base
        left.small left.entry.draw (member left))
    have bound := NativeGoldVectorEventLaw.conditional program base _ left.read frames encoded _
      (fun values => ∀ lane, (difference shape left.degree left.message left.messageSize left.admitted
        (left.front.map CompletedRound.pair) left.later.length
        (reduced base shape left.proof
          (execute shape left.proof left.fuel (initial left.parent shape left.proof) base).1.inner
          left.draw left.first left.claim left.points left.facts table)).eval (values lane) = 0)
      (fun other => Nonempty (Witness program candidates rounds roundRate position shape table round other)) (by
        rintro other inside ⟨right⟩
        rw [left.atPosition] at inside
        exact fixed left right inside)
    rw [left.atPosition] at bound
    apply bound.trans
    exact (NativeGoldVectorEventLaw.roots_bound _ left.degree _ left.nonzero left.bounded).trans left.charge
  · have empty := FactorPosteriorMismatch.conditional_mono replay world
      (fun other => Nonempty (Witness program candidates rounds roundRate position shape table round other)) (fun _ => False) (by
        intro other inside occurred
        exact hit ⟨other,inside,occurred⟩)
    simp only [Set.ofPred_false,measure_empty] at empty
    exact empty.trans zero_le

/-- The hazard at a position is charged to the bytes of the stream input first
read there. -/
theorem conditional (program : Program A) (candidates : Candidates)
    (size : ∀ history input, (candidates history input).length ≤ input.length) (rounds : ℕ) (roundRate : ENNReal)
    (position : ℕ) (world : World) :
    (law[|{other | (completed program position other).run = (completed program position world).run}])
      {other | Hazard program candidates rounds roundRate position other} ≤
        CompletedFirstReadKernel.score (rounds*roundRate) (runPrefix position program world).run := by
  have replay : ObservationReplay.Replayable (completed program position) :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  unfold CompletedFirstReadKernel.score ScalarEquationWork.selectedBytes
  cases selected : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run with
  | none =>
    have empty := FactorPosteriorMismatch.conditional_mono replay world (Hazard program candidates rounds roundRate position)
      (fun _ => False) (by
      rintro other inside ⟨member,round,⟨right⟩⟩
      have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other inside
      have read := right.read.selected
      rw [right.atPosition,old,selected] at read
      cases read)
    simp only [Set.ofPred_false,measure_empty] at empty
    exact empty.trans zero_le
  | some input =>
    apply (FactorPosteriorMismatch.conditional_mono replay world (Hazard program candidates rounds roundRate position)
      (fun other => ∃ member ∈ candidates (runPrefix position program world).run.2 input, ∃ round ∈ List.range rounds,
        Nonempty (Witness program candidates rounds roundRate position member.1 member.2 round other)) (by
        rintro other inside ⟨member,round,⟨right⟩⟩
        have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other inside
        have read := right.read.selected
        rw [right.atPosition,old,selected] at read
        cases Option.some.inj read
        have listed := right.listed
        rw [congrArg Prod.snd old] at listed
        exact ⟨member,listed,round,List.mem_range.mpr (round_lt right),⟨right⟩⟩)).trans
    have each (member : Member) :
        (law[|{other | (completed program position other).run = (completed program position world).run}])
          {other | ∃ round ∈ List.range rounds,
            Nonempty (Witness program candidates rounds roundRate position member.1 member.2 round other)} ≤
          rounds*roundRate := by
      apply (list_bound _ roundRate (List.range rounds) _
        (fun round _ => keyed program candidates rounds roundRate position member.1 member.2 round world)).trans
      rw [List.length_range]
    apply (list_bound _ (rounds*roundRate) _ _ (fun member _ => each member)).trans
    exact mul_le_mul' (Nat.cast_le.mpr (size _ input)) le_rfl

/-- A witness persists through continuation when the continued program avoids
the receipt events. -/
theorem continued {B : Type} (witness : Witness program candidates rounds roundRate position shape table round world)
    (next : A → Program B) (safe : ¬ProgramReceiptCoverage.Bad (bind program next) world)
    (collisionSafe : ¬ProgramReceiptCollision.Bad (bind program next) world) :
    Nonempty (Witness (bind program next) candidates rounds roundRate position shape table round world) := by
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
    inRange := witness.inRange
    history := witness.history.trans included
    draw := witness.draw
    first := witness.first
    claim := witness.claim
    points := witness.points
    facts := witness.facts
    front := witness.front
    entry := witness.entry
    later := witness.later
    ordered := witness.ordered
    atRound := witness.atRound
    message := witness.message
    prior := witness.prior
    next := witness.next
    roundFacts := witness.roundFacts
    read := ProgramContinuationPrefix.first witness.read next
    atPosition := witness.atPosition
    listed := by rw [same]; exact witness.listed
    degree := witness.degree
    messageSize := witness.messageSize
    charge := witness.charge
    admitted := witness.admitted
    nonzero := witness.nonzero
    bounded := witness.bounded
    roots := witness.roots
    safe := safe
    collisionSafe := collisionSafe }⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldRelationTailKernel
