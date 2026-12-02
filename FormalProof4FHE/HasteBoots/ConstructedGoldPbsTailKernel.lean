module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsHidingKernel
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroRoundFixation
@[expose] public section

/-! Kernel for the tail-round root event of a finished single native ZeroCheck
on the final-coefficient shape of a role bundle. A witness at a prefix
position, for a source key and a tail-round index, is a finished run inside the
program history whose stream of that tail round is first read at that
position, together with the public tables decoded from the stream input and
the root relation: every lane challenge of the round is a root of the nonzero
difference between the sent round polynomial and the honest round polynomial
of the candidate source selected by the prefix history. On the
receipt-completed fibre, the sent round message, the earlier round pairs, the
first pair, the mixing words, the equality points, the tables and the
candidate source of all witnesses with the same key and round agree, so the
event is one fixed root event of the stream.

Claimed: the conditional bound `input bytes * 8 * (21/q)^4` for `Hazard`
outside the receipt coverage and collision events (which every witness
excludes), where `8` counts the tail rounds and `21` bounds the degree of a
sent round message, and persistence of a witness through continuation. Not
claimed: that any accepted verifier run yields a witness; no bound for the
receipt events. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsTailKernel
open ConstructedGoldPbsAlgebraicWork (parameters stage back)
open ConstructedGoldPbsHidingKernel (candidate stage_small stage_width list_bound)
open NativeGoldSingleZeroRoundFixation (difference)
open ClassicalGoldRoleBundle (Bundle)
open NativeGoldSingleZeroVerifier (execute initial certificate)
open NativeGoldPackedShape (Admitted)
open NativeGoldPackedZeroWire (Instance Row)
open NativeGoldPackedZeroVerifier (Draw Subclaim CompletedRound)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeGoldPackedTerminalMeaning (fieldVector)
open NativeGoldSingleFirstTailSource (reduced)
open NativeGoldKeySwitchTableDecoder (decodeTables)
open NativeGoldVectorEventLaw (Collected)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (GoldWord)
open NativeFields (Goldilocks)
open NativeTranscript (Transcript Observation)
open NativeTranscriptFraming (Framed)
open NativeRootMessage (Digest)
open CompletedFirstReadKernel (completed)
open InputIndexedOracle (Input World law)
open OracleProgram (Program bind run runPrefix)
open MeasureTheory ProbabilityTheory
noncomputable section

theorem stage_arity (bundle : Bundle) : NativeGoldPackedShape.maxArity (stage bundle) ≤ 2 := by
  change max 2 (max 1 0) ≤ 2
  decide

theorem stage_variables (bundle : Bundle) : (stage bundle).numVariables.val = 9 :=
  (ClassicalGoldRoleBundle.stage_geometry bundle .finalCoefficients).1

/-- A finished final-coefficient ZeroCheck inside the program history whose
stream of tail round `round` is first read at `position`, with the root
relation for the candidate source of `key` selected by the prefix history,
outside the receipt coverage and collision events of the program. -/
structure Witness {A : Type} (program : Program A) (bundle : Bundle) (dummy : Digest) (position : ℕ)
    (key : Digest × Digest) (round : ℕ) (world : World) where
  parent : Transcript
  proof : Instance
  fuel : ℕ
  output : List Subclaim
  finished : (execute (stage bundle) proof fuel (initial parent (stage bundle) proof) world).1.inner.control = .finished output
  framed : Framed parent
  history : (execute (stage bundle) proof fuel (initial parent (stage bundle) proof) world).2.Sublist (run program world).run.2
  draw : Draw
  first : Pair
  claim : List GoldWord
  points : List (List GoldWord)
  facts : NativeGoldSingleFirstData.Facts world (stage bundle) proof
    (execute (stage bundle) proof fuel (initial parent (stage bundle) proof) world).1.inner draw first claim points
  front : List CompletedRound
  entry : CompletedRound
  later : List CompletedRound
  ordered : (execute (stage bundle) proof fuel (initial parent (stage bundle) proof) world).1.inner.rounds = front++entry::later
  atRound : front.length = round
  message : Row
  prior : List GoldWord
  next : List GoldWord
  roundFacts : NativeGoldSingleRoundData.Facts (stage bundle) proof front.length entry message prior next
  read : ProgramFirstStreamRead.First program world (fieldPhase entry.draw.request).pending.input
  atPosition : read.position = position
  mentioned : key ∈ NativeParentLedger.direct (fieldPhase entry.draw.request).pending.input
  tables : List GoldWord × List GoldWord
  decoded : decodeTables (fieldPhase entry.draw.request).pending.input = some tables
  length : (parameters bundle).code.messageLength.val = 2^back bundle
  degree : ℕ
  messageSize : message.val.length = degree+1
  admitted : Admitted (stage bundle)
  nonzero : difference (stage bundle) degree message messageSize admitted (front.map CompletedRound.pair) later.length
    (reduced world (stage bundle) proof (execute (stage bundle) proof fuel (initial parent (stage bundle) proof) world).1.inner
      draw first claim points facts (candidate bundle dummy length (runPrefix position program world).run.2 key tables)) ≠ 0
  bounded : (difference (stage bundle) degree message messageSize admitted (front.map CompletedRound.pair) later.length
    (reduced world (stage bundle) proof (execute (stage bundle) proof fuel (initial parent (stage bundle) proof) world).1.inner
      draw first claim points facts (candidate bundle dummy length (runPrefix position program world).run.2 key tables))).natDegree ≤
        degree
  roots : ∀ lane, (difference (stage bundle) degree message messageSize admitted (front.map CompletedRound.pair) later.length
    (reduced world (stage bundle) proof (execute (stage bundle) proof fuel (initial parent (stage bundle) proof) world).1.inner
      draw first claim points facts (candidate bundle dummy length (runPrefix position program world).run.2 key tables))).eval
        (fieldVector (stage bundle).width.val entry.challenges roundFacts.sampleSize lane) = 0
  safe : ¬ProgramReceiptCoverage.Bad program world
  collisionSafe : ¬ProgramReceiptCollision.Bad program world

/-- Some source key and tail round have a witness at the position. -/
def Hazard {A : Type} (program : Program A) (bundle : Bundle) (dummy : Digest) (position : ℕ) (world : World) : Prop :=
  ∃ key round, Nonempty (Witness program bundle dummy position key round world)

/-- `(21/q)^4`: four lanes, round-message degree at most twenty-one. -/
def roundRate : ENNReal := ((21 : ENNReal)/Fintype.card Goldilocks)^4

/-- `8*(21/q)^4`: eight tail rounds. -/
def rate : ENNReal := 8*roundRate

theorem rate_le : rate ≤ 1/(2 : ENNReal)^235 := by
  have bound : (8 : NNReal)*((21 : NNReal)/Fintype.card Goldilocks)^4 ≤ (1 : NNReal)/2^235 := by
    rw [← NNReal.coe_le_coe]
    norm_num [NativeFields.goldilocks_card,NativeFields.goldilocksModulus]
  have cast := ENNReal.coe_le_coe.mpr bound
  push_cast [ENNReal.coe_div] at cast
  exact cast

variable {A : Type} {program : Program A} {bundle : Bundle} {dummy : Digest} {position : ℕ} {key : Digest × Digest}
  {round : ℕ} {world : World}

theorem found (witness : Witness program bundle dummy position key round world) :
    (execute (stage bundle) witness.proof witness.fuel (initial witness.parent (stage bundle) witness.proof) world).1.inner.rounds[round]? =
      some witness.entry := by
  have located (index : ℕ) (equal : witness.front.length = index) :
      (witness.front++witness.entry::witness.later)[index]? = some witness.entry := by
    subst equal
    simp
  rw [witness.ordered]
  exact located round witness.atRound

theorem round_valid (witness : Witness program bundle dummy position key round world) :
    NativeGoldPackedZeroProgress.RoundValid (certificate witness.proof) (stage bundle).width.val round witness.entry ∧
      NativeGoldPackedZeroFieldInvariant.DrawValid world witness.entry.draw :=
  have valid := NativeGoldSingleZeroReturned.completed_round witness.parent (stage bundle) witness.proof witness.fuel world
    witness.output witness.finished round witness.entry (found witness)
  ⟨valid.1,valid.2.1⟩

theorem member (witness : Witness program bundle dummy position key round world) :
    witness.entry.draw ∈
      (execute (stage bundle) witness.proof witness.fuel (initial witness.parent (stage bundle) witness.proof) world).1.inner.draws :=
  List.mem_of_getElem? (NativeGoldSingleZeroRoundFixation.round_at witness.parent (stage bundle) witness.proof witness.fuel world
    witness.output witness.finished round witness.entry (found witness))

theorem head (witness : Witness program bundle dummy position key round world) :
    witness.entry.packet.messages.val.head? = some witness.message := by
  rw [witness.roundFacts.packet]
  rfl

/-- The sent round message has at most twenty-two words. -/
theorem message_small (witness : Witness program bundle dummy position key round world) :
    witness.message.val.length ≤ 22 := by
  have bound := NativeGoldSingleZeroRoundFixation.message_length_le witness.parent (stage bundle) witness.proof witness.fuel world
    witness.output witness.finished witness.front.length witness.entry witness.message witness.prior witness.next
    witness.roundFacts 2 (stage_arity bundle)
  rw [stage_width bundle] at bound
  exact bound

theorem degree_small (witness : Witness program bundle dummy position key round world) : witness.degree ≤ 21 := by
  have small := message_small witness
  have size := witness.messageSize
  omega

/-- The tail has eight rounds. -/
theorem round_count (witness : Witness program bundle dummy position key round world) :
    witness.front.length+witness.later.length+1 = 8 := by
  have count := NativeGoldSingleFirstTailSource.round_count witness.parent (stage bundle) witness.proof witness.fuel world
    witness.output witness.finished witness.draw witness.first witness.claim witness.points witness.facts
  rw [witness.ordered,stage_variables bundle] at count
  simp only [List.length_append,List.length_cons] at count
  omega

theorem round_lt (witness : Witness program bundle dummy position key round world) : round < 8 := by
  have count := round_count witness
  have index := witness.atRound
  omega

/-- On the receipt-completed fibre, another witness with the same key and
round realises the root event of the reference witness on the reference
stream input. -/
theorem fixed {other : World} (left : Witness program bundle dummy position key round world)
    (right : Witness program bundle dummy position key round other)
    (fiber : (completed program position other).run = (completed program position world).run) :
    Collected (stage bundle).width.val
      (fun values => ∀ lane, (difference (stage bundle) left.degree left.message left.messageSize left.admitted
        (left.front.map CompletedRound.pair) left.later.length
        (reduced world (stage bundle) left.proof
          (execute (stage bundle) left.proof left.fuel (initial left.parent (stage bundle) left.proof) world).1.inner
          left.draw left.first left.claim left.points left.facts
          (candidate bundle dummy left.length (runPrefix position program world).run.2 key left.tables))).eval (values lane) = 0)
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
    NativeGoldSingleZeroRoundFixation.round_message_eq left.parent right.parent (stage bundle) (stage bundle) left.proof right.proof
      left.fuel right.fuel world other (stage_small bundle) (stage_small bundle) left.framed right.framed
      left.entry.draw right.entry.draw (member left) (member right) _ _ _ _ (round_valid left).1.purpose (round_valid right).1.purpose
      left.message right.message (head left) (head right) ((message_small left).trans (by decide))
      ((message_small right).trans (by decide)) same
  have prefixEq := (NativeGoldSingleZeroReturned.completed_round_prefix_on_fiber program left.parent right.parent (stage bundle)
    (stage bundle) left.proof right.proof left.fuel right.fuel world other (stage_small bundle) (stage_small bundle)
    left.framed right.framed left.history right.history left.output right.output left.finished right.finished
    round left.entry right.entry (found left) (found right) same left.read atFirst left.safe right.safe).resolve_right
    left.collisionSafe
  have pairsEq : right.front.map CompletedRound.pair = left.front.map CompletedRound.pair := by
    rw [left.ordered,right.ordered,List.take_left' left.atRound,List.take_left' right.atRound] at prefixEq
    exact prefixEq.symm
  have reduction := (NativeGoldSingleZeroReturned.first_reduction_on_tail_fiber program left.parent right.parent (stage bundle)
    (stage bundle) left.proof right.proof left.fuel right.fuel world other (stage_small bundle) (stage_small bundle)
    left.framed right.framed left.history right.history left.output right.output left.finished right.finished
    round left.entry right.entry (found left) (found right) same left.read atFirst rfl left.safe right.safe).resolve_right
    left.collisionSafe
  have firstEq : right.first = left.first :=
    Option.some.inj (right.facts.firstAt.symm.trans (reduction.1.symm.trans left.facts.firstAt))
  obtain ⟨leftEquality,leftPoints,leftFacts⟩ := NativeGoldSingleEqualityData.initialized left.parent (stage bundle) left.proof
    left.fuel world left.output left.finished
  obtain ⟨rightEquality,rightPoints,rightFacts⟩ := NativeGoldSingleEqualityData.initialized right.parent (stage bundle) right.proof
    right.fuel other right.output right.finished
  have leftStored : leftPoints = left.points := (List.cons.inj (leftFacts.stored.symm.trans left.facts.equalities)).1
  have rightStored : rightPoints = right.points := (List.cons.inj (rightFacts.stored.symm.trans right.facts.equalities)).1
  have values := (NativeGoldSingleZeroRoundFixation.equality_on_tail_fiber program left.parent right.parent (stage bundle)
    (stage bundle) left.proof right.proof left.fuel right.fuel world other (stage_small bundle) (stage_small bundle)
    left.framed right.framed left.history right.history left.output right.output left.finished right.finished
    leftEquality rightEquality leftFacts.member rightFacts.member leftFacts.header.1 rightFacts.header.1
    round left.entry right.entry (found left) (found right) same left.read atFirst left.safe right.safe).resolve_right
    left.collisionSafe
  have pointsEq : right.points = left.points := by
    rw [← leftStored,← rightStored,leftFacts.drawn,rightFacts.drawn,values]
  have tablesEq : right.tables = left.tables :=
    Option.some.inj (right.decoded.symm.trans (same ▸ left.decoded))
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
  have historyEq : (runPrefix position program other).run.2 = (runPrefix position program world).run.2 := congrArg Prod.snd old
  have sourceEq := NativeGoldSingleZeroRoundFixation.reduced_congr other world (stage bundle) right.proof left.proof
    (execute (stage bundle) right.proof right.fuel (initial right.parent (stage bundle) right.proof) other).1.inner
    (execute (stage bundle) left.proof left.fuel (initial left.parent (stage bundle) left.proof) world).1.inner
    right.draw left.draw right.claim left.claim right.facts left.facts
    (source := candidate bundle dummy right.length (runPrefix position program other).run.2 key right.tables)
    (otherSource := candidate bundle dummy left.length (runPrefix position program world).run.2 key left.tables)
    firstEq pointsEq reduction.2.symm (by rw [historyEq,tablesEq])
  have differenceEq := NativeGoldSingleZeroRoundFixation.difference_congr (stage bundle) right.messageSize left.messageSize
    right.admitted left.admitted degreeEq messageEq.symm pairsEq laterEq sourceEq
  have collected := NativeGoldSingleZeroRoundFixation.root_collected other (stage bundle).width.val (certificate right.proof)
    round right.entry (round_valid right).1 (round_valid right).2 right.roundFacts.sampleSize _ right.roots
  rw [differenceEq,← same] at collected
  exact collected

/-- For a fixed key and round the witnesses of a receipt-completed fibre have
conditional probability at most `(21/q)^4`. -/
theorem keyed (program : Program A) (bundle : Bundle) (dummy : Digest) (position : ℕ) (key : Digest × Digest) (round : ℕ)
    (world : World) :
    (law[|{other | (completed program position other).run = (completed program position world).run}])
      {other | Nonempty (Witness program bundle dummy position key round other)} ≤ roundRate := by
  have replay : ObservationReplay.Replayable (completed program position) :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  by_cases hit : ∃ base, (completed program position base).run = (completed program position world).run ∧
      Nonempty (Witness program bundle dummy position key round base)
  · obtain ⟨base,baseEq,⟨left⟩⟩ := hit
    have fibers : {other | (completed program position other).run = (completed program position world).run} =
        {other | (completed program position other).run = (completed program position base).run} := by
      rw [baseEq]
    rw [fibers]
    obtain ⟨frames,encoded,_⟩ := NativeTranscriptFraming.of_extension left.framed
      (NativeGoldSingleZeroTranscriptExtension.draw_request_pending_extension left.parent (stage bundle) left.proof left.fuel base
        (stage_small bundle) left.entry.draw (member left))
    have bound := NativeGoldVectorEventLaw.conditional program base _ left.read frames encoded _
      (fun values => ∀ lane, (difference (stage bundle) left.degree left.message left.messageSize left.admitted
        (left.front.map CompletedRound.pair) left.later.length
        (reduced base (stage bundle) left.proof
          (execute (stage bundle) left.proof left.fuel (initial left.parent (stage bundle) left.proof) base).1.inner
          left.draw left.first left.claim left.points left.facts
          (candidate bundle dummy left.length (runPrefix position program base).run.2 key left.tables))).eval (values lane) = 0)
      (fun other => Nonempty (Witness program bundle dummy position key round other)) (by
        rintro other inside ⟨right⟩
        rw [left.atPosition] at inside
        exact fixed left right inside)
    rw [left.atPosition] at bound
    apply bound.trans
    apply (NativeGoldVectorEventLaw.roots_bound _ left.degree _ left.nonzero left.bounded).trans
    rw [stage_width bundle]
    exact pow_le_pow_left₀ zero_le (ENNReal.div_le_div_right (by exact_mod_cast degree_small left) _) 4
  · have empty := FactorPosteriorMismatch.conditional_mono replay world
      (fun other => Nonempty (Witness program bundle dummy position key round other)) (fun _ => False) (by
        intro other inside occurred
        exact hit ⟨other,inside,occurred⟩)
    simp only [Set.ofPred_false,measure_empty] at empty
    exact empty.trans zero_le

/-- The hazard at a position is charged to the bytes of the stream input first
read there. -/
theorem conditional (program : Program A) (bundle : Bundle) (dummy : Digest) (position : ℕ) (world : World) :
    (law[|{other | (completed program position other).run = (completed program position world).run}])
      {other | Hazard program bundle dummy position other} ≤
        CompletedFirstReadKernel.score rate (runPrefix position program world).run := by
  have replay : ObservationReplay.Replayable (completed program position) :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  unfold CompletedFirstReadKernel.score ScalarEquationWork.selectedBytes
  cases selected : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run with
  | none =>
    have empty := FactorPosteriorMismatch.conditional_mono replay world (Hazard program bundle dummy position) (fun _ => False) (by
      rintro other inside ⟨key,round,⟨right⟩⟩
      have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other inside
      have read := right.read.selected
      rw [right.atPosition,old,selected] at read
      cases read)
    simp only [Set.ofPred_false,measure_empty] at empty
    exact empty.trans zero_le
  | some input =>
    apply (FactorPosteriorMismatch.conditional_mono replay world (Hazard program bundle dummy position)
      (fun other => ∃ key ∈ NativeParentLedger.direct input, ∃ round ∈ List.range 8,
        Nonempty (Witness program bundle dummy position key round other)) (by
        rintro other inside ⟨key,round,⟨right⟩⟩
        have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other inside
        have read := right.read.selected
        rw [right.atPosition,old,selected] at read
        cases Option.some.inj read
        exact ⟨key,right.mentioned,round,List.mem_range.mpr (round_lt right),⟨right⟩⟩)).trans
    have rounds (key : Digest × Digest) :
        (law[|{other | (completed program position other).run = (completed program position world).run}])
          {other | ∃ round ∈ List.range 8, Nonempty (Witness program bundle dummy position key round other)} ≤ rate := by
      apply (list_bound _ roundRate (List.range 8) _
        (fun round _ => keyed program bundle dummy position key round world)).trans
      rw [List.length_range,rate]
      exact le_of_eq (by norm_num)
    apply (list_bound _ rate _ _ (fun key _ => rounds key)).trans
    exact mul_le_mul' (Nat.cast_le.mpr (NativeRootMentionSize.direct_size input)) le_rfl

/-- A witness persists through continuation when the continued program avoids
the receipt events. -/
theorem continued {B : Type} (witness : Witness program bundle dummy position key round world) (next : A → Program B)
    (safe : ¬ProgramReceiptCoverage.Bad (bind program next) world)
    (collisionSafe : ¬ProgramReceiptCollision.Bad (bind program next) world) :
    Nonempty (Witness (bind program next) bundle dummy position key round world) := by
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
    mentioned := witness.mentioned
    tables := witness.tables
    decoded := witness.decoded
    length := witness.length
    degree := witness.degree
    messageSize := witness.messageSize
    admitted := witness.admitted
    nonzero := by rw [same]; exact witness.nonzero
    bounded := by rw [same]; exact witness.bounded
    roots := by rw [same]; exact witness.roots
    safe := safe
    collisionSafe := collisionSafe }⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsTailKernel
