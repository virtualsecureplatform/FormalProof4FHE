module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsAlgebraicWork
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFirstFixation
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTableDecoder
@[expose] public section

/-! Kernel for the first-round hiding event of a finished single native
ZeroCheck on the final-coefficient shape of a role bundle. A witness at a
prefix position is a finished run inside the program history whose
first-reduction stream is first read at that position, together with a source
key mentioned by the stream input, the public tables decoded from the input,
and the hiding relation for the candidate source selected by the prefix
history. On the receipt-completed fibre, the sent first messages, the equality
points, the tables and the candidate source of all witnesses with the same key
agree, so the event is one fixed vector event of the stream.

Claimed: the conditional bound `input bytes * (15/q)^4` for `Hazard` outside
the receipt coverage and collision events (which every witness excludes), and
persistence of a witness through continuation. Not claimed: that any accepted
verifier run yields a witness; no bound for the receipt events. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsHidingKernel
open ConstructedGoldPbsAlgebraicWork (parameters stage back source)
open ConstructedGoldPbsOpeningWork (targetOrigin)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open ClassicalGoldRoleBundle (Bundle)
open NativeGoldSingleZeroVerifier (execute initial)
open NativeGoldPackedShape (Admitted)
open NativeGoldPackedZeroWire (Instance First)
open NativeGoldPackedZeroVerifier (Draw Subclaim)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeGoldSingleZeroFrameBounds (Small)
open NativeGoldSingleFirstMeaning (challengeWords)
open NativeGoldPackedFirstReduction (polynomials mixingValue pointValue)
open NativeGoldKeySwitchTableDecoder (decodeTables)
open NativeGoldVectorEventLaw (Collected rows)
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

theorem stage_small (bundle : Bundle) : Small (stage bundle) := by
  refine ⟨ClassicalGoldParameterBounds.stage_width bundle .finalCoefficients,?_,?_⟩
  · change 2 ≤ 2^21; decide +kernel
  · change max 2 (max 1 0) ≤ 1024; decide +kernel

theorem stage_width (bundle : Bundle) : (stage bundle).width.val = 4 :=
  (ClassicalGoldRoleBundle.stage_geometry bundle .finalCoefficients).2.1

/-- The extraction factors from the common decoder at a source key with the
owner log selected by `history`, and the raw words of the two public tables. -/
def candidate (bundle : Bundle) (dummy : Digest) (length : (parameters bundle).code.messageLength.val = 2^back bundle)
    (history : List Observation) (key : Digest × Digest) (tables : List GoldWord × List GoldWord) :
    Fin (stage bundle).numFactors.val → ℕ → Fin (stage bundle).width.val → Goldilocks :=
  source bundle length (GoldCommonSourceTable.rectangular (parameters bundle) (targetOrigin bundle).primitive
    (targetOrigin bundle).capacity dummy key.1 key.2 (SourceHistoryOwnerLog.selected history key.1 key.2) radius) tables.1 tables.2

/-- Sent first polynomials minus the honest first polynomials of a source. -/
def difference (bundle : Bundle) (degree : ℕ) (first : First) (count : first.val.length = (stage bundle).width.val)
    (widths : ∀ message ∈ first.val, message.val.length = degree+1) (admitted : Admitted (stage bundle))
    (points : List (List GoldWord)) (pointCount : points.length = (stage bundle).width.val)
    (pointWidths : ∀ point ∈ points, point.length = (stage bundle).numVariables.val-1)
    (table : Fin (stage bundle).numFactors.val → ℕ → Fin (stage bundle).width.val → Goldilocks) :
    Fin (stage bundle).width.val → Polynomial Goldilocks :=
  fun component => polynomials (stage bundle).width.val degree first count widths component -
    NativeGoldSingleFirstHealing.honest (stage bundle) admitted points pointCount pointWidths
      (NativeGoldTailSource.roundTables (stage bundle).width.val ((stage bundle).numVariables.val-1) table) component

theorem difference_congr (bundle : Bundle) {degree otherDegree : ℕ} {first otherFirst : First}
    (count : first.val.length = (stage bundle).width.val) (otherCount : otherFirst.val.length = (stage bundle).width.val)
    (widths : ∀ message ∈ first.val, message.val.length = degree+1)
    (otherWidths : ∀ message ∈ otherFirst.val, message.val.length = otherDegree+1)
    (admitted otherAdmitted : Admitted (stage bundle)) {points otherPoints : List (List GoldWord)}
    (pointCount : points.length = (stage bundle).width.val) (otherPointCount : otherPoints.length = (stage bundle).width.val)
    (pointWidths : ∀ point ∈ points, point.length = (stage bundle).numVariables.val-1)
    (otherPointWidths : ∀ point ∈ otherPoints, point.length = (stage bundle).numVariables.val-1)
    {table otherTable : Fin (stage bundle).numFactors.val → ℕ → Fin (stage bundle).width.val → Goldilocks}
    (sameDegree : degree = otherDegree) (sameFirst : first = otherFirst) (samePoints : points = otherPoints)
    (sameTable : table = otherTable) :
    difference bundle degree first count widths admitted points pointCount pointWidths table =
      difference bundle otherDegree otherFirst otherCount otherWidths otherAdmitted otherPoints otherPointCount
        otherPointWidths otherTable := by
  subst sameDegree sameFirst samePoints sameTable
  rfl

/-- A finished final-coefficient ZeroCheck inside the program history whose
first-reduction stream is first read at `position`, with the hiding relation
for the candidate source of `key` selected by the prefix history, outside the
receipt coverage and collision events of the program. -/
structure Witness {A : Type} (program : Program A) (bundle : Bundle) (dummy : Digest) (position : ℕ)
    (key : Digest × Digest) (world : World) where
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
  read : ProgramFirstStreamRead.First program world (fieldPhase draw.request).pending.input
  atPosition : read.position = position
  mentioned : key ∈ NativeParentLedger.direct (fieldPhase draw.request).pending.input
  tables : List GoldWord × List GoldWord
  decoded : decodeTables (fieldPhase draw.request).pending.input = some tables
  length : (parameters bundle).code.messageLength.val = 2^back bundle
  degree : ℕ
  count : proof.first.val.length = (stage bundle).width.val
  widths : ∀ message ∈ proof.first.val, message.val.length = degree+1
  small : degree ≤ 14
  admitted : Admitted (stage bundle)
  nonzero : ∃ component, difference bundle degree proof.first count widths admitted points facts.equalityCount
    facts.equalityWidths (candidate bundle dummy length (runPrefix position program world).run.2 key tables) component ≠ 0
  bounded : ∀ component, (difference bundle degree proof.first count widths admitted points facts.equalityCount
    facts.equalityWidths (candidate bundle dummy length (runPrefix position program world).run.2 key tables) component).natDegree ≤ degree
  hides : ∀ lane, PackedZeroMixing.RowHides (difference bundle degree proof.first count widths admitted points
      facts.equalityCount facts.equalityWidths (candidate bundle dummy length (runPrefix position program world).run.2 key tables))
    (mixingValue (stage bundle).width.val
        (execute (stage bundle) proof fuel (initial parent (stage bundle) proof) world).1.inner.state.mixing facts.mixingSize lane,
      pointValue (stage bundle).width.val (challengeWords (stage bundle) draw) facts.pointSize lane)
  safe : ¬ProgramReceiptCoverage.Bad program world
  collisionSafe : ¬ProgramReceiptCollision.Bad program world

/-- Some source key has a witness at the position. -/
def Hazard {A : Type} (program : Program A) (bundle : Bundle) (dummy : Digest) (position : ℕ) (world : World) : Prop :=
  ∃ key, Nonempty (Witness program bundle dummy position key world)

/-- `(15/q)^4`: four lanes, first-message degree at most fourteen. -/
def rate : ENNReal := ((15 : ENNReal)/Fintype.card Goldilocks)^4

theorem rate_le : rate ≤ 1/(2 : ENNReal)^240 := by
  have bound : ((15 : NNReal)/Fintype.card Goldilocks)^4 ≤ (1 : NNReal)/2^240 := by
    rw [← NNReal.coe_le_coe]
    norm_num [NativeFields.goldilocks_card,NativeFields.goldilocksModulus]
  have cast := ENNReal.coe_le_coe.mpr bound
  push_cast [ENNReal.coe_div] at cast
  exact cast

theorem checked {A : Type} {program : Program A} {bundle : Bundle} {dummy : Digest} {position : ℕ} {key : Digest × Digest}
    {world : World} (witness : Witness program bundle dummy position key world) :
    NativeGoldPackedChecks.checkFirst (stage bundle) witness.proof.first = true := by
  obtain ⟨_,_,begun,_⟩ := NativeGoldSingleZeroReturned.returned witness.parent (stage bundle) witness.proof witness.fuel world
    witness.output witness.finished
  exact (NativeGoldSingleZeroWire.begin_spec _ _ _ _ _ begun).2.1

/-- On the receipt-completed fibre, another witness with the same key realises
the vector event of the reference witness on the reference stream input. -/
theorem fixed {A : Type} {program : Program A} {bundle : Bundle} {dummy : Digest} {position : ℕ} {key : Digest × Digest}
    {world other : World} (left : Witness program bundle dummy position key world)
    (right : Witness program bundle dummy position key other)
    (fiber : (completed program position other).run = (completed program position world).run) :
    Collected ((stage bundle).width.val*(stage bundle).width.val+(stage bundle).width.val)
      (fun values => ∀ lane, PackedZeroMixing.RowHides (difference bundle left.degree left.proof.first left.count left.widths
        left.admitted left.points left.facts.equalityCount left.facts.equalityWidths
        (candidate bundle dummy left.length (runPrefix position program world).run.2 key left.tables))
        (rows (stage bundle).width.val values lane))
      (fieldPhase left.draw.request).pending.input other := by
  have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other fiber
  have same : (fieldPhase left.draw.request).pending.input = (fieldPhase right.draw.request).pending.input := by
    have first := left.read.selected
    have second := right.read.selected
    rw [left.atPosition] at first
    rw [right.atPosition,old] at second
    exact Option.some.inj (first.symm.trans second)
  have firstEq : left.proof.first = right.proof.first :=
    NativeGoldSingleZeroFirstFixation.first_message_eq left.parent right.parent (stage bundle) (stage bundle) left.proof right.proof
      left.fuel right.fuel world other (stage_small bundle) (stage_small bundle) left.framed right.framed (checked left) (checked right)
      left.draw right.draw left.facts.member right.facts.member _ _ left.facts.purpose right.facts.purpose same
  obtain ⟨leftEquality,leftPoints,leftFacts⟩ := NativeGoldSingleEqualityData.initialized left.parent (stage bundle) left.proof
    left.fuel world left.output left.finished
  obtain ⟨rightEquality,rightPoints,rightFacts⟩ := NativeGoldSingleEqualityData.initialized right.parent (stage bundle) right.proof
    right.fuel other right.output right.finished
  have leftStored : leftPoints = left.points := (List.cons.inj (leftFacts.stored.symm.trans left.facts.equalities)).1
  have rightStored : rightPoints = right.points := (List.cons.inj (rightFacts.stored.symm.trans right.facts.equalities)).1
  have atFirst : (completed program left.read.position other).run = (completed program left.read.position world).run := by
    rw [left.atPosition]
    exact fiber
  have values := (NativeGoldSingleZeroFirstFixation.equality_on_fiber program left.parent right.parent (stage bundle) (stage bundle)
    left.proof right.proof left.fuel right.fuel world other (stage_small bundle) (stage_small bundle) left.framed right.framed
    left.history right.history left.output right.output left.finished right.finished leftEquality rightEquality
    left.draw right.draw leftFacts.member rightFacts.member left.facts.member right.facts.member
    leftFacts.header.1 rightFacts.header.1 left.facts.purpose right.facts.purpose same left.read atFirst
    left.safe right.safe).resolve_right left.collisionSafe
  have pointsEq : right.points = left.points := by
    rw [← leftStored,← rightStored,leftFacts.drawn,rightFacts.drawn,values]
  have tablesEq : right.tables = left.tables :=
    Option.some.inj (right.decoded.symm.trans (same ▸ left.decoded))
  have degreeEq : right.degree = left.degree := by
    obtain ⟨message,member⟩ := List.exists_mem_of_length_pos (l := left.proof.first.val) (by
      rw [left.count,stage_width bundle]
      decide)
    have leftSize := left.widths message member
    have rightSize := right.widths message (firstEq ▸ member)
    omega
  have historyEq : (runPrefix position program other).run.2 = (runPrefix position program world).run.2 := congrArg Prod.snd old
  have differenceEq := difference_congr bundle right.count left.count right.widths left.widths right.admitted left.admitted
    right.facts.equalityCount left.facts.equalityCount right.facts.equalityWidths left.facts.equalityWidths
    (table := candidate bundle dummy right.length (runPrefix position program other).run.2 key right.tables)
    (otherTable := candidate bundle dummy left.length (runPrefix position program world).run.2 key left.tables)
    degreeEq firstEq.symm pointsEq (by rw [historyEq,tablesEq])
  have collected := NativeGoldSingleZeroFirstFixation.hiding_collected other (stage bundle) right.proof _ right.draw right.first
    right.claim right.points right.facts _ right.hides
  rw [differenceEq,← same] at collected
  exact collected

/-- For a fixed key the witnesses of a receipt-completed fibre have conditional
probability at most `(15/q)^4`. -/
theorem keyed {A : Type} (program : Program A) (bundle : Bundle) (dummy : Digest) (position : ℕ) (key : Digest × Digest)
    (world : World) :
    (law[|{other | (completed program position other).run = (completed program position world).run}])
      {other | Nonempty (Witness program bundle dummy position key other)} ≤ rate := by
  have replay : ObservationReplay.Replayable (completed program position) :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  by_cases hit : ∃ base, (completed program position base).run = (completed program position world).run ∧
      Nonempty (Witness program bundle dummy position key base)
  · obtain ⟨base,baseEq,⟨left⟩⟩ := hit
    have fibers : {other | (completed program position other).run = (completed program position world).run} =
        {other | (completed program position other).run = (completed program position base).run} := by
      rw [baseEq]
    rw [fibers]
    obtain ⟨frames,encoded,_⟩ := NativeTranscriptFraming.of_extension left.framed
      (NativeGoldSingleZeroTranscriptExtension.draw_request_pending_extension left.parent (stage bundle) left.proof left.fuel base
        (stage_small bundle) left.draw left.facts.member)
    have bound := NativeGoldVectorEventLaw.conditional program base _ left.read frames encoded _
      (fun values => ∀ lane, PackedZeroMixing.RowHides (difference bundle left.degree left.proof.first left.count left.widths
        left.admitted left.points left.facts.equalityCount left.facts.equalityWidths
        (candidate bundle dummy left.length (runPrefix position program base).run.2 key left.tables))
        (rows (stage bundle).width.val values lane))
      (fun other => Nonempty (Witness program bundle dummy position key other)) (by
        rintro other inside ⟨right⟩
        rw [left.atPosition] at inside
        exact fixed left right inside)
    rw [left.atPosition] at bound
    apply bound.trans
    apply (NativeGoldVectorEventLaw.hiding_bound _ left.degree _ left.nonzero left.bounded).trans
    rw [stage_width bundle]
    exact pow_le_pow_left₀ zero_le (ENNReal.div_le_div_right (by exact_mod_cast (show left.degree+1 ≤ 15 by
      have := left.small
      omega)) _) 4
  · have empty := FactorPosteriorMismatch.conditional_mono replay world
      (fun other => Nonempty (Witness program bundle dummy position key other)) (fun _ => False) (by
        intro other inside occurred
        exact hit ⟨other,inside,occurred⟩)
    simp only [Set.ofPred_false,measure_empty] at empty
    exact empty.trans zero_le

theorem list_bound {K : Type} (measure : Measure World) (risk : ENNReal) (keys : List K) (event : K → World → Prop)
    (bounded : ∀ key ∈ keys, measure {other | event key other} ≤ risk) :
    measure {other | ∃ key ∈ keys, event key other} ≤ (keys.length : ENNReal)*risk := by
  induction keys with
  | nil => simp
  | cons head tail ih =>
    have split : {other | ∃ key ∈ head :: tail, event key other} =
        {other | event head other} ∪ {other | ∃ key ∈ tail, event key other} := by
      ext other
      simp only [Set.mem_ofPred_eq,Set.mem_union,List.mem_cons,exists_eq_or_imp]
    rw [split]
    apply (measure_union_le _ _).trans
    apply (add_le_add (bounded head List.mem_cons_self)
      (ih (fun key member => bounded key (List.mem_cons_of_mem head member)))).trans
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

/-- The hazard at a position is charged to the bytes of the stream input first
read there. -/
theorem conditional {A : Type} (program : Program A) (bundle : Bundle) (dummy : Digest) (position : ℕ) (world : World) :
    (law[|{other | (completed program position other).run = (completed program position world).run}])
      {other | Hazard program bundle dummy position other} ≤
        CompletedFirstReadKernel.score rate (runPrefix position program world).run := by
  have replay : ObservationReplay.Replayable (completed program position) :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  unfold CompletedFirstReadKernel.score ScalarEquationWork.selectedBytes
  cases selected : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run with
  | none =>
    have empty := FactorPosteriorMismatch.conditional_mono replay world (Hazard program bundle dummy position) (fun _ => False) (by
      rintro other inside ⟨key,⟨right⟩⟩
      have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other inside
      have read := right.read.selected
      rw [right.atPosition,old,selected] at read
      cases read)
    simp only [Set.ofPred_false,measure_empty] at empty
    exact empty.trans zero_le
  | some input =>
    apply (FactorPosteriorMismatch.conditional_mono replay world (Hazard program bundle dummy position)
      (fun other => ∃ key ∈ NativeParentLedger.direct input, Nonempty (Witness program bundle dummy position key other)) (by
        rintro other inside ⟨key,⟨right⟩⟩
        have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other inside
        have read := right.read.selected
        rw [right.atPosition,old,selected] at read
        cases Option.some.inj read
        exact ⟨key,right.mentioned,⟨right⟩⟩)).trans
    apply (list_bound _ rate _ _ (fun key _ => keyed program bundle dummy position key world)).trans
    exact mul_le_mul' (Nat.cast_le.mpr (NativeRootMentionSize.direct_size input)) le_rfl

/-- A witness persists through continuation when the continued program avoids
the receipt events. -/
theorem continued {A B : Type} {program : Program A} {bundle : Bundle} {dummy : Digest} {position : ℕ} {key : Digest × Digest}
    {world : World} (witness : Witness program bundle dummy position key world) (next : A → Program B)
    (safe : ¬ProgramReceiptCoverage.Bad (bind program next) world)
    (collisionSafe : ¬ProgramReceiptCollision.Bad (bind program next) world) :
    Nonempty (Witness (bind program next) bundle dummy position key world) := by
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
    read := ProgramContinuationPrefix.first witness.read next
    atPosition := witness.atPosition
    mentioned := witness.mentioned
    tables := witness.tables
    decoded := witness.decoded
    length := witness.length
    degree := witness.degree
    count := witness.count
    widths := witness.widths
    small := witness.small
    admitted := witness.admitted
    nonzero := by rw [same]; exact witness.nonzero
    bounded := by rw [same]; exact witness.bounded
    hides := by rw [same]; exact witness.hides
    safe := safe
    collisionSafe := collisionSafe }⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsHidingKernel
