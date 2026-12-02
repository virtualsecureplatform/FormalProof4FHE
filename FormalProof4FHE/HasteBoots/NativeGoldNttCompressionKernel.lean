module
public import FormalProof4FHE.HasteBoots.NativeGoldNttCompressionRounds
public import FormalProof4FHE.HasteBoots.NativeGoldNttCompressionFixation
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsHidingKernel
public import FormalProof4FHE.HasteBoots.ProgramContinuationPrefix
@[expose] public section

/-! Kernel for the compression rounds of the folded native NTT link. A
witness at a prefix position for a compression round, a row and a side is a
prepared NTT sampling run inside the program history whose stream of that
round is first read at that position, such that the difference between the
received folded polynomial of that row and side and the fold of the committed
table (read by a per-side `Reader` from the source key of the binding and the
owner log selected by the prefix history), folded by the earlier compression
pairs, is nonzero on the remaining cube and its fold step by the pair of the
round vanishes on the halved cube. On the receipt-completed fibre the shape,
the source key and log, the received polynomials, the row points and the
earlier pairs of all witnesses agree, so for each round, row and side the
event is one fixed root event of the stream.

Claimed: the conditional bound `input bytes * (rounds * (lanes * (2 *
roundRate)))` for `Hazard` outside the receipt coverage and collision events
(which every witness excludes), for any `rounds` and `lanes` bounding the
compression rounds and the width of every witness and any `roundRate`
dominating `((2*width-1)/q)^width` of every witness; persistence of a witness
through continuation; the charge of the hazard of the machine program to
expected specified work at one horizon (`prefix_bound`); the numeric bound of
the rate at width 4 and 8 rounds.
Not claimed: that any accepted verifier run yields a witness (see
`NativeGoldNttCompressionExposure`); no bound for the receipt events. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttCompressionKernel
open NativeGoldNttCompressionLayout (phase layout)
open NativeGoldNttRelationWire (Shape Proof coefficientVariables rowVariables)
open NativeGoldNttRelationSampling (Draw Prepared)
open NativeGoldNttLinkEvents (cells proposed sourceRows)
open NativeGoldTailSource (fold step)
open ConstructedGoldPbsHidingKernel (list_bound)
open NativeGoldVectorEventLaw (Collected)
open NativeGoldBlockCode (Tables Stored)
open NativeSharedLookupParent (Oracle)
open NativeGoldCoefficientsQuery (Pair)
open NativeCanonicalLookupWire (Source)
open NativeRootFamilySourceSelection (Log)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeTranscript (Transcript Observation)
open NativeTranscriptFraming (Framed)
open CompletedFirstReadKernel (completed)
open InputIndexedOracle (Input World law)
open OracleProgram (Program bind run runPrefix)
open MeasureTheory ProbabilityTheory
noncomputable section

/-- Per-side reader of a committed table from its source key and owner log, at
a nominal lane width (`false`: coefficient source, `true`: evaluation source). -/
abbrev Reader := Bool → Source → Log → (width : ℕ) → ℕ → Fin width → Goldilocks

/-- Source key of a side of the link. -/
def key (side : Bool) (contexts : Digest × Digest) (coRoot evRoot : Digest) : Source :=
  if side then (contexts.2,evRoot) else (contexts.1,coRoot)

/-- Received folded polynomials of a side. -/
def received (side : Bool) (proof : Proof) : List (List GoldWord) :=
  (if side then proof.evaluations else proof.coefficients).val.map (fun row => row.val)

/-- Difference of the packed cells of the received folded polynomial of `row`
and of the fold of the committed table at row point `row`, folded by `front`. -/
def delta (read : Reader) (side : Bool) (shape : Shape) (source : Source) (log : Log) (rows : List (List GoldWord))
    (values : List GoldWord) (front : List Pair) (row : ℕ) : ℕ → Fin shape.width.val → Goldilocks :=
  fold shape.width.val front
    (cells (NativeGoldNttRelationWire.log shape.polynomialSize.val) shape.width.val
        (proposed (NativeGoldNttRelationWire.log shape.polynomialSize.val) (rows[row]?.getD [])) -
      cells (NativeGoldNttRelationWire.log shape.polynomialSize.val) shape.width.val
        (NTTRowCheck.fold (fun coordinate : Fin (rowVariables shape) =>
            goldValue (values[row*rowVariables shape+coordinate.val]?.getD 0))
          (sourceRows (NativeGoldNttRelationWire.log shape.polynomialSize.val) (rowVariables shape)
            (read side source log shape.width.val))))

/-- Root polynomial of a compression round: a function of the difference only. -/
def polynomial (read : Reader) (side : Bool) (shape : Shape) (source : Source) (log : Log) (rows : List (List GoldWord))
    (values : List GoldWord) (front : List Pair) (row remaining : ℕ) : Polynomial Goldilocks :=
  if small : 2*shape.width.val ≤ goldilocksModulus then
    NativeGoldNttCompressionRounds.polynomial (NativePackedInterpolation.nodes goldilocksModulus small) remaining
      (delta read side shape source log rows values front row)
  else 0

theorem polynomial_congr (read : Reader) (side : Bool) {shape otherShape : Shape} {source otherSource : Source}
    {log otherLog : Log} {rows otherRows : List (List GoldWord)} {values otherValues : List GoldWord}
    {front otherFront : List Pair} (row : ℕ) {remaining otherRemaining : ℕ}
    (sameShape : shape = otherShape) (sameSource : source = otherSource) (sameLog : log = otherLog)
    (sameRows : rows = otherRows) (sameValues : values = otherValues) (sameFront : front = otherFront)
    (sameRemaining : remaining = otherRemaining) :
    polynomial read side shape source log rows values front row remaining =
      polynomial read side otherShape otherSource otherLog otherRows otherValues otherFront row otherRemaining := by
  subst sameShape sameSource sameLog sameRows sameValues sameFront sameRemaining
  rfl

theorem collected_congr {width other : ℕ} (same : other = width) (difference : Polynomial Goldilocks) (input : Input)
    (world : World) (collected : Collected other (fun values => ∀ lane, difference.eval (values lane) = 0) input world) :
    Collected width (fun values => ∀ lane, difference.eval (values lane) = 0) input world := by
  subst same
  exact collected

/-- A prepared NTT sampling run inside the program history whose stream of
compression round `round` is first read at `position`, with the root relation
of the row and side for the table read at the prefix history, outside the
receipt coverage and collision events of the program. -/
structure Witness {A : Type} (program : Program A) (read : Reader) (rounds lanes : ℕ) (roundRate : ENNReal)
    (position round row : ℕ) (side : Bool) (world : World) where
  tables : Tables
  parent : Transcript
  shape : Shape
  co : Oracle Stored
  ev : Oracle Stored
  proof : Proof
  fuel : ℕ
  work : Prepared
  sampled : (run (NativeGoldNttRelationSampling.program tables parent shape co ev proof fuel) world).run.1 = .prepared work
  history : (run (NativeGoldNttRelationSampling.program tables parent shape co ev proof fuel) world).run.2.Sublist
    (run program world).run.2
  framed : Framed parent
  width : shape.width.val ≤ 4
  polynomialSize : shape.polynomialSize.val ≤ 1024
  inRange : coefficientVariables shape ≤ rounds
  inLanes : shape.width.val ≤ lanes
  rowBound : row < shape.width.val
  charge : (((2*shape.width.val-1 : ℕ) : ENNReal)/Fintype.card Goldilocks)^shape.width.val ≤ roundRate
  entry : Draw × Pair
  atRound : work.compression.entries[round]? = some entry
  first : ProgramFirstStreamRead.First program world (phase entry.1.request).pending.input
  atPosition : first.position = position
  nonzero : ∃ cell, cell < 2^(coefficientVariables shape-round) ∧
    delta read side shape (key side work.bound.contexts co.root ev.root)
      (SourceHistoryOwnerLog.selected (runPrefix position program world).run.2
        (key side work.bound.contexts co.root ev.root).1 (key side work.bound.contexts co.root ev.root).2)
      (received side proof) work.rows.values (work.compression.pairs.take round) row cell ≠ 0
  vanishes : ∀ cell, cell < 2^(coefficientVariables shape-round-1) →
    step shape.width.val entry.2
      (delta read side shape (key side work.bound.contexts co.root ev.root)
        (SourceHistoryOwnerLog.selected (runPrefix position program world).run.2
          (key side work.bound.contexts co.root ev.root).1 (key side work.bound.contexts co.root ev.root).2)
        (received side proof) work.rows.values (work.compression.pairs.take round) row) cell = 0
  safe : ¬ProgramReceiptCoverage.Bad program world
  collisionSafe : ¬ProgramReceiptCollision.Bad program world

/-- Some round, row and side have a witness at the position. -/
def Hazard {A : Type} (program : Program A) (read : Reader) (rounds lanes : ℕ) (roundRate : ENNReal) (position : ℕ)
    (world : World) : Prop :=
  ∃ (round row : ℕ) (side : Bool), Nonempty (Witness program read rounds lanes roundRate position round row side world)

variable {A : Type} {program : Program A} {read : Reader} {rounds lanes : ℕ} {roundRate : ENNReal}
  {position round row : ℕ} {side : Bool} {world : World}

/-- Root polynomial of a witness. -/
def Witness.difference (witness : Witness program read rounds lanes roundRate position round row side world) :
    Polynomial Goldilocks :=
  polynomial read side witness.shape (key side witness.work.bound.contexts witness.co.root witness.ev.root)
    (SourceHistoryOwnerLog.selected (runPrefix position program world).run.2
      (key side witness.work.bound.contexts witness.co.root witness.ev.root).1
      (key side witness.work.bound.contexts witness.co.root witness.ev.root).2)
    (received side witness.proof) witness.work.rows.values (witness.work.compression.pairs.take round) row
    (coefficientVariables witness.shape-round-1)

theorem small (witness : Witness program read rounds lanes roundRate position round row side world) :
    2*witness.shape.width.val ≤ goldilocksModulus :=
  (Nat.mul_le_mul_left 2 witness.width).trans (by decide +kernel)

theorem round_lt (witness : Witness program read rounds lanes roundRate position round row side world) :
    round < coefficientVariables witness.shape := by
  have arranged := layout witness.tables witness.parent witness.shape witness.co witness.ev witness.proof witness.fuel world
    witness.work witness.sampled
  have inside := (List.getElem?_eq_some_iff.mp witness.atRound).choose
  rw [arranged.count] at inside
  exact inside

theorem difference_ne_zero (witness : Witness program read rounds lanes roundRate position round row side world) :
    witness.difference ≠ 0 := by
  unfold Witness.difference polynomial
  rw [dite_eq_left (small witness)]
  apply NativeGoldNttCompressionRounds.polynomial_ne_zero
  have inside := round_lt witness
  rw [show coefficientVariables witness.shape-round-1+1 = coefficientVariables witness.shape-round by omega]
  exact witness.nonzero

theorem difference_degree (witness : Witness program read rounds lanes roundRate position round row side world) :
    witness.difference.natDegree ≤ 2*witness.shape.width.val-1 := by
  unfold Witness.difference polynomial
  rw [dite_eq_left (small witness)]
  exact NativeGoldNttCompressionRounds.polynomial_degree _ _ _

/-- The stream input of a witness is a valid frame list. -/
theorem input_frames (witness : Witness program read rounds lanes roundRate position round row side world) :
    ∃ frames, (phase witness.entry.1.request).pending.input = TranscriptFrame.encodeMany frames := by
  have arranged := layout witness.tables witness.parent witness.shape witness.co witness.ev witness.proof witness.fuel world
    witness.work witness.sampled
  obtain ⟨frames,bytes,_⟩ := witness.framed
  refine ⟨frames ++ NativeGoldNttCompressionLayout.suffix world witness.shape witness.co witness.ev witness.proof
    witness.work round,?_⟩
  rw [(arranged.entries round witness.entry witness.atRound).2.2.2.2,bytes,NativeGoldNttCompressionLayout.encodeMany_append]

theorem input_positive (witness : Witness program read rounds lanes roundRate position round row side world) :
    1 ≤ (phase witness.entry.1.request).pending.input.length := by
  rw [NativeGoldNttCompressionLayout.pending_input]
  simp only [NativeGoldNttCompressionLayout.header,TranscriptFrame.encodeMany,TranscriptFrame.encode,List.length_append,
    List.length_cons]
  omega

/-- All lane challenges of the round of a witness are roots of its polynomial,
as an event of the canonical collector on the stream input. -/
theorem collected (witness : Witness program read rounds lanes roundRate position round row side world) :
    Collected witness.shape.width.val (fun values => ∀ lane, witness.difference.eval (values lane) = 0)
      (phase witness.entry.1.request).pending.input world := by
  have arranged := layout witness.tables witness.parent witness.shape witness.co witness.ev witness.proof witness.fuel world
    witness.work witness.sampled
  obtain ⟨_,count,checked,drawn,_⟩ := arranged.entries round witness.entry witness.atRound
  have countValue : witness.entry.1.request.count.val = witness.shape.width.val := by rw [count]
  have squareFits : witness.shape.width.val*witness.shape.width.val < 2^64 :=
    lt_of_le_of_lt (Nat.mul_le_mul witness.width witness.width) (by decide)
  obtain ⟨_,paired⟩ := NativeGoldNttCompressionLayout.entry_pair checked drawn witness.shape.width.val countValue
    (small witness) squareFits
  obtain ⟨budget,values⟩ := NativeGoldNttCompressionLayout.values drawn
  have atCount (width : ℕ) (equal : witness.entry.1.request.count.val = width) :
      NativeFieldVectorLaw.values goldilocksModulus budget width (phase witness.entry.1.request) world =
        some (fun index : Fin width => (witness.entry.1.state.values[index.val]?.getD 0 : Goldilocks)) := by
    cases equal
    exact values
  apply NativeGoldVectorEventLaw.collected_of_phase _ _ (phase witness.entry.1.request) world rfl
  refine ⟨budget,?_⟩
  rw [atCount _ countValue]
  intro lane
  unfold Witness.difference polynomial
  rw [dite_eq_left (small witness)]
  exact NativeGoldNttCompressionRounds.polynomial_roots _ _ _ witness.entry.2 _ paired witness.vanishes lane

/-- On the receipt-completed fibre, another witness for the same round, row
and side realises the root event of the reference witness on the reference
stream input. -/
theorem fixed {other : World} (left : Witness program read rounds lanes roundRate position round row side world)
    (right : Witness program read rounds lanes roundRate position round row side other)
    (fiber : (completed program position other).run = (completed program position world).run) :
    Collected left.shape.width.val (fun values => ∀ lane, left.difference.eval (values lane) = 0)
      (phase left.entry.1.request).pending.input other := by
  have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other fiber
  have same : (phase left.entry.1.request).pending.input = (phase right.entry.1.request).pending.input := by
    have leftRead := left.first.selected
    have rightRead := right.first.selected
    rw [left.atPosition] at leftRead
    rw [right.atPosition,old] at rightRead
    exact Option.some.inj (leftRead.symm.trans rightRead)
  have atFirst : (completed program left.first.position other).run = (completed program left.first.position world).run := by
    rw [left.atPosition]
    exact fiber
  obtain ⟨shapeEq,contextsEq,coEq,evEq,coefficientsEq,evaluationsEq,rowsEq,pairsEq⟩ :=
    NativeGoldNttCompressionFixation.fixation program left.tables right.tables left.parent right.parent left.shape right.shape
      left.co left.ev right.co right.ev left.proof right.proof left.fuel right.fuel world other left.work right.work
      left.sampled right.sampled left.history right.history left.framed right.framed left.width left.polynomialSize
      right.width right.polynomialSize round left.entry right.entry left.atRound right.atRound left.first same atFirst
      left.safe right.safe left.collisionSafe
  have keyEq : key side right.work.bound.contexts right.co.root right.ev.root =
      key side left.work.bound.contexts left.co.root left.ev.root := by
    rw [contextsEq,coEq,evEq]
  have differenceEq : right.difference = left.difference := by
    unfold Witness.difference
    apply polynomial_congr read side row shapeEq keyEq
    · rw [keyEq,congrArg Prod.snd old]
    · unfold received
      rw [coefficientsEq,evaluationsEq]
    · exact congrArg (List.map NativePrimeRequest.goldWord) rowsEq
    · exact pairsEq
    · rw [shapeEq]
  have event := collected right
  rw [differenceEq,← same] at event
  exact collected_congr (congrArg (fun shape : Shape => shape.width.val) shapeEq) _ _ _ event

/-- For a fixed round, row and side the witnesses of a receipt-completed fibre
have conditional probability at most `roundRate`. -/
theorem keyed (program : Program A) (read : Reader) (rounds lanes : ℕ) (roundRate : ENNReal) (position round row : ℕ)
    (side : Bool) (world : World) :
    (law[|{other | (completed program position other).run = (completed program position world).run}])
      {other | Nonempty (Witness program read rounds lanes roundRate position round row side other)} ≤ roundRate := by
  have replay : ObservationReplay.Replayable (completed program position) :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  by_cases hit : ∃ base, (completed program position base).run = (completed program position world).run ∧
      Nonempty (Witness program read rounds lanes roundRate position round row side base)
  · obtain ⟨base,baseEq,⟨left⟩⟩ := hit
    have fibers : {other | (completed program position other).run = (completed program position world).run} =
        {other | (completed program position other).run = (completed program position base).run} := by
      rw [baseEq]
    rw [fibers]
    obtain ⟨frames,encoded⟩ := input_frames left
    have bound := NativeGoldVectorEventLaw.conditional program base _ left.first frames encoded _
      (fun values => ∀ lane, left.difference.eval (values lane) = 0)
      (fun other => Nonempty (Witness program read rounds lanes roundRate position round row side other)) (by
        rintro other inside ⟨right⟩
        rw [left.atPosition] at inside
        exact fixed left right inside)
    rw [left.atPosition] at bound
    apply bound.trans
    exact (NativeGoldVectorEventLaw.roots_bound _ _ _ (difference_ne_zero left) (difference_degree left)).trans left.charge
  · have empty := FactorPosteriorMismatch.conditional_mono replay world
      (fun other => Nonempty (Witness program read rounds lanes roundRate position round row side other)) (fun _ => False) (by
        intro other inside occurred
        exact hit ⟨other,inside,occurred⟩)
    simp only [Set.ofPred_false,measure_empty] at empty
    exact empty.trans zero_le

/-- Rate of the kernel per input byte. -/
def rate (rounds lanes : ℕ) (roundRate : ENNReal) : ENNReal := rounds*(lanes*(2*roundRate))

/-- The hazard at a position is charged to the bytes of the stream input first
read there. -/
theorem conditional (program : Program A) (read : Reader) (rounds lanes : ℕ) (roundRate : ENNReal)
    (position : ℕ) (world : World) :
    (law[|{other | (completed program position other).run = (completed program position world).run}])
      {other | Hazard program read rounds lanes roundRate position other} ≤
        CompletedFirstReadKernel.score (rate rounds lanes roundRate) (runPrefix position program world).run := by
  have replay : ObservationReplay.Replayable (completed program position) :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  unfold CompletedFirstReadKernel.score ScalarEquationWork.selectedBytes
  cases selected : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run with
  | none =>
    have empty := FactorPosteriorMismatch.conditional_mono replay world (Hazard program read rounds lanes roundRate position)
      (fun _ => False) (by
      rintro other inside ⟨round,row,side,⟨right⟩⟩
      have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other inside
      have selection := right.first.selected
      rw [right.atPosition,old,selected] at selection
      cases selection)
    simp only [Set.ofPred_false,measure_empty] at empty
    exact empty.trans zero_le
  | some input =>
    by_cases positive : 1 ≤ input.length
    · apply (FactorPosteriorMismatch.conditional_mono replay world (Hazard program read rounds lanes roundRate position)
        (fun other => ∃ round ∈ List.range rounds, ∃ row ∈ List.range lanes, ∃ side ∈ [false,true],
          Nonempty (Witness program read rounds lanes roundRate position round row side other)) (by
          rintro other inside ⟨round,row,side,⟨right⟩⟩
          refine ⟨round,List.mem_range.mpr ((round_lt right).trans_le right.inRange),row,
            List.mem_range.mpr (right.rowBound.trans_le right.inLanes),side,?_,⟨right⟩⟩
          cases side <;> simp)).trans
      have sides (round row : ℕ) :
          (law[|{other | (completed program position other).run = (completed program position world).run}])
            {other | ∃ side ∈ [false,true],
              Nonempty (Witness program read rounds lanes roundRate position round row side other)} ≤ 2*roundRate := by
        apply (list_bound _ roundRate [false,true] _
          (fun side _ => keyed program read rounds lanes roundRate position round row side world)).trans
        simp only [List.length_cons,List.length_nil,zero_add,Nat.reduceAdd,Nat.cast_ofNat,le_refl]
      have rows (round : ℕ) :
          (law[|{other | (completed program position other).run = (completed program position world).run}])
            {other | ∃ row ∈ List.range lanes, ∃ side ∈ [false,true],
              Nonempty (Witness program read rounds lanes roundRate position round row side other)} ≤ lanes*(2*roundRate) := by
        apply (list_bound _ (2*roundRate) (List.range lanes) _ (fun row _ => sides round row)).trans
        rw [List.length_range]
      apply (list_bound _ (lanes*(2*roundRate)) (List.range rounds) _ (fun round _ => rows round)).trans
      rw [List.length_range]
      calc (rounds : ENNReal)*(lanes*(2*roundRate)) = 1*rate rounds lanes roundRate := by rw [one_mul,rate]
        _ ≤ (input.length : ENNReal)*rate rounds lanes roundRate :=
          mul_le_mul' (by exact_mod_cast positive) le_rfl
    · have empty := FactorPosteriorMismatch.conditional_mono replay world (Hazard program read rounds lanes roundRate position)
        (fun _ => False) (by
        rintro other inside ⟨round,row,side,⟨right⟩⟩
        have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other inside
        have selection := right.first.selected
        rw [right.atPosition,old,selected] at selection
        cases Option.some.inj selection
        exact positive (input_positive right))
      simp only [Set.ofPred_false,measure_empty] at empty
      exact empty.trans zero_le

/-- A witness persists through continuation when the continued program avoids
the receipt events. -/
theorem continued {B : Type} (witness : Witness program read rounds lanes roundRate position round row side world)
    (next : A → Program B) (safe : ¬ProgramReceiptCoverage.Bad (bind program next) world)
    (collisionSafe : ¬ProgramReceiptCollision.Bad (bind program next) world) :
    Nonempty (Witness (bind program next) read rounds lanes roundRate position round row side world) := by
  have active := witness.first.active
  rw [witness.atPosition] at active
  have same : (runPrefix position (bind program next) world).run.2 = (runPrefix position program world).run.2 :=
    congrArg Prod.snd (ProgramContinuationPrefix.active_bind program next position world _ active)
  have included : (run program world).run.2.Sublist (run (bind program next) world).run.2 := by
    rw [OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  exact ⟨{
    tables := witness.tables
    parent := witness.parent
    shape := witness.shape
    co := witness.co
    ev := witness.ev
    proof := witness.proof
    fuel := witness.fuel
    work := witness.work
    sampled := witness.sampled
    history := witness.history.trans included
    framed := witness.framed
    width := witness.width
    polynomialSize := witness.polynomialSize
    inRange := witness.inRange
    inLanes := witness.inLanes
    rowBound := witness.rowBound
    charge := witness.charge
    entry := witness.entry
    atRound := witness.atRound
    first := ProgramContinuationPrefix.first witness.first next
    atPosition := witness.atPosition
    nonzero := by rw [same]; exact witness.nonzero
    vanishes := by rw [same]; exact witness.vanishes
    safe := safe
    collisionSafe := collisionSafe }⟩

/-- The hazard persists through continuation outside the receipt events. -/
theorem hazard_continued {B : Type} (next : A → Program B)
    (hazard : Hazard program read rounds lanes roundRate position world)
    (safe : ¬ProgramReceiptCoverage.Bad (bind program next) world)
    (collisionSafe : ¬ProgramReceiptCollision.Bad (bind program next) world) :
    Hazard (bind program next) read rounds lanes roundRate position world := by
  obtain ⟨round,row,side,⟨witness⟩⟩ := hazard
  exact ⟨round,row,side,continued witness next safe collisionSafe⟩

/-- Private coins at one instruction horizon: the hazard of the machine
program is charged to expected specified work. -/
theorem prefix_bound (read : Reader) (rounds lanes : ℕ) (roundRate : ENNReal) (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (fuel : ℕ) :
    (coins.prod law) {execution : PrivateCoinReplay.Tape × World |
        ∃ position, Hazard (InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel) read
          rounds lanes roundRate position execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData*rate rounds lanes roundRate :=
  CompletedFirstReadKernel.prefix_bound (rate rounds lanes roundRate)
    (fun machine position world => Hazard machine read rounds lanes roundRate position world)
    (fun machine position world => conditional machine read rounds lanes roundRate position world)
    coins code publicData privateData fuel

/-- Per-round rate of the calibrated width. -/
def productionRoundRate : ENNReal := (((2*4-1 : ℕ) : ENNReal)/Fintype.card Goldilocks)^4

/-- The calibrated rate (8 rounds, 4 rows, 2 sides) is `64*(7/q)^4`. -/
theorem production_rate_eq : rate 8 4 productionRoundRate = 64*((7 : ENNReal)/(goldilocksModulus : ℕ))^4 := by
  unfold rate productionRoundRate
  rw [ZMod.card,← mul_assoc,← mul_assoc]
  norm_num

theorem production_rate : rate 8 4 productionRoundRate ≤ 1/(2 : ENNReal)^238 := by
  rw [production_rate_eq]
  have finite : (64 : NNReal)*((7 : NNReal)/(goldilocksModulus : ℕ))^4 ≤ 1/(2 : NNReal)^238 := by
    rw [← NNReal.coe_le_coe]
    norm_num [NativeFields.goldilocksModulus]
  have modulus : (goldilocksModulus : NNReal) ≠ 0 := by
    norm_num [NativeFields.goldilocksModulus]
  have power : (2 : NNReal)^238 ≠ 0 := pow_ne_zero _ (by norm_num)
  simpa only [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_div modulus,ENNReal.coe_div power,
    ENNReal.coe_ofNat,ENNReal.coe_natCast,ENNReal.coe_one] using (ENNReal.coe_le_coe.mpr finite)

end
end FormalProof4FHE.HasteBoots.NativeGoldNttCompressionKernel
