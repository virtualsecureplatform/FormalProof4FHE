module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputCandidate
public import FormalProof4FHE.HasteBoots.OracleFiberOuterBound
public import FormalProof4FHE.HasteBoots.ProgramObservationClock
@[expose] public section

/-! An original known-input compression erasure is charged at the first
positive stream read of its selected native request, including prequeries. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputLifetime
open InputIndexedOracle (World law)
open OracleProgram (Program run runPrefix)
open NativeGoldKeySwitchInput (Context Work)
open NativeGoldKeySwitchInputCandidate (Decoder difference)
open NativeGoldKeySwitchSampling (request phase)
open NativeRootMessage (Digest)
open MeasureTheory ProbabilityTheory
noncomputable section

abbrev draw (width : NativeUsizeMessage.Usize) (parent : NativeTranscript.Transcript)
    (state : NativeFieldVector.State) (after : NativeTranscript.Transcript)
    (pair : NativeGoldCoefficientsQuery.Pair) : NativeGoldKeySwitchReceiptSequence.Entry :=
  (⟨request width parent, state, after⟩, pair)

structure Witness {A Memory : Type} (program : Program A) (width : NativeUsizeMessage.Usize)
    {arity : ℕ} (decoder : Decoder arity width.val) (dummy : Digest) (world : World) where
  ctx : Context
  single : NativeGoldPcsProgram.Scheduler Memory
  memory : Memory
  work : Work
  progress : NativeGoldRelationOpenings.Progress Memory
  computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress)
  observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2
  framed : NativeTranscriptFraming.Framed ctx.parent
  size : ctx.table.values.length ≤ 2048
  ordinal : Fin (ctx.input.parameters 3).numVariables.val
  parent : NativeTranscript.Transcript
  state : NativeFieldVector.State
  after : NativeTranscript.Transcript
  pair : NativeGoldCoefficientsQuery.Pair
  entryAt : work.sampled.entries[ordinal.val]? = some (draw width parent state after pair)
  checked : NativeGoldNttRelationSampling.Checked ctx.fieldFuel world (draw width parent state after pair)
  remaining : ℕ
  table : MatrixFold.Cube (remaining+1) → Fin width.val → NativeFields.Goldilocks
  incoming : ((work.sampled.pairs.take ordinal.val).map (NativeGoldPackedMeaning.pairValue width.val)).foldl
    PackedSumcheckSubclaim.Query.partialFoldStep
      ⟨arity, difference decoder work.bound.context ctx.input.proof.input (run program world).run.2 ctx.table.values⟩ =
    ⟨remaining+1, table⟩
  nonzero : table ≠ 0
  killed : MatrixFold.foldFirst (NativeGoldPackedMeaning.pairValue width.val pair) table = 0
  first : ProgramFirstStreamRead.First program world (phase (request width parent)).pending.input
  safe : ¬ ProgramReceiptCoverage.Bad program world
  collisionSafe : ¬ ProgramReceiptCollision.Bad program world

def Event {A Memory : Type} (program : Program A) (width : NativeUsizeMessage.Usize)
    {arity : ℕ} (decoder : Decoder arity width.val) (dummy : Digest) (position : ℕ) (world : World) : Prop :=
  ∃ witness : Witness (Memory := Memory) program width decoder dummy world, witness.first.position = position

/-- A false source table that agrees with the original known-input fold
produces an actual position in the lifetime event. -/
theorem witness_of_agreement {A Memory : Type} (program : Program A) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    (positive : (ctx.input.parameters 3).width.val ≠ 0)
    {arity : ℕ} (decoder : Decoder arity (ctx.input.parameters 3).width.val) (dummy : Digest)
    (query : PackedSumcheckSubclaim.Query NativeFields.Goldilocks (ctx.input.parameters 3).width.val arity)
    (sampled : query.toList = work.sampled.pairs.map (NativeGoldPackedMeaning.pairValue (ctx.input.parameters 3).width.val))
    (different : difference decoder work.bound.context ctx.input.proof.input (run program world).run.2 ctx.table.values ≠ 0)
    (agrees : query.fold (NativeGoldKeySwitchInputCandidate.source decoder work.bound.context ctx.input.proof.input (run program world).run.2) =
      query.fold (fun cell => NativeGoldPackedMeaning.value ⟨arity, (ctx.input.parameters 3).width.val, ctx.table.values⟩
        (FlatMatrixFold.index arity cell).val))
    (safe : ¬ ProgramReceiptCoverage.Bad program world) (noCollision : ¬ ProgramReceiptCollision.Bad program world) :
    ∃ position, Event (Memory := Memory) program (ctx.input.parameters 3).width decoder dummy position world := by
  let candidate := NativeGoldKeySwitchInputCandidate.source decoder work.bound.context ctx.input.proof.input (run program world).run.2
  let reference : MatrixFold.Cube arity → Fin (ctx.input.parameters 3).width.val → NativeFields.Goldilocks :=
    fun cell => NativeGoldPackedMeaning.value ⟨arity, (ctx.input.parameters 3).width.val, ctx.table.values⟩
      (FlatMatrixFold.index arity cell).val
  have unequal : candidate ≠ reference := by
    intro same
    apply different
    change (fun cell => candidate cell - reference cell) = 0
    rw [same]
    funext cell
    exact sub_self _
  obtain ⟨round, entry, _, found, _, checked, prior, remaining, table, priorEntries, requested, _, folded,
    nonzero, killed, ⟨first⟩⟩ := NativeGoldKeySwitchInput.compression_agreement_first_read program ctx single memory world
      work progress computed observed positive query sampled reference candidate unequal agrees
  have origin := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) computed
  have trace := NativeGoldKeySwitchSampling.compress_trace (ctx.input.parameters 3).width ctx.fieldFuel
    (ctx.input.parameters 3).numVariables.val ⟨work.bound.parent, []⟩ world
  have count := (trace.completed work.sampled origin.2.1).1
  change work.sampled.entries.length = 0 + (ctx.input.parameters 3).numVariables.val at count
  have inside := (List.getElem?_eq_some_iff.mp found).1
  let index : Fin (ctx.input.parameters 3).numVariables.val := ⟨round.val, by omega⟩
  rcases entry with ⟨⟨originalRequest, state, after⟩, pair⟩
  change originalRequest = request (ctx.input.parameters 3).width prior.parent at requested
  subst originalRequest
  have incoming : ((work.sampled.pairs.take index.val).map (NativeGoldPackedMeaning.pairValue (ctx.input.parameters 3).width.val)).foldl
      PackedSumcheckSubclaim.Query.partialFoldStep
        ⟨arity, difference decoder work.bound.context ctx.input.proof.input (run program world).run.2 ctx.table.values⟩ =
      ⟨remaining+1, table⟩ := by
    unfold difference
    simpa only [NativeGoldNttRelationSampling.Compression.pairs, priorEntries, List.map_take, index, candidate, reference] using folded
  exact ⟨first.position, ⟨⟨ctx, single, memory, work, progress, computed, observed, framed, size, index, prior.parent,
    state, after, pair, found, checked, remaining, table, incoming, nonzero, killed, first, safe, noCollision⟩, rfl⟩⟩

/-- The original receipt may present the same width through its own
parameter record. Transport preserves the exact decoder and witness event. -/
theorem witness_of_agreement_at_width {A Memory : Type} (program : Program A) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    (width : NativeUsizeMessage.Usize) (sameWidth : width = (ctx.input.parameters 3).width)
    (positive : width.val ≠ 0)
    {arity : ℕ} (decoder : Decoder arity width.val) (dummy : Digest)
    (query : PackedSumcheckSubclaim.Query NativeFields.Goldilocks width.val arity)
    (sampled : query.toList = work.sampled.pairs.map (NativeGoldPackedMeaning.pairValue width.val))
    (different : difference decoder work.bound.context ctx.input.proof.input (run program world).run.2 ctx.table.values ≠ 0)
    (agrees : query.fold (NativeGoldKeySwitchInputCandidate.source decoder work.bound.context ctx.input.proof.input (run program world).run.2) =
      query.fold (fun cell => NativeGoldPackedMeaning.value ⟨arity, width.val, ctx.table.values⟩
        (FlatMatrixFold.index arity cell).val))
    (safe : ¬ ProgramReceiptCoverage.Bad program world) (noCollision : ¬ ProgramReceiptCollision.Bad program world) :
    ∃ position, Event (Memory := Memory) program width decoder dummy position world := by
  subst width
  exact witness_of_agreement program ctx single memory world work progress computed observed framed size positive
    decoder dummy query sampled different agrees safe noCollision

theorem reference_evaluation (arity width : ℕ) (words : List NativeFieldRepresentation.GoldWord)
    (pairs : List NativeGoldCoefficientsQuery.Pair) (value : List NativeFieldRepresentation.GoldWord)
    (computed : NativeGoldPackedFold.evaluate ⟨arity, width, words⟩ pairs = some value) :
    ∃ query : PackedSumcheckSubclaim.Query NativeFields.Goldilocks width arity,
      query.toList = pairs.map (NativeGoldPackedMeaning.pairValue width) ∧
      value.map NativeFieldRepresentation.goldValue = List.ofFn (query.fold
        (fun cell => NativeGoldPackedMeaning.value ⟨arity, width, words⟩ (FlatMatrixFold.index arity cell).val)) := by
  have count := (NativeGoldPackedFoldQuery.domain _ _ _ computed).2.1
  let native := NativeGoldPackedFoldQuery.query width pairs
  let reference := fun cell => NativeGoldPackedMeaning.value ⟨arity, width, words⟩ (FlatMatrixFold.index arity cell).val
  let query := QueryReindex.query count native
  have eval := NativeGoldPackedFoldQuery.evaluation _ _ _ computed
  have indices : (fun cell => NativeGoldPackedMeaning.value ⟨arity, width, words⟩
      (FlatMatrixFold.index pairs.length cell).val) = QueryReindex.source count reference := by
    funext cell
    simp only [QueryReindex.source, reference, NativeGoldKeySwitchPacking.index_transport]
  refine ⟨query, ?_, ?_⟩
  · simp only [query, QueryReindex.toList, native, NativeGoldPackedFoldQuery.query_list]
  · rw [indices, QueryReindex.fold] at eval
    exact eval

theorem query_eq_of_list {F : Type} {width arity : ℕ}
    (left right : PackedSumcheckSubclaim.Query F width arity) (same : left.toList = right.toList) :
    left = right := by
  induction left with
  | nil => cases right; rfl
  | cons pair tail ih =>
    cases right with
    | cons otherPair otherTail =>
      change pair :: tail.toList = otherPair :: otherTail.toList at same
      obtain ⟨head, rest⟩ := List.cons.inj same
      rw [head, ih otherTail rest]

/-- The typed input-fold matrices identify the exact field query interpreted
from the accepted receipt. -/
theorem matches_interpreted_query {Memory : Type} (receipt : NativeGoldRelationOpenings.Receipt Memory)
    {width arity : ℕ} (query : PackedSumcheckSubclaim.Query NativeFields.Goldilocks width arity)
    (matrices : query.toList = receipt.call.query.models.map (NativeGoldPackedMeaning.pairValue width))
    (actual : ExtensionQuery.Broadcast NativeFields.Goldilocks width arity)
    (read : NativeGoldCoefficientsQuery.interpret width arity ⟨receipt.call.query.models, none⟩ = some actual) :
    query = actual.query := by
  apply query_eq_of_list
  exact matrices.trans (QueryRectangularNativeMeaning.interpreted_list width arity _ actual read).symm

/-- If the decoded source disagrees with the public reference, the exact
accepted known-input opening supplies a wrong native claim or an adaptive
compression erasure, up to the whole-program receipt events. -/
theorem accepted_claim_alternatives {A Memory : Type} (program : Program A) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    (positive : (ctx.input.parameters 3).width.val ≠ 0)
    {arity : ℕ} (decoder : Decoder arity (ctx.input.parameters 3).width.val) (dummy : Digest)
    (arityEq : ctx.table.numVars = arity) (width : ctx.table.width = (ctx.input.parameters 3).width.val)
    (different : difference decoder work.bound.context ctx.input.proof.input (run program world).run.2 ctx.table.values ≠ 0) :
    ∃ (receipt : NativeGoldRelationOpenings.Receipt Memory)
      (query : PackedSumcheckSubclaim.Query NativeFields.Goldilocks (ctx.input.parameters 3).width.val arity),
      receipt ∈ progress.receipts ∧ receipt.call.index = 0 ∧
      receipt.call.source = ⟨ctx.input.parameters 3, ctx.input.proof.input⟩ ∧ receipt.call.query = work.query ∧
      query.toList = receipt.call.query.models.map (NativeGoldPackedMeaning.pairValue (ctx.input.parameters 3).width.val) ∧
      NativeGoldRelationOpenings.Checked ctx.tables ctx.fieldFuel single ctx.workerFuel world receipt ∧
      (receipt.call.value.val.map NativeFieldRepresentation.goldValue ≠
        List.ofFn (query.fold (NativeGoldKeySwitchInputCandidate.source decoder work.bound.context ctx.input.proof.input (run program world).run.2)) ∨
        (∃ position, Event (Memory := Memory) program (ctx.input.parameters 3).width decoder dummy position world) ∨
        ProgramReceiptCoverage.Bad program world ∨ ProgramReceiptCollision.Bad program world) := by
  classical
  obtain ⟨receipt, member, index, receiptSource, receiptQuery, evaluated, checked⟩ :=
    NativeGoldKeySwitchInput.known_input_receipt ctx single memory world work progress computed
  have table : ctx.table = ⟨arity, (ctx.input.parameters 3).width.val, ctx.table.values⟩ := by
    rw [←arityEq, ←width]
  rw [table] at evaluated
  obtain ⟨query, sampled, reference⟩ := reference_evaluation _ _ _ _ _ evaluated
  have origin := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) computed
  have models := (NativeGoldKeySwitchInput.prepare_spec ctx work.bound work.sampled work origin.2.2.1).2.2.1
  have actualQuery : query.toList = receipt.call.query.models.map
      (NativeGoldPackedMeaning.pairValue (ctx.input.parameters 3).width.val) := by
    rw [receiptQuery, models]
    exact sampled
  refine ⟨receipt, query, member, index, receiptSource, receiptQuery, actualQuery, checked, ?_⟩
  by_cases equal : receipt.call.value.val.map NativeFieldRepresentation.goldValue =
      List.ofFn (query.fold (NativeGoldKeySwitchInputCandidate.source decoder work.bound.context ctx.input.proof.input (run program world).run.2))
  · right
    by_cases coverage : ProgramReceiptCoverage.Bad program world
    · exact Or.inr (Or.inl coverage)
    by_cases collision : ProgramReceiptCollision.Bad program world
    · exact Or.inr (Or.inr collision)
    exact Or.inl (witness_of_agreement program ctx single memory world work progress computed observed framed size positive
      decoder dummy query sampled different (List.ofFn_injective (equal.symm.trans reference)) coverage collision)
  · exact Or.inl equal

def score {A : Type} (packet : (Program A ⊕ A) × List NativeTranscript.Observation) : ENNReal :=
  if (CausalStreamExposure.firstRead OracleProgramMachine.step packet).isSome then (1 : ENNReal)/2^244 else 0

theorem conditional {A Memory : Type} (program : Program A) (width : NativeUsizeMessage.Usize)
    (widthFour : width.val = 4) {arity : ℕ} (decoder : Decoder arity width.val) (dummy : Digest)
    (position : ℕ) (world : World) :
    let past := ReceiptCandidateCompletion.extend (fun other => runPrefix position program other)
    let event := {other | Event (Memory := Memory) program width decoder dummy position other}
    (law[|{other | (past other).run = (past world).run}]) event ≤ score (runPrefix position program world).run := by
  dsimp only
  let past := ReceiptCandidateCompletion.extend (fun other => runPrefix position program other)
  let event := Event (Memory := Memory) program width decoder dummy position
  let replay := ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  by_cases hit : ∃ other, (past other).run = (past world).run ∧ event other
  · obtain ⟨base, baseEq, left, leftAt⟩ := hit
    have packets := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world base baseEq
    have selected := left.first.selected
    rw [leftAt, packets] at selected
    rw [score, selected]
    change (law[|{other | (past other).run = (past world).run}]) {other | event other} ≤ (1 : ENNReal)/2^244
    have fibers : {other | (past other).run = (past world).run} = {other | (past other).run = (past base).run} := by
      rw [baseEq]
    rw [fibers]
    have parentFramed := NativeGoldKeySwitchInputFrames.compression_request_framed left.ctx left.single left.memory base
      left.work left.progress left.computed left.framed left.size left.ordinal.val _ left.entryAt
    obtain ⟨frames, bytes, _⟩ := parentFramed
    have bound := NativeGoldKeySwitchInputCandidate.conditional_completed_erasure program base width widthFour
      left.parent left.first frames bytes left.table left.nonzero {other | event other}
    have bounded := bound (by
      intro other fiber occurred
      change (ReceiptCandidateCompletion.extend (fun candidate => runPrefix left.first.position program candidate) other).run =
        (ReceiptCandidateCompletion.extend (fun candidate => runPrefix left.first.position program candidate) base).run at fiber
      obtain ⟨right, rightAt⟩ := occurred
      have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix left.first.position program candidate) base other fiber
      have otherSelected := right.first.selected
      have earlierSelected := left.first.selected
      rw [rightAt, ←leftAt, old, earlierSelected] at otherSelected
      have same := Option.some.inj otherSelected
      have incoming := NativeGoldKeySwitchInputCandidate.incoming_on_fiber program decoder dummy left.ctx right.ctx
        left.single right.single left.memory right.memory base other left.work right.work left.progress right.progress
        left.computed right.computed left.observed right.observed left.framed right.framed left.size right.size
        left.ordinal right.ordinal _ _ left.entryAt right.entryAt same left.first fiber left.safe right.safe left.collisionSafe
      exact ⟨right.parent, right.ctx.fieldFuel, right.state, right.after, right.pair, same, right.checked,
        right.remaining, right.table, left.incoming.symm.trans (incoming.trans right.incoming), right.killed⟩)
    rw [leftAt] at bounded
    exact bounded
  · have included := FactorPosteriorMismatch.conditional_mono replay world event (fun _ => False) (by
      intro other fiber occurs
      exact hit ⟨other, fiber, occurs⟩)
    simp only [Set.ofPred_false, measure_empty] at included
    exact included.trans bot_le

theorem position_bound {A Memory : Type} (program : Program A) (width : NativeUsizeMessage.Usize)
    (widthFour : width.val = 4) {arity : ℕ} (decoder : Decoder arity width.val) (dummy : Digest) (position : ℕ) :
    law {other | Event (Memory := Memory) program width decoder dummy position other} ≤
      ∫⁻ world, score (runPrefix position program world).run ∂law := by
  apply OracleFiberOuterBound.score_bound (ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program))
    _ (fun packet => score packet.1.1)
  exact conditional program width widthFour decoder dummy position

theorem lifetime_bound {A Memory : Type} (program : Program A) (width : NativeUsizeMessage.Usize)
    (widthFour : width.val = 4) {arity : ℕ} (decoder : Decoder arity width.val) (dummy : Digest) :
    law {world | ∃ position, Event (Memory := Memory) program width decoder dummy position world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^244) ∂law := by
  have union : {world | ∃ position, Event (Memory := Memory) program width decoder dummy position world} =
      ⋃ position : ℕ, {world | Event (Memory := Memory) program width decoder dummy position world} := by
    ext world
    simp
  rw [union]
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum (position_bound program width widthFour decoder dummy)).trans
  rw [←lintegral_tsum (fun position =>
    (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) score).aemeasurable)]
  apply lintegral_mono
  intro world
  apply ProgramObservationClock.score_sum program world score
  · intro packet
    unfold score
    split
    · exact le_rfl
    · exact bot_le
  · intro packet absent
    simp only [score, CausalStreamExposure.firstRead, absent, Option.isSome_none, Bool.false_eq_true, ite_false]

/-- A single charge for each receipt event covers their use across the
whole known-input compression lifetime. -/
theorem lifetime_with_receipts {A Memory : Type} (program : Program A) (width : NativeUsizeMessage.Usize)
    (widthFour : width.val = 4) {arity : ℕ} (decoder : Decoder arity width.val) (dummy : Digest) :
    law {world | (∃ position, Event (Memory := Memory) program width decoder dummy position world) ∨
      ProgramReceiptCoverage.Bad program world ∨ ProgramReceiptCollision.Bad program world} ≤
      ((∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^244) ∂law) +
        ∫⁻ world, ProgramReceiptCoverage.totalCharge program world ∂law) +
        ∫⁻ world, ProgramReceiptCollision.totalCharge program world ∂law := by
  let event := {world | ∃ position, Event (Memory := Memory) program width decoder dummy position world}
  have union : {world | (∃ position, Event (Memory := Memory) program width decoder dummy position world) ∨
      ProgramReceiptCoverage.Bad program world ∨ ProgramReceiptCollision.Bad program world} =
      (event ∪ {world | ProgramReceiptCoverage.Bad program world}) ∪
        {world | ProgramReceiptCollision.Bad program world} := by
    ext world
    exact or_assoc.symm
  rw [union]
  exact (ProgramReceiptCollision.combined_le program event).trans
    (add_le_add (add_le_add (lifetime_bound program width widthFour decoder dummy) le_rfl) le_rfl)


/-- A finite family of checkpoint decoders may be selected after the
compression draw. Every member is fixed before the read on its own fiber.
The two whole-program receipt charges are paid once for the entire family. -/
theorem finite_family_bound {A Memory I : Type} [Fintype I] (program : Program A)
    (width : NativeUsizeMessage.Usize) (widthFour : width.val = 4)
    {arity : ℕ} (decoders : I → Decoder arity width.val) (dummy : Digest) :
    law {world | (∃ index position, Event (Memory := Memory) program width (decoders index) dummy position world) ∨
      ProgramReceiptCoverage.Bad program world ∨ ProgramReceiptCollision.Bad program world} ≤
      ((Fintype.card I : ENNReal) *
        (∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^244) ∂law) +
        ∫⁻ world, ProgramReceiptCoverage.totalCharge program world ∂law) +
        ∫⁻ world, ProgramReceiptCollision.totalCharge program world ∂law := by
  let localEvent (index : I) := {world | ∃ position, Event (Memory := Memory) program width (decoders index) dummy position world}
  let event := ⋃ index, localEvent index
  have union : {world | (∃ index position, Event (Memory := Memory) program width (decoders index) dummy position world) ∨
      ProgramReceiptCoverage.Bad program world ∨ ProgramReceiptCollision.Bad program world} =
      (event ∪ {world | ProgramReceiptCoverage.Bad program world}) ∪
        {world | ProgramReceiptCollision.Bad program world} := by
    ext world
    simp only [event, localEvent, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_union]
    exact or_assoc.symm
  have work : law event ≤ (Fintype.card I : ENNReal) *
      (∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^244) ∂law) := by
    have bound := (measure_iUnion_le localEvent (μ := law)).trans
      (ENNReal.tsum_le_tsum (fun index => lifetime_bound program width widthFour (decoders index) dummy))
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using bound
  rw [union]
  exact (ProgramReceiptCollision.combined_le program event).trans (add_le_add (add_le_add work le_rfl) le_rfl)


end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputLifetime
