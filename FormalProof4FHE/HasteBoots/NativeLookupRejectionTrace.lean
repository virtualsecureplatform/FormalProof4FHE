module

public import FormalProof4FHE.HasteBoots.NativeLookupBatchFuel
public import FormalProof4FHE.HasteBoots.LookupCompressionReceipt
public import FormalProof4FHE.HasteBoots.LookupDrawReceiptBatch
public import FormalProof4FHE.HasteBoots.LookupCompressionCount
public import FormalProof4FHE.HasteBoots.LookupJobReceiptPrefix
public import FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead
public import FormalProof4FHE.HasteBoots.ParentFactorFiber
public import FormalProof4FHE.HasteBoots.ReceiptDigestFixation
public import FormalProof4FHE.HasteBoots.ProgramReceiptCollision

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeLookupRejectionTrace

open NativeFields (BabyBear babyBearModulus)
open NativeExtensionFields (BabyBear6 babyBearBasis)
open NativeLookupChallenge (Machine Draw tableAt allowed)
open InputIndexedOracle (World)

/-- A rejected draw belongs to the actual compression row table and follows
the compression draw that determines that table. -/
structure Rejected (width : ℕ) (rows : List (List BabyBear)) (selection : Machine BabyBear6) : Type where
  compression : Draw BabyBear6
  reciprocal : Draw BabyBear6
  tail : List (Draw BabyBear6)
  ordered : selection.draws = compression :: tail
  inTail : reciprocal ∈ tail
  compressionValue : compression.value = TypedFieldRequest.scalarValue babyBearBasis compression.coefficients.values
  reciprocalValue : reciprocal.value = TypedFieldRequest.scalarValue babyBearBasis reciprocal.coefficients.values
  excluded : allowed (tableAt rows width compression.value) reciprocal.value = false

private def HeadMatches (selection : Machine BabyBear6) : Prop :=
  match selection.control with
  | .compression _ => True
  | .reciprocal y _ _ _ | .finished y _ _ _ _ =>
    ∃ first rest, selection.draws = first :: rest ∧ first.value = y ∧
      first.value = TypedFieldRequest.scalarValue babyBearBasis first.coefficients.values

private def Rejected.append {width : ℕ} {rows : List (List BabyBear)} {small big : Machine BabyBear6}
    (witness : Rejected width rows small) (added : List (Draw BabyBear6))
    (draws : big.draws = small.draws ++ added) : Rejected width rows big :=
  ⟨witness.compression, witness.reciprocal, witness.tail ++ added,
    by rw [draws, witness.ordered, List.cons_append], List.mem_append_left _ witness.inTail,
    witness.compressionValue, witness.reciprocalValue, witness.excluded⟩

private theorem tick_trace (width : ℕ) (rows : List (List BabyBear)) (selection : Machine BabyBear6)
    (world : World) (head : HeadMatches selection)
    (valid : NativeLookupChallenge.SelectionValid width rows selection)
    (counts : NativeLookupChallenge.CountsValid selection)
    (known : 0 < selection.rejected → Nonempty (Rejected width rows selection)) :
    let next := (NativeLookupChallenge.tickExecute babyBearBasis 31 width rows selection world).1
    HeadMatches next ∧ (0 < next.rejected → Nonempty (Rejected width rows next)) := by
  intro next
  rcases selection with ⟨control, draws, rejected⟩
  cases control with
  | finished => exact ⟨head, known⟩
  | compression field =>
    have empty : draws = [] := counts.1
    have zero : rejected = 0 := counts.2
    unfold next
    simp only [NativeLookupChallenge.tickExecute]
    split <;> dsimp only [HeadMatches]
    · exact ⟨True.intro, fun positive => (by omega : False).elim⟩
    next coefficients transcript _ =>
      constructor
      · refine ⟨⟨TypedFieldRequest.scalarValue babyBearBasis coefficients.values, coefficients⟩, [], ?_, rfl, rfl⟩
        rw [empty]
        rfl
      · intro positive
        exact (by omega : False).elim
  | reciprocal y weights table field =>
    obtain ⟨first, rest, ordered, value, decoded⟩ := head
    change draws = first :: rest at ordered
    unfold next
    simp only [NativeLookupChallenge.tickExecute]
    split <;> dsimp only [HeadMatches]
    · refine ⟨⟨first, rest, ordered, value, decoded⟩, ?_⟩
      intro positive
      obtain ⟨prior⟩ := known positive
      exact ⟨prior.append [] (List.append_nil _).symm⟩
    next coefficients transcript _ =>
      by_cases rejectedCheck : allowed table (TypedFieldRequest.scalarValue babyBearBasis coefficients.values) = true
      · rw [ite_eq_left rejectedCheck]
        refine ⟨⟨first, rest ++ [_], by rw [ordered, List.cons_append], value, decoded⟩, ?_⟩
        intro positive
        obtain ⟨prior⟩ := known positive
        exact ⟨prior.append [_] rfl⟩
      · rw [ite_eq_right rejectedCheck]
        let draw : Draw BabyBear6 := ⟨TypedFieldRequest.scalarValue babyBearBasis coefficients.values, coefficients⟩
        refine ⟨⟨first, rest ++ [draw], by rw [ordered, List.cons_append], value, decoded⟩, ?_⟩
        intro _
        have frozen : tableAt rows width first.value = table := by
          rw [value]
          exact congrArg (fun ws => rows.map (NativeLookupChallenge.compress ws)) valid.1.symm |>.trans valid.2.symm
        exact ⟨⟨first, draw, rest ++ [draw], by rw [ordered, List.cons_append],
          List.mem_append_right _ List.mem_cons_self, decoded, rfl,
          by rw [frozen]; exact Bool.eq_false_iff.mpr rejectedCheck⟩⟩

/-- A positive rejection counter exposes the literal forbidden reciprocal
in the initialized selection, even when that selection never finishes. -/
theorem initialized_rejection (width fuel : ℕ) (rows : List (List BabyBear))
    (parent : NativeTranscript.Transcript) (world : World) :
    let initial := (NativeLookupChallenge.initialExecute (K := BabyBear6) babyBearModulus 6 31 parent).1
    let actual := (NativeLookupChallenge.execute babyBearBasis 31 width rows fuel initial world).1
    0 < actual.rejected → Nonempty (Rejected width rows actual) := by
  have preserve (selection : Machine BabyBear6) (budget : ℕ)
      (head : HeadMatches selection) (valid : NativeLookupChallenge.SelectionValid width rows selection)
      (counts : NativeLookupChallenge.CountsValid selection)
      (known : 0 < selection.rejected → Nonempty (Rejected width rows selection)) :
      let actual := (NativeLookupChallenge.execute babyBearBasis 31 width rows budget selection world).1
      HeadMatches actual ∧ (0 < actual.rejected → Nonempty (Rejected width rows actual)) := by
    induction budget generalizing selection with
    | zero => exact ⟨head, known⟩
    | succ budget ih =>
      have tick := tick_trace width rows selection world head valid counts known
      exact ih _ tick.1
        (NativeLookupChallenge.tick_selection babyBearBasis 31 width rows selection world valid)
        (NativeLookupChallenge.tick_counts babyBearBasis 31 width rows selection world counts) tick.2
  intro initial actual rejected
  exact (preserve initial fuel True.intro True.intro ⟨rfl, rfl⟩ (fun bad => (Nat.lt_irrefl 0 bad).elim)).2 rejected

/-- The actual rejected value is either zero or the negative of a row of
the public compressed table. -/
theorem Rejected.zero_or_pole {width : ℕ} {rows : List (List BabyBear)} {selection : Machine BabyBear6}
    (witness : Rejected width rows selection) :
    witness.reciprocal.value = 0 ∨ ∃ pole ∈ tableAt rows width witness.compression.value,
      witness.reciprocal.value = -pole := by
  classical
  by_contra good
  have passes : allowed (tableAt rows width witness.compression.value) witness.reciprocal.value = true := by
    apply (NativeLookupChallenge.allowed_iff _ _).mpr
    refine ⟨fun zero => good (Or.inl zero), ?_⟩
    intro pole member sum
    exact good (Or.inr ⟨pole, member, eq_neg_of_add_eq_zero_left sum⟩)
  rw [witness.excluded] at passes
  contradiction

/-- For fixed compression, the rejected values are drawn from a finite
target with at most one value per row, plus zero. -/
theorem Rejected.decoded_target {width : ℕ} {rows : List (List BabyBear)} {selection : Machine BabyBear6}
    (witness : Rejected width rows selection) :
    let compression := TypedFieldRequest.scalarValue babyBearBasis witness.compression.coefficients.values
    let reciprocal := TypedFieldRequest.scalarValue babyBearBasis witness.reciprocal.coefficients.values
    let targets := (0 :: (tableAt rows width compression).map Neg.neg).toFinset
    reciprocal ∈ targets ∧ targets.card ≤ rows.length + 1 := by
  dsimp only
  constructor
  · rw [← witness.compressionValue, ← witness.reciprocalValue]
    rw [List.mem_toFinset, List.mem_cons]
    exact witness.zero_or_pole.imp id (fun ⟨pole, present, equal⟩ =>
      List.mem_map.mpr ⟨pole, present, equal.symm⟩)
  · refine (List.toFinset_card_le _).trans ?_
    simp [tableAt]

theorem Rejected.group {width : ℕ} {rows : List (List BabyBear)} {selection : Machine BabyBear6}
    (witness : Rejected width rows selection) (labels : LookupReceiptLabels.Labels selection) :
    LookupReceiptLabels.Group selection.draws := by
  cases state : selection.control <;> simp only [LookupReceiptLabels.Labels, state] at labels
  · have impossible := labels.2.symm.trans witness.ordered
    contradiction
  · exact labels.2
  · exact labels

/-- The reciprocal request quotes the receipt of the compression draw. -/
theorem Rejected.quoted_compression {width : ℕ} {rows : List (List BabyBear)} {selection : Machine BabyBear6}
    (witness : Rejected width rows selection) (labels : LookupReceiptLabels.Labels selection)
    (world : World) (earlier : List TranscriptFrame.Frame)
    (before : LookupDrawReceiptOrder.Before world earlier selection.draws) :
    LookupCompressionReceipt.latest witness.reciprocal.coefficients.phase.pending.input =
      some (ReceiptFrameView.frame world witness.compression.coefficients.phase) := by
  obtain ⟨head, tail, draws, hashLabel, reciprocalLabels⟩ := witness.group labels
  have aligned := List.cons.inj (draws.symm.trans witness.ordered)
  obtain ⟨rfl, rfl⟩ := aligned
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp witness.inTail
  rw [witness.ordered] at before
  exact LookupCompressionReceipt.at_offset world earlier _ _ before hashLabel reciprocalLabels
    (index + 1) witness.reciprocal (by simpa only [List.getElem?_cons_succ] using found) (Nat.zero_lt_succ _)

/-- Under receipt coverage, the program has named the compression payload
before its first read of the rejected reciprocal stream. -/
theorem Rejected.compression_named_at_first {A : Type} {width : ℕ} {rows : List (List BabyBear)}
    {selection : Machine BabyBear6} (witness : Rejected width rows selection)
    (program : OracleProgram.Program A) (world : World) (earlier : List TranscriptFrame.Frame)
    (labels : LookupReceiptLabels.Labels selection)
    (before : LookupDrawReceiptOrder.Before world earlier selection.draws)
    (first : ProgramFirstStreamRead.First program world witness.reciprocal.coefficients.phase.pending.input)
    (receipt : NativeTranscript.Observation.output
      (NativeReceiptPrefixView.key witness.compression.coefficients.phase.consumed) 0
      (InputIndexedOracle.bytes world
        (NativeReceiptPrefixView.key witness.compression.coefficients.phase.consumed) 0 64) ∈
      (OracleProgram.run program world).run.2)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) :
    witness.compression.coefficients.phase.consumed ∈ ReceiptPayloadView.payloads
      (OracleProgram.runPrefix first.position program world).run.2 :=
  QuotedReceiptFirstRead.named program world _ _ first
    (LookupCompressionReceipt.member _ _ (witness.quoted_compression labels world earlier before)) receipt safe

/-- The same completed prefix and reciprocal input determine the same
compression value, outside the receipt collision event. -/
theorem Rejected.compression_eq_on_prefix {A : Type} {width : ℕ} {rows : List (List BabyBear)}
    {otherWidth : ℕ} {otherRows : List (List BabyBear)} {selection otherSelection : Machine BabyBear6}
    (left : Rejected width rows selection) (right : Rejected otherWidth otherRows otherSelection)
    (program : OracleProgram.Program A) (world other : World) (position : ℕ) (input : InputIndexedOracle.Input)
    (leftQuoted : LookupCompressionReceipt.latest input =
      some (ReceiptFrameView.frame world left.compression.coefficients.phase))
    (rightQuoted : LookupCompressionReceipt.latest input =
      some (ReceiptFrameView.frame other right.compression.coefficients.phase))
    (leftTrace : FieldConsumedReplay.Traced babyBearModulus left.compression.coefficients)
    (rightTrace : FieldConsumedReplay.Traced babyBearModulus right.compression.coefficients)
    (leftNamed : left.compression.coefficients.phase.consumed ∈ ReceiptPayloadView.payloads
      (OracleProgram.runPrefix position program world).run.2)
    (rightNamed : right.compression.coefficients.phase.consumed ∈ ReceiptPayloadView.payloads
      (OracleProgram.runPrefix position program other).run.2)
    (fiber : (ParentFactorFiber.extend (OracleProgram.runPrefix position program) other).run =
      (ParentFactorFiber.extend (OracleProgram.runPrefix position program) world).run)
    (safe : ¬ ProgramReceiptCollision.Bad program world) :
    left.compression.value = right.compression.value := by
  have aligned := Option.some.inj (leftQuoted.symm.trans rightQuoted)
  have replay := OracleProgram.prefix_replay position program
  rcases ReceiptDigestFixation.coefficients_on_fiber replay world other babyBearModulus (by decide)
    left.compression.coefficients right.compression.coefficients leftTrace rightTrace leftNamed rightNamed
    (ParentFactorFiber.receipt_packet replay world other fiber)
    (ReceiptDigestFixation.receipt_digest_equal _ _ _ _ (congrArg TranscriptFrame.Frame.message aligned))
    with equal | collision
  · rw [left.compressionValue, right.compressionValue, equal]
  · exact False.elim (safe (ProgramReceiptCollision.prefix_covers program world position collision))

/-- Both draws in a rejection witness come from completed coefficient
collectors replayable in the same oracle history. -/
theorem Rejected.sources {width : ℕ} {rows : List (List BabyBear)} {selection : Machine BabyBear6}
    (witness : Rejected width rows selection) {world : World} {history : List NativeTranscript.Observation}
    (traced : NativeLookupBatchFuel.Traced selection world history) :
    (NativeLookupBatchFuel.Source witness.compression.coefficients world history ∧
      witness.compression.coefficients.remaining = 0) ∧
    (NativeLookupBatchFuel.Source witness.reciprocal.coefficients world history ∧
      witness.reciprocal.coefficients.remaining = 0) := by
  constructor
  · apply traced.2
    rw [witness.ordered]
    exact List.mem_cons_self
  · apply traced.2
    rw [witness.ordered]
    exact List.mem_cons_of_mem _ witness.inTail

open NativeLookupBatch (Machine) in
private def BatchTrace (machine : Machine babyBearModulus BabyBear6) : Prop :=
  (match machine.control with
    | .sampling job _ selection => HeadMatches selection ∧
      (0 < selection.rejected → Nonempty (Rejected job.request.width job.request.rows selection))
    | _ => True) ∧
  ∀ job ∈ machine.completed, 0 < job.selection.rejected →
    Nonempty (Rejected job.job.request.width job.job.request.rows job.selection)

open NativeLookupBatch (Action initial execute) in
/-- Both completed jobs and the active job of an initialized batch retain a
literal rejection witness whenever their rejection counter is positive. -/
theorem batch_rejection (fuel : ℕ) (actions : List (Action babyBearModulus))
    (parent : NativeTranscript.Transcript) (world : World) :
    let machine := (execute babyBearBasis 31 fuel (initial actions parent) world).1
    (∀ job ∈ machine.completed, 0 < job.selection.rejected →
      Nonempty (Rejected job.job.request.width job.job.request.rows job.selection)) ∧
    ∀ job todo selection, machine.control = .sampling job todo selection →
      0 < selection.rejected → Nonempty (Rejected job.request.width job.request.rows selection) := by
  have step (machine : NativeLookupBatch.Machine babyBearModulus BabyBear6)
      (traced : BatchTrace machine) (valid : NativeLookupBatch.Valid babyBearBasis machine) :
      BatchTrace (NativeLookupBatch.tickExecute babyBearBasis 31 machine world).1 := by
    rcases machine with ⟨control, done, completed⟩
    cases control with
    | finished => exact traced
    | ready todo transcript =>
      cases todo with
      | nil => exact traced
      | cons action todo =>
        cases action with
        | request => exact traced
        | sample job =>
          refine ⟨⟨True.intro, ?_⟩, traced.2⟩
          intro bad
          exact (Nat.lt_irrefl 0 bad).elim
    | sampling job todo selection =>
      let next := (NativeLookupChallenge.tickExecute babyBearBasis 31 job.request.width job.request.rows selection world).1
      have witnesses := tick_trace job.request.width job.request.rows selection world traced.1.1
        valid.1.2.1 valid.1.2.2 traced.1.2
      change HeadMatches next ∧ _ at witnesses
      change BatchTrace (NativeLookupBatch.afterSample ⟨.sampling job todo selection, done, completed⟩ job todo next)
      cases state : next.control <;> simp only [NativeLookupBatch.afterSample, state, BatchTrace]
      · exact ⟨witnesses, traced.2⟩
      · exact ⟨witnesses, traced.2⟩
      · refine ⟨True.intro, ?_⟩
        intro entry member
        rcases List.mem_append.mp member with earlier | latest
        · exact traced.2 entry earlier
        · obtain rfl := List.mem_singleton.mp latest
          exact witnesses.2
  have traced (budget : ℕ) (machine : NativeLookupBatch.Machine babyBearModulus BabyBear6)
      (known : BatchTrace machine) (valid : NativeLookupBatch.Valid babyBearBasis machine) :
      BatchTrace (execute babyBearBasis 31 budget machine world).1 := by
    induction budget generalizing machine with
    | zero => exact known
    | succ budget ih =>
      exact ih _ (step machine known valid) (NativeLookupBatch.tick_valid babyBearBasis 31 machine world valid)
  intro machine
  have result : BatchTrace machine := traced fuel _ ⟨True.intro, by simp [initial]⟩
    (NativeLookupBatch.initial_valid babyBearBasis actions parent)
  refine ⟨result.2, ?_⟩
  intro job todo selection active
  have reached := result.1
  rw [active] at reached
  exact reached.2

open NativeLookupBatch (Action initial execute) in
/-- For a framed initialized batch, the rejected request quotes the actual
compression receipt, including when the job is still sampling. -/
theorem batch_quoted_rejection (fuel : ℕ) (actions : List (Action babyBearModulus))
    (parent : NativeTranscript.Transcript) (world : World)
    (framed : ReceiptSequence.Framed parent) :
    let machine := (execute babyBearBasis 31 fuel (initial actions parent) world).1
    (∀ job ∈ machine.completed, ∀ witness : Rejected job.job.request.width job.job.request.rows job.selection,
      LookupCompressionReceipt.latest witness.reciprocal.coefficients.phase.pending.input =
        some (ReceiptFrameView.frame world witness.compression.coefficients.phase)) ∧
    ∀ job todo selection, machine.control = .sampling job todo selection →
      ∀ witness : Rejected job.request.width job.request.rows selection,
        LookupCompressionReceipt.latest witness.reciprocal.coefficients.phase.pending.input =
          some (ReceiptFrameView.frame world witness.compression.coefficients.phase) := by
  intro machine
  have certificates : LookupDrawReceiptBatch.Certificates world machine :=
    LookupDrawReceiptBatch.initialized babyBearBasis 31 fuel actions parent world framed (by decide +kernel)
  constructor
  · intro job member witness
    obtain ⟨earlier, traced, labelled⟩ := certificates.2 job member
    exact witness.quoted_compression labelled world earlier traced.2
  · intro job todo selection active witness
    have traced := certificates.1
    rw [active] at traced
    obtain ⟨earlier, traced, labelled⟩ := traced
    exact witness.quoted_compression labelled world earlier traced.2

/-- A rejected reciprocal input contains one compression receipt beyond
those preceding its job. Earlier retries do not change that count. -/
theorem Rejected.compression_count {width : ℕ} {rows : List (List BabyBear)}
    {selection : Machine BabyBear6} (witness : Rejected width rows selection)
    (labels : LookupReceiptLabels.Group selection.draws) (world : World)
    (earlier : List TranscriptFrame.Frame)
    (before : LookupDrawReceiptOrder.Before world earlier selection.draws) :
    LookupCompressionCount.fromInput witness.reciprocal.coefficients.phase.pending.input =
      LookupCompressionCount.count earlier + 1 := by
  obtain ⟨head, tail, draws, hashLabel, reciprocalLabels⟩ := labels
  obtain ⟨rfl, rfl⟩ := List.cons.inj (draws.symm.trans witness.ordered)
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp witness.inTail
  rw [witness.ordered] at before
  have atRead := before (index + 1) witness.reciprocal
    (by simpa only [List.getElem?_cons_succ] using found)
  unfold LookupCompressionCount.fromInput
  rw [atRead, LookupCompressionCount.append, List.take_succ_cons]
  rw [LookupCompressionCount.group world _ ⟨_, _, rfl, hashLabel,
    fun draw present => reciprocalLabels draw (List.mem_of_mem_take present)⟩]

open NativeLookupBatch (Action initial execute jobs) in
/-- A partial batch still identifies each reached job by its position in
the original schedule. The active job follows the completed prefix. -/
theorem batch_job_positions (fuel : ℕ) (actions : List (Action babyBearModulus))
    (parent : NativeTranscript.Transcript) (world : World) :
    let machine := (execute babyBearBasis 31 fuel (initial actions parent) world).1
    (∀ (index : ℕ) (entry : NativeLookupBatch.Completed babyBearModulus BabyBear6),
      machine.completed[index]? = some entry →
      (jobs actions)[index]? = some entry.job) ∧
    ∀ job todo selection, machine.control = .sampling job todo selection →
      (jobs actions)[machine.completed.length]? = some job := by
  intro machine
  have ordered : NativeLookupBatch.Ordered machine :=
    NativeLookupBatch.execute_ordered babyBearBasis 31 fuel (initial actions parent) world rfl
  have progress : NativeLookupBatch.Progress actions machine :=
    NativeLookupBatch.execute_progress babyBearBasis 31 fuel actions (initial actions parent) world rfl
  have scheduled : jobs actions = machine.completed.map (fun entry => entry.job) ++
      jobs (NativeLookupBatch.pending machine.control) := by
    change machine.done ++ NativeLookupBatch.pending machine.control = actions at progress
    change machine.completed.map (fun entry => entry.job) = jobs machine.done at ordered
    rw [ordered, ← progress]
    exact List.filterMap_append
  constructor
  · intro index entry found
    rw [scheduled, List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp found).1),
      List.getElem?_map, found]
    rfl
  · intro job todo selection active
    rw [scheduled, active, List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
    rfl

open NativeLookupBatch (Action initial execute jobs) in
/-- For a framed batch starting without compression receipts, the rejected
input determines the job by indexing the registry derived schedule. -/
theorem batch_job_from_rejected_input (fuel : ℕ) (actions : List (Action babyBearModulus))
    (parent : NativeTranscript.Transcript) (world : World)
    (framed : ReceiptSequence.Framed parent) (empty : LookupCompressionCount.fromInput parent.input = 0) :
    let machine := (execute babyBearBasis 31 fuel (initial actions parent) world).1
    (∀ entry ∈ machine.completed,
      ∀ witness : Rejected entry.job.request.width entry.job.request.rows entry.selection,
        (jobs actions)[LookupCompressionCount.fromInput witness.reciprocal.coefficients.phase.pending.input - 1]? =
          some entry.job) ∧
    ∀ job todo selection, machine.control = .sampling job todo selection →
      ∀ witness : Rejected job.request.width job.request.rows selection,
        (jobs actions)[LookupCompressionCount.fromInput witness.reciprocal.coefficients.phase.pending.input - 1]? =
          some job := by
  intro machine
  have positions := batch_job_positions fuel actions parent world
  have indexed : LookupJobReceiptPrefix.Certificates world (ReceiptFrameView.frames parent.input) machine :=
    LookupJobReceiptPrefix.initialized babyBearBasis 31 fuel actions parent world framed (by decide +kernel)
  have labels : LookupBatchReceiptLabels.Batch machine :=
    LookupBatchReceiptLabels.execute babyBearBasis 31 fuel (initial actions parent) world
      (LookupBatchReceiptLabels.initial actions parent)
  have count (entries : List (NativeLookupBatch.Completed babyBearModulus BabyBear6))
      (included : ∀ entry ∈ entries, entry ∈ machine.completed) :
      LookupCompressionCount.count (ReceiptFrameView.frames parent.input ++
        LookupJobReceiptPrefix.emitted world entries) = entries.length := by
    rw [LookupCompressionCount.append, show LookupCompressionCount.count
      (ReceiptFrameView.frames parent.input) = 0 from empty, Nat.zero_add]
    exact LookupCompressionCount.emitted world entries (fun entry present => labels.2 entry (included entry present))
  constructor
  · intro entry member witness
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    have traced := indexed.2 index entry found
    have offset := witness.compression_count (labels.2 entry member) world _ traced.2
    rw [offset, count _ (fun _ present => List.mem_of_mem_take present), List.length_take,
      Nat.min_eq_left (Nat.le_of_lt (List.getElem?_eq_some_iff.mp found).1), Nat.add_sub_cancel]
    exact positions.1 index entry found
  · intro job todo selection active witness
    have traced := indexed.1
    have labelled := labels.1
    rw [active] at traced labelled
    have offset := witness.compression_count (witness.group labelled) world _ traced.2
    rw [offset, count _ (fun _ present => present), Nat.add_sub_cancel]
    exact positions.2 job todo selection active

open NativeLookupBatch (Action initial execute jobs) in
open NativeFieldFuelLimit (FirstReadSuspension) in
/-- A cutoff has either a literal rejected reciprocal in a reached job or
an adaptive first-read coefficient suspension. -/
theorem cutoff_rejection {A : Type} (ambient : OracleProgram.Program A)
    (actions : List (Action babyBearModulus)) (parent : NativeTranscript.Transcript) (world : World)
    (fuel cap : ℕ) (budget : 4 * actions.length + 4 + (4 * cap * (0 + 2)) * ((jobs actions).length + 1) < 4 * fuel)
    (included : (execute babyBearBasis 31 fuel (initial actions parent) world).2.Sublist
      (OracleProgram.run ambient world).run.2)
    (cutoff : ∀ next, (execute babyBearBasis 31 fuel (initial actions parent) world).1.control ≠ .finished next) :
    let machine := (execute babyBearBasis 31 fuel (initial actions parent) world).1
    ((∃ job ∈ machine.completed,
      Nonempty (Rejected job.job.request.width job.job.request.rows job.selection)) ∨
      ∃ job todo selection, machine.control = .sampling job todo selection ∧
        Nonempty (Rejected job.request.width job.request.rows selection)) ∨
      world ∈ ⋃ position, FirstReadSuspension ambient babyBearModulus cap 6 position := by
  intro machine
  rcases NativeLookupBatchFuel.cutoff_firstRead ambient actions parent world fuel cap budget
    included cutoff with ⟨selection, reached, positive⟩ | suspension
  · left
    have traced := batch_rejection fuel actions parent world
    rcases reached with ⟨job, member, rfl⟩ | ⟨job, todo, active⟩
    · exact Or.inl ⟨job, member, traced.1 job member positive⟩
    · exact Or.inr ⟨job, todo, selection, active, traced.2 job todo selection active positive⟩
  · exact Or.inr suspension

end FormalProof4FHE.HasteBoots.NativeLookupRejectionTrace
