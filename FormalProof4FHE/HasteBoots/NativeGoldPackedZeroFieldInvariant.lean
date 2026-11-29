module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier
public import FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs
public import FormalProof4FHE.HasteBoots.MatrixCompression
public import FormalProof4FHE.HasteBoots.ReceiptCandidateCompletion
public import FormalProof4FHE.HasteBoots.ProgramFirstStreamRead
@[expose] public section

/-! Initialized online packed executions derive canonical completed samples,
original typed prime-field headers, retained rejected bytes and actual final
receipt transcripts. These are invariants of the actual run, not incoming
draw-completion or sampled-word certificates. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant
open NativeGoldPackedZeroVerifier
open NativeGoldPackedZeroWire (Statement Proof)
open NativeTranscript (Transcript)
open NativeFields (goldilocksModulus)
open InputIndexedOracle (World)

def fieldPhase (request : Request) : NativeTranscript.FieldPhase :=
  NativePrimeRequest.phase goldilocksModulus request.before .vector request.label request.count

def FieldValid (world : World) (request : Request) (field : NativeFieldVector.State) : Prop :=
  field.remaining+field.values.length = request.count.val ∧
    NativeFieldVector.ValuesValid goldilocksModulus field ∧
    field.phase.pending = (fieldPhase request).pending ∧ field.phase.label = (fieldPhase request).label ∧
    NativeFieldVector.Retains [] field ∧ NativeTranscript.Coherent world field.phase ∧
    ∃ fuel, (NativeFieldVector.execute goldilocksModulus fuel
      (NativeFieldVector.initial (fieldPhase request) request.count.val) world).1 = field

def DrawValid (world : World) (draw : Draw) : Prop :=
  FieldValid world draw.request draw.coefficients ∧ draw.coefficients.remaining = 0 ∧
    draw.after = (NativeTranscript.finishField world draw.coefficients.phase).run.1

def AllDraws (world : World) (machine : Machine) : Prop := ∀ draw ∈ machine.draws, DrawValid world draw

def Valid (world : World) (machine : Machine) : Prop :=
  AllDraws world machine ∧ match machine.control with
    | .sampling request field => FieldValid world request field
    | _ => True

theorem field_initial (world : World) (request : Request) :
    FieldValid world request (NativeFieldVector.initial (fieldPhase request) request.count.val) := by
  refine ⟨by simp only [NativeFieldVector.initial,List.length_nil,add_zero],?_,rfl,rfl,rfl,?_,⟨0,rfl⟩⟩
  · simp only [NativeFieldVector.ValuesValid,NativeFieldVector.initial,List.not_mem_nil,false_implies,implies_true]
  · exact NativeTranscript.begin_coherent world (NativePrimeRequest.prepare request.before .vector) request.label goldilocksModulus request.count.val

theorem field_execute (world : World) (request : Request) (field : NativeFieldVector.State)
    (valid : FieldValid world request field) (fuel : ℕ) :
    FieldValid world request (NativeFieldVector.execute goldilocksModulus fuel field world).1 := by
  have count := NativeFieldVector.count_invariant goldilocksModulus fuel field world
  have header := NativeFieldVector.header_preserved goldilocksModulus fuel field world
  obtain ⟨prior, reached⟩ := valid.2.2.2.2.2.2
  refine ⟨count.trans valid.1,NativeFieldVector.values_valid _ _ _ _ valid.2.1,
    header.1.trans valid.2.2.1,header.2.trans valid.2.2.2.1,
    NativeFieldVector.retains _ _ _ _ _ valid.2.2.2.2.1,
    NativeFieldVector.coherent _ _ _ _ valid.2.2.2.2.2.1, prior + fuel, ?_⟩
  rw [NativeFieldVector.execute_add]
  change (NativeFieldVector.execute goldilocksModulus fuel
    (NativeFieldVector.execute goldilocksModulus prior
      (NativeFieldVector.initial (fieldPhase request) request.count.val) world).1 world).1 = _
  rw [reached]

theorem drive_valid (world : World) (request : Request) (field : NativeFieldVector.State)
    (valid : FieldValid world request field) (fuel : ℕ) :
    let result := (NativeFieldVector.driveExecute goldilocksModulus fuel field world).1
    match result with
    | .suspended next => FieldValid world request next
    | .finished next after => DrawValid world ⟨request,next,after⟩ := by
  have next := field_execute world request field valid fuel
  by_cases complete : (NativeFieldVector.execute goldilocksModulus fuel field world).1.remaining = 0
  · simp only [NativeFieldVector.driveExecute,NativeFieldVector.finishExecute,complete,ite_true]
    exact ⟨next,complete,rfl⟩
  · simpa only [NativeFieldVector.driveExecute,NativeFieldVector.finishExecute,complete,ite_false] using next

theorem initial_valid (world : World) (transcript : Transcript) (statement : Statement) (proof : Proof) :
    Valid world (initial transcript statement proof) := by
  unfold initial
  split <;> simp only [Valid,AllDraws,List.not_mem_nil,false_implies,implies_true,and_self]

private theorem finish_valid (world : World) (statement : Statement) (machine : Machine) (previous : AllDraws world machine) :
    Valid world (finish statement machine) := by
  unfold finish
  split
  · exact ⟨previous,trivial⟩
  · split <;> exact ⟨previous,trivial⟩

private def PreparedValid (world : World) : Machine ⊕ (Machine × Request) → Prop
  | .inl stopped => Valid world stopped
  | .inr (bound,_) => AllDraws world bound

private theorem prepare_valid (world : World) (phase : Ready) (statement : Statement) (proof : Proof) (machine : Machine)
    (previous : AllDraws world machine) : PreparedValid world (prepare phase statement proof machine) := by
  cases phase with
  | equality =>
      simp only [prepare]
      split
      · exact ⟨previous,trivial⟩
      · split
        · split
          · exact previous
          · exact ⟨previous,trivial⟩
        · exact ⟨previous,trivial⟩
  | first =>
      simp only [prepare]
      split
      · exact ⟨previous,trivial⟩
      · split
        · exact previous
        · exact ⟨previous,trivial⟩
  | round =>
      simp only [prepare]
      split
      · exact ⟨previous,trivial⟩
      · split
        · split
          · split
            · exact ⟨previous,trivial⟩
            · split
              · exact previous
              · exact ⟨previous,trivial⟩
          · exact ⟨previous,trivial⟩
        · exact finish_valid world statement machine previous

private theorem after_finished (proof : Proof) (machine : Machine) (request : Request)
    (field : NativeFieldVector.State) (after : Transcript) :
    (afterField proof machine request (.finished field after)).draws = machine.draws++[⟨request,field,after⟩] ∧
      (match (afterField proof machine request (.finished field after)).control with | .sampling _ _ => False | _ => True) ∧
      (afterField proof machine request (.finished field after)).state.transcript = after := by
  simp only [afterField]
  split
  · exact ⟨rfl,trivial,rfl⟩
  · split
    · exact ⟨rfl,trivial,rfl⟩
    · split
      · exact ⟨rfl,trivial,rfl⟩
      · split <;> exact ⟨rfl,trivial,rfl⟩
    · split
      · exact ⟨rfl,trivial,rfl⟩
      · split <;> exact ⟨rfl,trivial,rfl⟩

private theorem after_valid (world : World) (proof : Proof) (machine : Machine) (request : Request)
    (previous : AllDraws world machine) (status : NativeFieldVector.Status)
    (valid : match status with | .suspended field => FieldValid world request field | .finished field after => DrawValid world ⟨request,field,after⟩) :
    Valid world (afterField proof machine request status) := by
  cases status with
  | suspended field => exact ⟨previous,valid⟩
  | finished field after =>
      have shape := after_finished proof machine request field after
      refine ⟨?_,?_⟩
      · intro draw member
        rw [shape.1] at member
        rcases List.mem_append.mp member with old | current
        · exact previous draw old
        · cases List.mem_singleton.mp current; exact valid
      · cases control : (afterField proof machine request (.finished field after)).control with
        | sampling request field => have impossible := shape.2.1; rw [control] at impossible; exact False.elim impossible
        | ready phase => exact True.intro
        | finished claims => exact True.intro
        | failed error => exact True.intro

theorem tick_valid (world : World) (statement : Statement) (proof : Proof) (machine : Machine) (valid : Valid world machine) :
    Valid world (tickExecute statement proof machine world).1 := by
  cases control : machine.control with
  | finished claims => simpa only [tickExecute,control] using valid
  | failed error => simpa only [tickExecute,control] using valid
  | ready phase =>
      have prepared := prepare_valid world phase statement proof machine valid.1
      cases result : prepare phase statement proof machine with
      | inl stopped =>
          rw [result] at prepared
          change Valid world stopped at prepared
          simpa only [tickExecute,control,result] using prepared
      | inr pair =>
          rcases pair with ⟨bound,request⟩
          rw [result] at prepared
          change AllDraws world bound at prepared
          simp only [tickExecute,control,result]
          exact ⟨prepared,field_initial world request⟩
  | sampling request field =>
      have active : FieldValid world request field := by simpa only [control] using valid.2
      have next := drive_valid world request field active 1
      simp only [tickExecute,control]
      exact after_valid world proof machine request valid.1 _ next

theorem execute_valid (world : World) (statement : Statement) (proof : Proof) (fuel : ℕ) (machine : Machine)
    (valid : Valid world machine) : Valid world (execute statement proof fuel machine world).1 := by
  induction fuel generalizing machine with
  | zero => exact valid
  | succ fuel ih => exact ih _ (tick_valid world statement proof machine valid)

theorem initialized (world : World) (transcript : Transcript) (statement : Statement) (proof : Proof) (fuel : ℕ) :
    Valid world (execute statement proof fuel (initial transcript statement proof) world).1 :=
  execute_valid world statement proof fuel _ (initial_valid world transcript statement proof)

/-- Every completed actual draw supplies its requested canonical raw words,
original reader header, rejected byte history and receipt transcript. -/
theorem completed_draw (world : World) (transcript : Transcript) (statement : Statement) (proof : Proof) (fuel : ℕ)
    (draw : Draw) (member : draw ∈ (execute statement proof fuel (initial transcript statement proof) world).1.draws) :
    DrawValid world draw ∧ (draw.coefficients.values.map NativePrimeRequest.goldWord).length = draw.request.count.val ∧
      ∀ value ∈ draw.coefficients.values, (NativePrimeRequest.goldWord value).val = value ∧
        (NativePrimeRequest.goldWord value).val < goldilocksModulus := by
  have valid := (initialized world transcript statement proof fuel).1 draw member
  refine ⟨valid,?_,?_⟩
  · simp only [List.length_map]
    have count := valid.1.1
    rw [valid.2.1,zero_add] at count
    exact count
  · intro value member
    have bound := valid.1.2.1 value member
    exact ⟨NativePrimeRequest.goldWord_exact value bound,by rw [NativePrimeRequest.goldWord_exact value bound]; exact bound⟩

def receiptOutput (world : World) (draw : Draw) : NativeTranscript.Observation :=
  let key := NativeReceiptPrefixView.key draw.coefficients.phase.consumed
  .output key 0 (InputIndexedOracle.bytes world key 0 64)

/-- The collector replay of each stored draw and of the current suspended
request is a sublist of the original observation history. -/
def HistoryValid (world : World) (machine : Machine) (history : List NativeTranscript.Observation) : Prop :=
  (∀ draw ∈ machine.draws, NativeFieldCollectorLogs.Source goldilocksModulus
    (fieldPhase draw.request) draw.request.count.val draw.coefficients world history ∧
    receiptOutput world draw ∈ history) ∧
  match machine.control with
  | .sampling request field =>
      NativeFieldCollectorLogs.Source goldilocksModulus
        (fieldPhase request) request.count.val field world history
  | _ => True

/-- One native collector tick preserves earlier sources and records the
collector source of every newly completed draw. -/
theorem drive_history (world : World) (proof : Proof) (machine : Machine)
    (request : Request) (field : NativeFieldVector.State) (history : List NativeTranscript.Observation)
    (active : machine.control = .sampling request field) (valid : HistoryValid world machine history) :
    let trial := NativeFieldVector.driveExecute goldilocksModulus 1 field world
    HistoryValid world (afterField proof machine request trial.1) (history ++ trial.2) := by
  let trial := NativeFieldVector.driveExecute goldilocksModulus 1 field world
  have source : NativeFieldCollectorLogs.Source goldilocksModulus
      (fieldPhase request) request.count.val field world history := by
    simpa only [active] using valid.2
  have current := NativeFieldCollectorLogs.drive goldilocksModulus 1 request.count.val
    (fieldPhase request) field world history source
  have previous (draw : Draw) (member : draw ∈ machine.draws) :
      NativeFieldCollectorLogs.Source goldilocksModulus (fieldPhase draw.request)
        draw.request.count.val draw.coefficients world (history ++ trial.2) ∧
      receiptOutput world draw ∈ history ++ trial.2 :=
    ⟨NativeFieldCollectorLogs.mono (valid.1 draw member).1 (List.sublist_append_left history trial.2),
      List.mem_append_left trial.2 (valid.1 draw member).2⟩
  change HistoryValid world (afterField proof machine request trial.1) (history ++ trial.2)
  change NativeFieldCollectorLogs.Source goldilocksModulus (fieldPhase request)
    request.count.val (NativeFieldVector.stateOf trial.1) world (history ++ trial.2) at current
  cases status : trial.1 with
  | suspended next =>
      rw [status] at current
      exact ⟨previous, current⟩
  | finished next after =>
      rw [status] at current
      have done := after_finished proof machine request next after
      constructor
      · intro draw member
        rw [done.1] at member
        rcases List.mem_append.mp member with old | new
        · exact previous draw old
        · cases List.mem_singleton.mp new
          refine ⟨current, List.mem_append_right history ?_⟩
          change receiptOutput world ⟨request, next, after⟩ ∈
            (NativeFieldVector.execute goldilocksModulus 1 field world).2 ++
              (NativeFieldVector.finishExecute world
                (NativeFieldVector.execute goldilocksModulus 1 field world).1).2
          apply List.mem_append_right
          change (NativeFieldVector.finishExecute world
            (NativeFieldVector.execute goldilocksModulus 1 field world).1).1 = .finished next after at status
          unfold NativeFieldVector.finishExecute at status ⊢
          split at status
          · cases status
            rw [ite_eq_left (by assumption)]
            change _ ∈ (NativeTranscript.receipt world _).run.2
            rw [NativeTranscript.receipt_observations]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases status
      · cases control : (afterField proof machine request (.finished next after)).control with
        | sampling request field =>
          have impossible := done.2.1
          rw [control] at impossible
          exact False.elim impossible
        | ready phase => trivial
        | finished claims => trivial
        | failed reason => trivial

/-- A completed draw is the canonical collector's result at some finite
budget, including draws assembled across multiple verifier ticks. -/
theorem draw_values {world : World} {draw : Draw} (valid : DrawValid world draw) :
    ∃ fuel, NativeFieldVectorLaw.values goldilocksModulus fuel draw.request.count.val
      (fieldPhase draw.request) world = some (fun row : Fin draw.request.count.val =>
        (draw.coefficients.values[row.val]?.getD 0 : NativeFields.Goldilocks)) := by
  obtain ⟨fuel, reached⟩ := valid.1.2.2.2.2.2.2
  refine ⟨fuel, ?_⟩
  unfold NativeFieldVectorLaw.values
  rw [reached]
  simp only [NativeFieldVectorValues.project, valid.2.1, ite_true, Nat.zero_add]

/-- The typed vector header appends complete frames to the original
request transcript. -/
theorem pending_framed (request : Request) (frames : List TranscriptFrame.Frame)
    (before : request.before.input = TranscriptFrame.encodeMany frames) :
    ∃ expanded, (fieldPhase request).pending.input = TranscriptFrame.encodeMany expanded := by
  let header : List TranscriptFrame.Frame :=
    [⟨1, NativeTranscript.utf8 "typed request kind", TypedFieldRequest.kindBytes .vector⟩,
     ⟨1, NativeTranscript.utf8 "field challenge kind", NativeTranscript.utf8 "prime vector"⟩,
     ⟨4, request.label, TranscriptFrame.littleEndian 16 goldilocksModulus ++
        TranscriptFrame.littleEndian 8 request.count.val⟩]
  have append (left right : List TranscriptFrame.Frame) :
      TranscriptFrame.encodeMany (left ++ right) =
        TranscriptFrame.encodeMany left ++ TranscriptFrame.encodeMany right := by
    induction left with
    | nil => rfl
    | cons _ _ ih => simp only [List.cons_append, TranscriptFrame.encodeMany, ih, List.append_assoc]
  refine ⟨frames ++ header, ?_⟩
  change (NativePrimeRequest.prepare request.before .vector).input ++ TranscriptFrame.encode _ = _
  rw [NativePrimeRequest.prepare_input, before, append]
  simp only [header, TranscriptFrame.encodeMany, List.append_nil, List.append_assoc]

/-- The first positive stream read leaves a framed packed request fresh
even after completing the earlier receipt keys on the analysis prefix. -/
theorem fresh_at_first_read {A : Type} (program : OracleProgram.Program A)
    (world : World) (request : Request)
    (first : ProgramFirstStreamRead.First program world (fieldPhase request).pending.input)
    (frames : List TranscriptFrame.Frame)
    (encoded : (fieldPhase request).pending.input = TranscriptFrame.encodeMany frames) :
    FreshShakeTail.Fresh (NativeShakeKernel.observed
      (ReceiptCandidateCompletion.extend
        (fun candidate => OracleProgram.runPrefix first.position program candidate) world).run.2 world)
      (fieldPhase request).pending.input (fieldPhase request).consumed.length := by
  have unseen := ReceiptCandidateCompletion.framed_unseen_extended
    (fun candidate => OracleProgram.runPrefix first.position program candidate) world frames
    (encoded ▸ first.fresh)
  rw [← encoded] at unseen
  apply FreshShakeTail.observed_fresh
  intro position _
  exact CausalStreamExposure.unseen_coordinates _ _ unseen position

open MeasureTheory ProbabilityTheory OracleSpec OracleComp in
/-- A packed round request with a fresh unread SHAKE tail uses the
canonical field law of the actual rejection sampler. The incoming
difference is fixed on the observed prefix. -/
theorem conditional_fold_zero {Cfg Payload P : Type}
    {past : World → NativeTranscript.Execution P}
    (replay : ObservationReplay.Replayable past) (world : World)
    (enc : MerkleOracle.Encoding InputIndexedOracle.Input NativeRootMessage.Digest Payload)
    (dummy : NativeRootMessage.Digest) (shape : Cfg → BinaryTree.Skeleton)
    (state : CheckpointExecution.State (Input := InputIndexedOracle.Input)
      (Digest := NativeRootMessage.Digest) shape)
    (hashStart : state.hash = JointHashCache.project (past world).run.2)
    (request : Request)
    (fresh : FreshShakeTail.Fresh (NativeShakeKernel.observed (past world).run.2 world)
      (fieldPhase request).pending.input (fieldPhase request).consumed.length)
    (small : 2 * request.count.val ≤ goldilocksModulus) {n : ℕ}
    (table : MatrixFold.Cube (n + 1) → Fin request.count.val → NativeFields.Goldilocks)
    (nonzero : table ≠ 0) :
    (InputIndexedOracle.law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel,
        (NativeFieldVectorLaw.values goldilocksModulus fuel request.count.val (fieldPhase request) other).elim False
          (fun points => MatrixFold.foldFirst
            (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes goldilocksModulus small) points)
            table = 0)} ≤
      (((2 * request.count.val - 1 : ℕ) : ENNReal) / Fintype.card NativeFields.Goldilocks) ^ request.count.val :=
  (NativeFieldVectorLaw.eventual_le_uniform replay world enc dummy shape state hashStart
    goldilocksModulus (by decide) request.count.val (fieldPhase request) fresh _).trans
    (MatrixCompression.first_zero_bound (NativePackedInterpolation.nodes goldilocksModulus small) table nonzero)

open MeasureTheory ProbabilityTheory OracleSpec OracleComp in
/-- Transfer the sampler bound to any event that entails erasure of a
fixed nonzero table on the receipt-completed first-read fiber. -/
theorem conditional_event_at_first_read {A Cfg Payload : Type} (program : OracleProgram.Program A)
    (world : World) (request : Request)
    (first : ProgramFirstStreamRead.First program world (fieldPhase request).pending.input)
    (frames : List TranscriptFrame.Frame)
    (encoded : (fieldPhase request).pending.input = TranscriptFrame.encodeMany frames)
    (enc : MerkleOracle.Encoding InputIndexedOracle.Input NativeRootMessage.Digest Payload)
    (dummy : NativeRootMessage.Digest) (shape : Cfg → BinaryTree.Skeleton)
    (small : 2 * request.count.val ≤ goldilocksModulus) {n : ℕ}
    (table : MatrixFold.Cube (n + 1) → Fin request.count.val → NativeFields.Goldilocks)
    (nonzero : table ≠ 0) (event : Set World) :
    let past := ReceiptCandidateCompletion.extend (fun other => OracleProgram.runPrefix first.position program other)
    let fiber := {other | (past other).run = (past world).run}
    (∀ other ∈ fiber, other ∈ event → ∃ fuel,
      (NativeFieldVectorLaw.values goldilocksModulus fuel request.count.val (fieldPhase request) other).elim False
        (fun points => MatrixFold.foldFirst
          (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes goldilocksModulus small) points)
          table = 0)) →
    (InputIndexedOracle.law[|fiber]) event ≤
      (((2 * request.count.val - 1 : ℕ) : ENNReal) / Fintype.card NativeFields.Goldilocks) ^ request.count.val := by
  let past := ReceiptCandidateCompletion.extend (fun other => OracleProgram.runPrefix first.position program other)
  let fiber := {other | (past other).run = (past world).run}
  dsimp only
  intro entails
  let state := { CheckpointExecution.empty (Input := InputIndexedOracle.Input)
    (Digest := NativeRootMessage.Digest) shape with hash := JointHashCache.project (past world).run.2 }
  have replay : ObservationReplay.Replayable past :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay first.position program)
  have bound := conditional_fold_zero replay world enc dummy shape state rfl request
    (fresh_at_first_read program world request first frames encoded) small table nonzero
  refine le_trans ?_ bound
  apply measure_mono_ae
  filter_upwards [ae_cond_mem (μ := InputIndexedOracle.law) (ObservationReplay.fiber_measurable replay world)]
    with other same hits
  exact entails other same hits

end FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant
