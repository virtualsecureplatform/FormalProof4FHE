module
public import FormalProof4FHE.HasteBoots.EqualityInputSeparation
public import FormalProof4FHE.HasteBoots.LookupSourceCandidate
import all Init.Data.String.Defs
@[expose] public section

/-! Original lookup field inputs cannot be auxiliary parent-seed inputs.
The last native request frame remains kind 4 across suspensions and every
rejected offset. Separation is derived through the original batch execution. -/
namespace FormalProof4FHE.HasteBoots.LookupInputSeparation
open InputIndexedOracle (Input World)
open NativeTranscript (Transcript)
open NativeExtensionFields (Goldilocks3 goldilocksBasis)
open NativeFields (goldilocksModulus)
open NativeLookupChallenge (Machine)
open ReceiptSequence (Framed)
noncomputable section

def HasHeader (p degree : ℕ) (phase : NativeTranscript.FieldPhase) : Prop :=
  ∃ before, TranscriptFrame.decodeAll phase.pending.input =
    some (before ++ [EqualityInputSeparation.fieldFrame phase.label p degree])

theorem HasHeader.framed {p degree : ℕ} {phase : NativeTranscript.FieldPhase}
    (header : HasHeader p degree phase) : Framed phase.pending := by
  obtain ⟨before, decoded⟩ := header
  exact ⟨_, decoded⟩

theorem HasHeader.rejected {p degree : ℕ} {phase : NativeTranscript.FieldPhase}
    (header : HasHeader p degree phase) : NativeParentInputView.parseParent phase.pending.input = none := by
  obtain ⟨before, decoded⟩ := header
  have excluded : ¬ NativeParentInputView.isSeedFrames
      (before ++ [EqualityInputSeparation.fieldFrame phase.label p degree]) := by
    simp only [NativeParentInputView.isSeedFrames, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append]
    cases before.reverse <;> simp [EqualityInputSeparation.fieldFrame]
  simp only [NativeParentInputView.parseParent, decoded, Option.bind_some, ite_eq_right excluded]

theorem HasHeader.last {p degree : ℕ} {phase : NativeTranscript.FieldPhase}
    (header : HasHeader p degree phase) :
    (TranscriptFrame.decodeAll phase.pending.input).bind List.getLast? =
      some (EqualityInputSeparation.fieldFrame phase.label p degree) := by
  obtain ⟨before, decoded⟩ := header
  simp only [decoded, Option.bind_some, List.getLast?_append, List.getLast?_singleton, Option.some_or]

theorem begin_header (p degree w : ℕ) (state : Transcript) (label : Input) (old : Framed state)
    (labelFits : label.length < TranscriptFrame.lengthLimit)
    (descriptorFits : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit) :
    HasHeader p degree (TypedFieldRequest.beginExecute p degree w state label).1.phase := by
  have prepared := ReceiptSequence.prepare state .scalar degree w old descriptorFits
  exact EqualityInputSeparation.field_frames _ _ p degree prepared.1 labelFits

theorem begin_rejected (state : Transcript) (label : Input) (old : Framed state)
    (labelFits : label.length < TranscriptFrame.lengthLimit) :
    NativeParentInputView.parseParent (TypedFieldRequest.beginExecute goldilocksModulus 3 7 state label).1.phase.pending.input = none := by
  have prepared := ReceiptSequence.prepare state .scalar 3 7 old (by decide +kernel)
  exact EqualityInputSeparation.field_rejected _ _ goldilocksModulus 3 prepared.1 labelFits

theorem drive_input (fuel : ℕ) (field : NativeFieldVector.State) (world : World) :
    (NativeFieldVector.stateOf (NativeFieldVector.driveExecute goldilocksModulus fuel field world).1).phase.pending.input =
      field.phase.pending.input := by
  simp only [NativeFieldVector.driveExecute, NativeFieldVector.finish_state]
  exact congrArg NativeTranscript.Transcript.input
    (NativeFieldVector.header_preserved goldilocksModulus fuel field world).1

theorem drive_header (p degree fuel : ℕ) (field : NativeFieldVector.State) (world : World)
    (header : HasHeader p degree field.phase) :
    HasHeader p degree (NativeFieldVector.stateOf (NativeFieldVector.driveExecute p fuel field world).1).phase := by
  simp only [NativeFieldVector.driveExecute, NativeFieldVector.finish_state, HasHeader]
  have fields := NativeFieldVector.header_preserved p fuel field world
  rw [fields.1, fields.2]
  exact header

theorem finished_framed (p : ℕ) (field next : NativeFieldVector.State) (world : World) (transcript : Transcript)
    (result : (NativeFieldVector.driveExecute p 1 field world).1 = .finished next transcript)
    (old : Framed field.phase.pending) (labelFits : field.phase.label.length < TranscriptFrame.lengthLimit) : Framed transcript := by
  have fields := NativeTranscriptExtension.execute_fields p 1 field world
  have state := congrArg NativeFieldVector.stateOf result
  rw [NativeFieldVector.driveExecute,NativeFieldVector.finish_state] at state
  change (NativeFieldVector.execute p 1 field world).1 = next at state
  rw [state] at fields
  have framed := (ReceiptSequence.finish next.phase world (by rw [fields.1]; exact old) (by rw [fields.2]; exact labelFits)).1
  rwa [← LookupReceiptLineage.drive_finished p 1 field next world transcript result] at framed

def Separated (p degree : ℕ) {K : Type} (machine : Machine K) : Prop :=
  (match machine.control with
    | .compression field | .reciprocal _ _ _ field => HasHeader p degree field.phase
    | .finished _ _ _ _ _ => True) ∧
  ∀ draw ∈ machine.draws,
    HasHeader p degree draw.coefficients.phase

theorem initial {K : Type} (p degree w : ℕ) (transcript : Transcript) (old : Framed transcript)
    (descriptorFits : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit) :
    Separated p degree (NativeLookupChallenge.initialExecute (K := K) p degree w transcript).1 :=
  ⟨begin_header p degree w transcript _ old (by decide +kernel) descriptorFits,by simp [NativeLookupChallenge.initialExecute]⟩

variable {p degree : ℕ} {K : Type} [Field K] [Algebra (ZMod p) K] [DecidableEq K]

theorem tick (basis : Module.Basis (Fin degree) (ZMod p) K) (w width : ℕ) (rows : List (List (ZMod p))) (machine : Machine K)
    (world : World) (earlier : List TranscriptFrame.Frame) (ordered : LookupReceiptOrder.Ordered world earlier machine)
    (separated : Separated p degree machine)
    (descriptorFits : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit) : Separated p degree (NativeLookupChallenge.tickExecute basis w width rows machine world).1 := by
  cases control : machine.control with
  | finished y r weights table transcript => simpa only [NativeLookupChallenge.tickExecute,control] using separated
  | compression field =>
    have header : HasHeader p degree field.phase := by simpa only [control] using separated.1
    have old : Framed field.phase.pending := by simpa only [LookupReceiptLineage.current,control] using ordered.1
    have labelFits : field.phase.label.length < TranscriptFrame.lengthLimit := by simpa only [control] using ordered.2.1.1
    have driven := drive_header p degree 1 field world header
    cases result : (NativeFieldVector.driveExecute p 1 field world).1 with
    | suspended next =>
      rw [result] at driven
      simpa only [Separated,NativeLookupChallenge.tickExecute,control,result,NativeFieldVector.stateOf] using
        And.intro driven separated.2
    | finished next transcript =>
      rw [result] at driven
      have framed := finished_framed p field next world transcript result old labelFits
      simp only [Separated,NativeLookupChallenge.tickExecute,control,result]
      refine ⟨begin_header p degree w transcript _ framed (by decide +kernel) descriptorFits,?_⟩
      intro draw member
      rcases List.mem_append.mp member with previous | added
      · exact separated.2 draw previous
      · cases List.mem_singleton.mp added
        exact driven
  | reciprocal y weights table field =>
    have header : HasHeader p degree field.phase := by simpa only [control] using separated.1
    have old : Framed field.phase.pending := by simpa only [LookupReceiptLineage.current,control] using ordered.1
    have labelFits : field.phase.label.length < TranscriptFrame.lengthLimit := by simpa only [control] using ordered.2.1.1
    have driven := drive_header p degree 1 field world header
    cases result : (NativeFieldVector.driveExecute p 1 field world).1 with
    | suspended next =>
      rw [result] at driven
      simpa only [Separated,NativeLookupChallenge.tickExecute,control,result,NativeFieldVector.stateOf] using
        And.intro driven separated.2
    | finished next transcript =>
      rw [result] at driven
      have draws : ∀ draw ∈ machine.draws ++ [(⟨TypedFieldRequest.scalarValue basis next.values,next⟩ : NativeLookupChallenge.Draw K)],
          HasHeader p degree draw.coefficients.phase := by
        intro draw member
        rcases List.mem_append.mp member with previous | added
        · exact separated.2 draw previous
        · cases List.mem_singleton.mp added
          exact driven
      cases allowed : NativeLookupChallenge.allowed table (TypedFieldRequest.scalarValue basis next.values) with
      | true =>
        simpa only [Separated,NativeLookupChallenge.tickExecute,control,result,allowed,ite_true] using And.intro True.intro draws
      | false =>
        have framed := finished_framed p field next world transcript result old labelFits
        simpa only [Separated,NativeLookupChallenge.tickExecute,control,result,allowed,Bool.false_eq_true,ite_false] using
          And.intro (begin_header p degree w transcript _ framed (by decide +kernel) descriptorFits) draws

def BatchSeparated {p : ℕ} (degree : ℕ) {K : Type} (machine : NativeLookupBatch.Machine p K) : Prop :=
  (match machine.control with | .sampling _ _ selection => Separated p degree selection | _ => True) ∧
    ∀ completed ∈ machine.completed, Separated p degree completed.selection

omit [Field K] [Algebra (ZMod p) K] [DecidableEq K] in
theorem after_sample (machine : NativeLookupBatch.Machine p K)
    (job : NativeLookupBatch.Job p) (todo : List (NativeLookupBatch.Action p))
    (selection : Machine K) (selected : Separated p degree selection)
    (completed : ∀ entry ∈ machine.completed, Separated p degree entry.selection) :
    BatchSeparated degree (NativeLookupBatch.afterSample machine job todo selection) := by
  cases control : selection.control <;> simp only [NativeLookupBatch.afterSample,control,BatchSeparated]
  · exact ⟨selected,completed⟩
  · exact ⟨selected,completed⟩
  · refine ⟨True.intro,?_⟩
    intro entry member
    rcases List.mem_append.mp member with previous | added
    · exact completed entry previous
    · cases List.mem_singleton.mp added
      exact selected

theorem batch_tick (basis : Module.Basis (Fin degree) (ZMod p) K) (w : ℕ)
    (machine : NativeLookupBatch.Machine p K) (world : World)
    (earlier : List TranscriptFrame.Frame) (ordered : LookupBatchReceiptOrder.Ordered world earlier machine)
    (separated : BatchSeparated degree machine)
    (descriptorFits : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit) : BatchSeparated degree (NativeLookupBatch.tickExecute basis w machine world).1 := by
  cases control : machine.control with
  | finished transcript => simpa only [NativeLookupBatch.tickExecute,control] using separated
  | ready todo transcript =>
    have old : Framed transcript := by simpa only [LookupReceiptBatchLineage.current,control] using ordered.1
    cases todo with
    | nil => simpa only [NativeLookupBatch.tickExecute,control,BatchSeparated] using And.intro True.intro separated.2
    | cons action todo =>
      cases action with
      | request ordinal => simpa only [NativeLookupBatch.tickExecute,control,BatchSeparated] using And.intro True.intro separated.2
      | sample job => simpa only [NativeLookupBatch.tickExecute,control,BatchSeparated] using And.intro (initial p degree w transcript old descriptorFits) separated.2
  | sampling job todo selection =>
    have selected := tick basis w job.request.width job.request.rows selection world _ (by simpa only [control] using ordered.2.1)
      (by simpa only [control] using separated.1) descriptorFits
    simpa only [NativeLookupBatch.tickExecute,control] using after_sample machine job todo _ selected separated.2

theorem batch_execute (basis : Module.Basis (Fin degree) (ZMod p) K) (w fuel : ℕ) (machine : NativeLookupBatch.Machine p K) (world : World)
    (earlier : List TranscriptFrame.Frame) (ordered : LookupBatchReceiptOrder.Ordered world earlier machine)
    (separated : BatchSeparated degree machine)
    (descriptorFits : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit) : BatchSeparated degree (NativeLookupBatch.execute basis w fuel machine world).1 := by
  induction fuel generalizing machine with
  | zero => exact separated
  | succ fuel ih =>
    exact ih _ (LookupBatchReceiptOrder.tick basis w machine world earlier descriptorFits ordered)
      (batch_tick basis w machine world earlier ordered separated descriptorFits)

theorem original {A : Type} {program : OracleProgram.Program A} {position : ℕ} {world : World}
    (candidate : LookupSourceCandidate.Candidate program position world) :
    NativeParentInputView.parseParent candidate.draw.coefficients.phase.pending.input = none := by
  have header := NativeForkAncestry.start_header world
    (OracleProgram.run (NativeSharedLookupParent.prepare NativeGoldBlockCode.description.row candidate.ctx.registry candidate.ctx.helper
      candidate.ctx.parent candidate.ctx.requests) world).run.1.1 candidate.ctx.proof.multiplicities
  obtain ⟨suffix,valid,bytes⟩ := header
  have decoded := TranscriptFrame.decodeAll_encodeMany _ valid
  rw [← bytes] at decoded
  have old : Framed (LookupExecutionOrigin.childStart NativeGoldBlockCode.description.row candidate.ctx.registry candidate.ctx.helper
      candidate.ctx.parent candidate.ctx.requests candidate.ctx.proof world) := ⟨_,decoded⟩
  let actions := NativeLookupBatch.schedule candidate.ctx.requests.property.le
    (fun i => (NativeSharedLookupParent.models candidate.ctx.requests i).sampling)
  let child := LookupExecutionOrigin.childStart NativeGoldBlockCode.description.row candidate.ctx.registry candidate.ctx.helper
    candidate.ctx.parent candidate.ctx.requests candidate.ctx.proof world
  have separated := batch_execute goldilocksBasis 7 candidate.ctx.lookupFuel (NativeLookupBatch.initial actions child) world _
    (LookupBatchReceiptOrder.initial actions child world old)
    (show BatchSeparated 3 (NativeLookupBatch.initial actions child) from ⟨True.intro,by simp [NativeLookupBatch.initial]⟩) (by decide +kernel)
  exact ((separated.2 candidate.job.view.producer candidate.job.producerMember).2 candidate.draw candidate.member).rejected

end
end FormalProof4FHE.HasteBoots.LookupInputSeparation
