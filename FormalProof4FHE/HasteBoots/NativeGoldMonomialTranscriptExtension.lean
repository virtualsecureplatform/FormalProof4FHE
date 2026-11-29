module
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram
public import FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension
public import FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension
public import FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize
public import FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize
public import FormalProof4FHE.HasteBoots.NativeTranscriptFraming
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroMarkerExtension
import all Init.Data.String.Defs
@[expose] public section

/-! Actual public monomial binding, two NTT links, single ZeroCheck and two
single PCS calls extend the real parent. Native terminal checking adds no
frame, and original source objects and aliases remain in their own slots. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension
open NativeGoldMonomialPreparation (Context Start)
open NativeGoldMonomialProgram (Work)
open NativeGoldPbsPublicInputs (Plan)
open NativeTranscript (Transcript utf8)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (Input World)
open OracleProgram (run)
noncomputable section

theorem plan_bytes_length (plan : Plan) (bytes : Input) (computed : NativeGoldMonomialWire.planBytes plan = some bytes) :
    bytes.length ≤ 27+9*plan.rotations.length := by
  unfold NativeGoldMonomialWire.planBytes at computed
  split at computed
  · rename_i fits
    cases Option.some.inj computed
    have n := NativeUsizeMessage.encode_length plan.n
    have padded := NativeUsizeMessage.encode_length plan.paddedRounds
    have rotations := CheckedPcsMetadataSize.row_length (⟨plan.rotations,fits⟩ : NativeLookupRequestWire.Row)
    change (NativeLookupRequestWire.rowCodec.encode ⟨plan.rotations,fits⟩).length ≤ 9*(plan.rotations.length+1) at rotations
    change (NativeUsizeMessage.encode plan.n ++ (NativeLookupRequestWire.rowCodec.encode ⟨plan.rotations,fits⟩ ++
      NativeUsizeMessage.encode plan.paddedRounds)).length ≤ _
    simp only [List.length_append]
    omega
  · cases computed

private theorem binding_frame (ctx : Context) (world : World) (bound : NativeGoldMonomialWire.Bound)
    (executed : (run (NativeGoldMonomialWire.binding ctx.tables ctx.parent ctx.plan ctx.evaluations ctx.coefficients) world).run.1 = some bound)
    (rotations : ctx.plan.rotations.length ≤ 2^21) :
    ∃ message : Input,
      bound.parent = NativeTranscript.absorb ctx.parent 1 (utf8 "packed canonical backend expected monomial product v1") message ∧
        TranscriptFrame.Valid ⟨1, utf8 "packed canonical backend expected monomial product v1", message⟩ := by
  have original := NativeGoldMonomialWire.binding_origin ctx.tables ctx.parent ctx.plan ctx.evaluations ctx.coefficients world bound executed
  have valid := original.2.1
  simp only [NativeGoldMonomialWire.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] at valid
  have count := NativeSharedLookupParent.contexts_length NativeGoldBlockCode.description.row ctx.coefficients.val world bound.keys.val original.2.2.2.1
  have keys := NativeGoldLinearFrameSize.keys_length bound.keys
  have plan := plan_bytes_length ctx.plan bound.plan original.2.2.2.2.2.1
  have root := NativeUsizeMessage.encode_length (NativeGoldSolinas.raw bound.root)
  refine ⟨_, original.2.2.2.2.2.2, ?_⟩
  constructor
  · change (utf8 "packed canonical backend expected monomial product v1").length < TranscriptFrame.lengthLimit
    decide +kernel
  · apply lt_of_le_of_lt (show (bound.plan ++ (NativeFieldWire.gold (NativeGoldSolinas.raw bound.root) ++ (List.ofFn bound.evaluationContext ++
        (NativePrefixCodec.vector (NativePrefixCodec.product NativeByteCodec.digest NativeByteCodec.digest)).encode bound.keys))).length ≤ 365+9*2^21 from ?_)
      (by decide +kernel : 365+9*2^21 < TranscriptFrame.lengthLimit)
    simp only [List.length_append,List.length_ofFn,NativeFieldWire.gold]
    omega

private theorem roots_frame (ctx : Context) (world : World) (start : Start)
    (executed : (run (NativeGoldMonomialPreparation.program ctx) world).run.1 = .prepared start)
    : start.parent = NativeTranscript.absorb start.bound.parent 1 (utf8 "public canonical monomial NTT roots")
        (NativeGoldPbsSetupWire.rootsCodec.encode ctx.proof.evaluations) ∧
      TranscriptFrame.Valid ⟨1, utf8 "public canonical monomial NTT roots",
        NativeGoldPbsSetupWire.rootsCodec.encode ctx.proof.evaluations⟩ := by
  have original := NativeGoldMonomialPreparation.program_origin ctx world start executed
  have counts := NativeGoldMonomialWire.counts_spec _ _ original.2.1
  have roots := NativeGoldSetupFrameSize.roots_length ctx.proof.evaluations
  refine ⟨original.2.2.2.2, ?_⟩
  constructor
  · change (utf8 "public canonical monomial NTT roots").length < TranscriptFrame.lengthLimit
    decide +kernel
  · exact lt_of_le_of_lt (show (NativeGoldPbsSetupWire.rootsCodec.encode ctx.proof.evaluations).length ≤ 137 by omega)
      (by decide +kernel : 137 < TranscriptFrame.lengthLimit)

theorem binding (ctx : Context) (world : World) (bound : NativeGoldMonomialWire.Bound)
    (executed : (run (NativeGoldMonomialWire.binding ctx.tables ctx.parent ctx.plan ctx.evaluations ctx.coefficients) world).run.1 = some bound)
    (rotations : ctx.plan.rotations.length ≤ 2^21) : Extends ctx.parent bound.parent := by
  obtain ⟨message, frame, valid⟩ := binding_frame ctx world bound executed rotations
  rw [frame]
  exact NativeTranscriptExtension.absorb _ 1 _ message valid

theorem prepared (ctx : Context) (world : World) (start : Start)
    (executed : (run (NativeGoldMonomialPreparation.program ctx) world).run.1 = .prepared start)
    (rotations : ctx.plan.rotations.length ≤ 2^21) : Extends ctx.parent start.parent := by
  have original := NativeGoldMonomialPreparation.program_origin ctx world start executed
  obtain ⟨frame, valid⟩ := roots_frame ctx world start executed
  rw [frame]
  exact (binding ctx world start.bound original.1 rotations).trans (NativeTranscriptExtension.absorb _ 1 _ _ valid)

theorem prepared_avoiding (ctx : Context) (world : World) (start : Start)
    (executed : (run (NativeGoldMonomialPreparation.program ctx) world).run.1 = .prepared start)
    (rotations : ctx.plan.rotations.length ≤ 2^21) (marker : TranscriptFrame.Frame)
    (bindingLabel : marker.label ≠ utf8 "packed canonical backend expected monomial product v1")
    (rootsLabel : marker.label ≠ utf8 "public canonical monomial NTT roots") :
    NativeTranscriptFraming.AvoidingExtension marker ctx.parent start.parent := by
  have original := NativeGoldMonomialPreparation.program_origin ctx world start executed
  obtain ⟨message, boundFrame, boundValid⟩ := binding_frame ctx world start.bound original.1 rotations
  obtain ⟨rootsFrame, rootsValid⟩ := roots_frame ctx world start executed
  have bound : NativeTranscriptFraming.AvoidingExtension marker ctx.parent start.bound.parent := by
    rw [boundFrame]
    exact NativeTranscriptFraming.AvoidingExtension.absorb marker _
      ⟨1, utf8 "packed canonical backend expected monomial product v1", message⟩ boundValid
      (fun same => bindingLabel (congrArg (·.label) same))
  rw [rootsFrame]
  exact bound.trans (NativeTranscriptFraming.AvoidingExtension.absorb marker _
    ⟨1, utf8 "public canonical monomial NTT roots", _⟩ rootsValid
    (fun same => rootsLabel (congrArg (·.label) same)))

private theorem through_ntt_using {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Work Memory)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldMonomialProgram.program ctx batch single memory) world).run.1 = .verification work (.done progress))
    (polynomial : ctx.plan.n.val ≤ 1024)
    (small : ctx.evaluations.width.val ≤ 4 ∧ ctx.evaluations.numVariables.val ≤ 21)
    (relation : Transcript → Transcript → Prop)
    (trans : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (prepare : ∀ start, (run (NativeGoldMonomialPreparation.program ctx) world).run.1 = .prepared start →
      relation ctx.parent start.parent)
    (verify : ∀ (start : Start) (after : NativeGoldPbsNttLoop.Progress Memory),
      (run (NativeGoldPbsNttLoop.loop ctx.tables start.shape ctx.fieldFuel batch ctx.workerFuel 0
        (NativeGoldMonomialPreparation.items ctx start) ⟨start.parent, memory, []⟩) world).run.1 = .done after →
      start.shape.width.val ≤ 4 → start.shape.polynomialSize.val ≤ 1024 →
      (∀ item ∈ NativeGoldMonomialPreparation.items ctx start,
        (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
        (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21)) →
      relation start.parent after.parent) :
    relation ctx.parent work.ntt.parent ∧
      (∀ source ∈ work.start.evaluations.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21) := by
  have original := NativeGoldMonomialProgram.program_origin ctx batch single memory world work (.done progress) executed
  have preparation := NativeGoldMonomialPreparation.program_origin ctx world work.start original.prepared
  have bound := NativeGoldMonomialWire.binding_origin ctx.tables ctx.parent ctx.plan ctx.evaluations ctx.coefficients world work.start.bound preparation.1
  have geometry := bound.2.1
  simp only [NativeGoldMonomialWire.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] at geometry
  have co : ∀ source ∈ ctx.coefficients.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    intro source member
    have same := geometry.2.2 source member
    rw [same.1,same.2,← geometry.2.1]
    exact small
  have ev : ∀ source ∈ work.start.evaluations.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    intro source member
    rw [preparation.2.2.2.1] at member
    obtain ⟨root,_,same⟩ := List.mem_map.mp member
    cases same
    exact small
  have shape := NativeGoldNttRelationWire.construct_spec _ _ _ work.start.shape preparation.2.2.1
  have width : work.start.shape.width.val ≤ 4 := by rw [shape.2.1]; exact small.1
  have n : work.start.shape.polynomialSize.val ≤ 1024 := by rw [shape.1]; exact polynomial
  have items : ∀ item ∈ NativeGoldMonomialPreparation.items ctx work.start,
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21) := by
    intro item member
    have pair := List.of_mem_zip (List.of_mem_zip member).1
    exact ⟨co _ pair.1,ev _ pair.2⟩
  exact ⟨trans (prepare work.start original.prepared) (verify work.start work.ntt original.ntt width n items), ev⟩

theorem program {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Work Memory)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldMonomialProgram.program ctx batch single memory) world).run.1 = .verification work (.done progress))
    (polynomial : ctx.plan.n.val ≤ 1024) (rotations : ctx.plan.rotations.length ≤ 2^21)
    (small : ctx.evaluations.width.val ≤ 4 ∧ ctx.evaluations.numVariables.val ≤ 21) : Extends ctx.parent progress.parent := by
  have original := NativeGoldMonomialProgram.program_origin ctx batch single memory world work (.done progress) executed
  obtain ⟨ntt, ev⟩ := through_ntt_using ctx batch single memory world work progress executed polynomial small Extends Extends.trans
    (fun start computed => prepared ctx world start computed rotations)
    (fun start after computed width size items => NativeGoldNttFullExtension.loop ctx.tables start.shape ctx.fieldFuel batch
      ctx.workerFuel 0 (NativeGoldMonomialPreparation.items ctx start) ⟨start.parent, memory, []⟩ world after computed width size items)
  have productSmall : NativeGoldSingleZeroFrameBounds.Small (NativeGoldMonomialWire.productShape ctx.evaluations) := by
    refine ⟨small.1,?_,?_⟩
    · change 2 ≤ 2^21; decide +kernel
    · change max 2 (max 1 0) ≤ 1024; decide +kernel
  have zero : Extends work.ntt.parent work.machine.inner.state.transcript := by
    rw [original.machine]
    exact NativeGoldSingleZeroTranscriptExtension.execute_extension work.ntt.parent _ ctx.proof.product ctx.zeroFuel world productSmall
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.terminal.query ctx.fieldFuel single ctx.workerFuel 0
    (NativeGoldMonomialProgram.items ctx work) ⟨work.machine.inner.state.transcript,work.ntt.memory,[]⟩ world
  have calls : ∀ item ∈ NativeGoldMonomialProgram.items ctx work,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item member
    exact ev _ (List.of_mem_zip (List.of_mem_zip member).1).1
  have opened := NativeGoldRelationTranscriptExtension.openings_trace trace calls progress original.opened
  exact ntt.trans (zero.trans opened)

private theorem through_ntt_avoiding_with_sources {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Work Memory)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldMonomialProgram.program ctx batch single memory) world).run.1 = .verification work (.done progress))
    (polynomial : ctx.plan.n.val ≤ 1024) (rotations : ctx.plan.rotations.length ≤ 2^21)
    (small : ctx.evaluations.width.val ≤ 4 ∧ ctx.evaluations.numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame)
    (bindingLabel : marker.label ≠ utf8 "packed canonical backend expected monomial product v1")
    (rootsLabel : marker.label ≠ utf8 "public canonical monomial NTT roots")
    (samplingSafe : NativeGoldNttTranscriptExtension.Marker marker)
    (batchSafe : NativeGoldBatchTranscriptExtension.Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker ctx.parent work.ntt.parent
    ∧ (∀ source ∈ work.start.evaluations.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21) :=
  through_ntt_using ctx batch single memory world work progress executed polynomial small
    (NativeTranscriptFraming.AvoidingExtension marker) NativeTranscriptFraming.AvoidingExtension.trans
    (fun start computed => prepared_avoiding ctx world start computed rotations marker bindingLabel rootsLabel)
    (fun start after computed width size items => NativeGoldNttFullExtension.loop_avoiding ctx.tables start.shape ctx.fieldFuel
      batch ctx.workerFuel 0 (NativeGoldMonomialPreparation.items ctx start) ⟨start.parent, memory, []⟩ world after
      computed width size items marker samplingSafe batchSafe)

theorem through_ntt_avoiding {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Work Memory)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldMonomialProgram.program ctx batch single memory) world).run.1 = .verification work (.done progress))
    (polynomial : ctx.plan.n.val ≤ 1024) (rotations : ctx.plan.rotations.length ≤ 2^21)
    (small : ctx.evaluations.width.val ≤ 4 ∧ ctx.evaluations.numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame)
    (bindingLabel : marker.label ≠ utf8 "packed canonical backend expected monomial product v1")
    (rootsLabel : marker.label ≠ utf8 "public canonical monomial NTT roots")
    (samplingSafe : NativeGoldNttTranscriptExtension.Marker marker)
    (batchSafe : NativeGoldBatchTranscriptExtension.Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker ctx.parent work.ntt.parent :=
  (through_ntt_avoiding_with_sources ctx batch single memory world work progress executed polynomial rotations
    small marker bindingLabel rootsLabel samplingSafe batchSafe).1

theorem program_avoiding {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Work Memory)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldMonomialProgram.program ctx batch single memory) world).run.1 = .verification work (.done progress))
    (polynomial : ctx.plan.n.val ≤ 1024) (rotations : ctx.plan.rotations.length ≤ 2^21)
    (small : ctx.evaluations.width.val ≤ 4 ∧ ctx.evaluations.numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame)
    (bindingLabel : marker.label ≠ utf8 "packed canonical backend expected monomial product v1")
    (rootsLabel : marker.label ≠ utf8 "public canonical monomial NTT roots")
    (samplingSafe : NativeGoldNttTranscriptExtension.Marker marker)
    (batchSafe : NativeGoldBatchTranscriptExtension.Marker marker)
    (zeroSafe : NativeGoldSingleZeroMarkerExtension.Marker marker) (pcsSafe : NativeGoldPcsTranscriptExtension.Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker ctx.parent progress.parent := by
  have original := NativeGoldMonomialProgram.program_origin ctx batch single memory world work (.done progress) executed
  obtain ⟨ntt, ev⟩ := through_ntt_avoiding_with_sources ctx batch single memory world work progress executed polynomial
    rotations small marker bindingLabel rootsLabel samplingSafe batchSafe
  have productSmall : NativeGoldSingleZeroFrameBounds.Small (NativeGoldMonomialWire.productShape ctx.evaluations) := by
    refine ⟨small.1, ?_, ?_⟩
    · change 2 ≤ 2^21; decide +kernel
    · change max 2 (max 1 0) ≤ 1024; decide +kernel
  have zero : NativeTranscriptFraming.AvoidingExtension marker work.ntt.parent work.machine.inner.state.transcript := by
    rw [original.machine]
    exact NativeGoldSingleZeroMarkerExtension.execute_avoiding work.ntt.parent _ ctx.proof.product ctx.zeroFuel world
      productSmall marker zeroSafe
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.terminal.query ctx.fieldFuel single ctx.workerFuel 0
    (NativeGoldMonomialProgram.items ctx work) ⟨work.machine.inner.state.transcript, work.ntt.memory, []⟩ world
  have calls : ∀ item ∈ NativeGoldMonomialProgram.items ctx work,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item member
    exact ev _ (List.of_mem_zip (List.of_mem_zip member).1).1
  have opened := NativeGoldRelationTranscriptExtension.openings_trace_avoiding trace calls marker pcsSafe progress original.opened
  exact ntt.trans (zero.trans opened)

end
end FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension
