module
public import FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames
public import FormalProof4FHE.HasteBoots.CollectedBatchFramingRecovery
@[expose] public section

/-! Actual deferred batch traces derive both message domains from successful
prefix checks and the source collector's group cardinality. No future packet
or stopped-call response certificate is an input. -/
namespace FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames
open NativePrefixCodec (Vector)
open NativeSharedLookupParent (Oracle)
open NativeGoldBlockCode (Stored Tables)
open NativeDeferredBatchVerification (Context Call Progress Result Trace)
open NativeDeferredBatchFraming (ValidProgress)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem call_bounds (registry : Vector (Oracle Stored))
    (small : ∀ slot : Fin registry.val.length, (registry.val.get slot).parameters.width.val ≤ 4 ∧
      (registry.val.get slot).parameters.numVariables.val ≤ 21)
    (state : NativeDeferredOpeningBatch.State) (group : Fin (NativeSourceRegistry.groupCount state.sources))
    (opening : NativeGoldBatchOpening.Opening) (planned : Call)
    (computed : NativeDeferredBatchVerification.call registry state group opening = some planned) :
    planned.oracle.parameters.width.val ≤ 4 ∧ planned.oracle.parameters.numVariables.val ≤ 21 := by
  have found := (NativeDeferredBatchVerification.call_spec registry state group opening planned computed).2.2.1
  obtain ⟨inside,same⟩ := List.getElem?_eq_some_iff.mp found
  simpa only [List.get_eq_getElem,same] using small ⟨planned.slot,inside⟩

theorem trace {Memory : Type} {tables : Tables} {registry : Vector (Oracle Stored)}
    {state : NativeDeferredOpeningBatch.State} {fieldFuel : ℕ} {choose : NativeGoldBatchPcsProgram.Scheduler Memory}
    {workerFuel : ℕ} {world : World} {groups : List (Fin (NativeSourceRegistry.groupCount state.sources))}
    {openings : List NativeGoldBatchOpening.Opening} {before : Progress Memory} {result : Result Memory}
    {log : List NativeTranscript.Observation}
    (executed : Trace tables registry state fieldFuel choose workerFuel world groups openings before result log)
    (small : ∀ slot : Fin registry.val.length, (registry.val.get slot).parameters.width.val ≤ 4 ∧
      (registry.val.get slot).parameters.numVariables.val ≤ 21)
    (counts : ∀ group, (NativeDeferredOpeningBatch.groupClaims state group).length ≤ 2^21) :
    Extends before.parent result.progress.parent ∧
      (ValidProgress tables fieldFuel before → ValidProgress tables fieldFuel result.progress) := by
  induction executed with
  | done before => exact ⟨Extends.refl _,id⟩
  | packets groups openings before mismatch => exact ⟨Extends.refl _,id⟩
  | index group rest opening openings before missing => exact ⟨Extends.refl _,id⟩
  | stopped group rest opening openings before planned outcome log computed executed failed => exact ⟨Extends.refl _,id⟩
  | passed group rest opening openings before after planned outcome log result later computed executed advanced tail ih =>
    have spec := NativeDeferredBatchVerification.call_spec registry state group opening planned computed
    have bounds := call_bounds registry small state group opening planned computed
    have count : planned.queries.val.length ≤ 2^21 := by
      rw [spec.2.2.2.1]
      simpa only [NativeDeferredOpeningBatch.groupQueries,List.length_map] using counts group
    obtain ⟨work,completion,next,sameOutcome,accepted,sameAfter⟩ :=
      NativeDeferredBatchVerification.advance_spec before planned outcome after advanced
    have completed := (congrArg Prod.fst executed).trans sameOutcome
    have prefixAt := (NativeGoldBatchPcsProgram.completed_origin (planned.context tables fieldFuel before.parent)
      choose workerFuel before.memory world work completion completed).prepared
    have fits : NativeDeferredBatchFraming.CallFits planned :=
      NativeGoldBatchCheckedFrames.prepared_domain (planned.context tables fieldFuel before.parent) world work prefixAt bounds.1 bounds.2 count
    have extension := NativeGoldBatchCheckedFrames.accepted_extension (planned.context tables fieldFuel before.parent)
      choose workerFuel before.memory world work completion completed next accepted bounds.1 bounds.2 count
    have afterExtension : Extends before.parent after.parent := by rw [sameAfter]; exact extension
    refine ⟨afterExtension.trans ih.1,fun valid => ih.2 ?_⟩
    rw [sameAfter]
    constructor
    · exact NativeTranscriptFraming.of_extension valid.1 extension
    · intro receipt member
      rcases List.mem_append.mp member with old | added
      · exact valid.2 receipt old
      · obtain rfl := List.mem_singleton.mp added
        exact NativeDeferredBatchFraming.call_framed tables fieldFuel before.parent planned valid.1 fits

theorem program {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (result : Result Memory)
    (executed : (run (NativeDeferredBatchVerification.program ctx choose memory) world).run.1 = .verification result)
    (small : ∀ slot : Fin ctx.registry.val.length, (ctx.registry.val.get slot).parameters.width.val ≤ 4 ∧
      (ctx.registry.val.get slot).parameters.numVariables.val ≤ 21)
    (counts : ∀ group, (NativeDeferredOpeningBatch.groupClaims ctx.state group).length ≤ 2^21) :
    Extends ctx.state.parent result.progress.parent ∧
      (NativeTranscriptFraming.Framed ctx.state.parent → ValidProgress ctx.tables ctx.fieldFuel result.progress) := by
  have actual := NativeDeferredBatchVerification.program_trace ctx choose memory world result executed
  have checked := trace actual.2 small counts
  have sealed := NativeDeferredBatchFraming.seal_extension ctx.state ctx.proof.val.length
  exact ⟨sealed.trans checked.1,fun framed => checked.2 ⟨NativeTranscriptFraming.of_extension framed sealed,by simp⟩⟩

private theorem trace_avoiding {Memory : Type} {tables : Tables} {registry : Vector (Oracle Stored)}
    {state : NativeDeferredOpeningBatch.State} {fieldFuel : ℕ} {choose : NativeGoldBatchPcsProgram.Scheduler Memory}
    {workerFuel : ℕ} {world : World} {groups : List (Fin (NativeSourceRegistry.groupCount state.sources))}
    {openings : List NativeGoldBatchOpening.Opening} {before : Progress Memory} {result : Result Memory}
    {log : List NativeTranscript.Observation}
    (executed : Trace tables registry state fieldFuel choose workerFuel world groups openings before result log)
    (small : ∀ slot : Fin registry.val.length, (registry.val.get slot).parameters.width.val ≤ 4 ∧
      (registry.val.get slot).parameters.numVariables.val ≤ 21)
    (counts : ∀ group, (NativeDeferredOpeningBatch.groupClaims state group).length ≤ 2^21)
    (marker : TranscriptFrame.Frame) (safe : NativeGoldBatchTranscriptExtension.Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker before.parent result.progress.parent := by
  have unchanged : ∀ state, NativeTranscriptFraming.AvoidingExtension marker state state :=
    fun _ => ⟨[], by simp, by simp [TranscriptFrame.encodeMany], rfl, by simp⟩
  induction executed with
  | done before => exact unchanged _
  | packets groups openings before mismatch => exact unchanged _
  | index group rest opening openings before missing => exact unchanged _
  | stopped group rest opening openings before planned outcome log computed executed failed => exact unchanged _
  | passed group rest opening openings before after planned outcome log result later computed executed advanced tail ih =>
    have spec := NativeDeferredBatchVerification.call_spec registry state group opening planned computed
    have bounds := call_bounds registry small state group opening planned computed
    have count : planned.queries.val.length ≤ 2^21 := by
      rw [spec.2.2.2.1]
      simpa only [NativeDeferredOpeningBatch.groupQueries,List.length_map] using counts group
    obtain ⟨work,completion,next,sameOutcome,accepted,sameAfter⟩ :=
      NativeDeferredBatchVerification.advance_spec before planned outcome after advanced
    have completed := (congrArg Prod.fst executed).trans sameOutcome
    have extension := NativeGoldBatchCheckedFrames.accepted_avoiding (planned.context tables fieldFuel before.parent)
      choose workerFuel before.memory world work completion completed next accepted bounds.1 bounds.2 count marker safe
    have afterExtension : NativeTranscriptFraming.AvoidingExtension marker before.parent after.parent := by
      rw [sameAfter]
      exact extension
    exact afterExtension.trans ih

theorem program_avoiding {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (result : Result Memory)
    (executed : (run (NativeDeferredBatchVerification.program ctx choose memory) world).run.1 = .verification result)
    (small : ∀ slot : Fin ctx.registry.val.length, (ctx.registry.val.get slot).parameters.width.val ≤ 4 ∧
      (ctx.registry.val.get slot).parameters.numVariables.val ≤ 21)
    (counts : ∀ group, (NativeDeferredOpeningBatch.groupClaims ctx.state group).length ≤ 2^21)
    (marker : TranscriptFrame.Frame) (sealLabel : marker.label ≠ NativeDeferredOpeningBatch.sealLabel)
    (safe : NativeGoldBatchTranscriptExtension.Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker ctx.state.parent result.progress.parent := by
  have actual := NativeDeferredBatchVerification.program_trace ctx choose memory world result executed
  exact (NativeDeferredBatchFraming.seal_avoiding ctx.state ctx.proof.val.length marker sealLabel).trans
    (trace_avoiding actual.2 small counts marker safe)

end
end FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames
