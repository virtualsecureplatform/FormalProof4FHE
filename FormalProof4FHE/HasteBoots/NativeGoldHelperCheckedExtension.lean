module
public import FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames
public import FormalProof4FHE.HasteBoots.NativeGoldLookupVerification
public import FormalProof4FHE.HasteBoots.NativeParentResolutionExtension
@[expose] public section

/-! Actual accepted helper calls preserve transcript ancestry using their
checked message lengths. No serialized-proof domain is assumed for future or
stopped calls. All original call order, memory transitions and receipts remain
those of the native helper loop. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension
open NativeGoldHelperVerification (Progress Result Trace)
open NativeGoldBlockCode (Tables Stored)
open NativeBrakedownContext (Parameters)
open NativeSharedLookupHelpers (Call)
open NativeGoldPcsOpening (Opening)
open NativeGoldPcsProgram (Scheduler)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem trace_using {Memory : Type} {tables : Tables} {parameters : Parameters Stored} {fieldFuel : ℕ}
    {choose : Scheduler Memory} {workerFuel : ℕ} {world : World} {calls : List (Call Opening)}
    {before : Progress Memory} {result : Result Memory} {log : List NativeTranscript.Observation}
    (trace : Trace tables parameters fieldFuel choose workerFuel world calls before result log)
    (width : parameters.width.val ≤ 4) (arity : parameters.numVariables.val ≤ 21)
    (relation : NativeTranscript.Transcript → NativeTranscript.Transcript → Prop)
    (refl : ∀ parent, relation parent parent)
    (trans : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (verify : ∀ ctx work (memory : Memory) (completion : NativeGoldPcsAcceptance.Completion Memory work.jobs.length) next,
      (run (NativeGoldPcsProgram.program ctx choose workerFuel memory) world).run.1 = .completed work completion →
      completion.status = .accepted next → ctx.parameters.width.val ≤ 4 → ctx.parameters.numVariables.val ≤ 21 →
      relation ctx.transcript next) :
    relation before.lastAccepted result.progress.lastAccepted := by
  induction trace with
  | done before => exact refl _
  | stopped before call rest outcome log executed stopped => exact refl _
  | passed before after call rest outcome log result later executed advanced tail ih =>
      obtain ⟨work,completion,next,sameOutcome,accepted,sameAfter⟩ :=
        NativeGoldHelperVerification.advance_spec before call outcome after advanced
      have completed : (run (NativeGoldPcsProgram.program (NativeGoldHelperVerification.context tables parameters fieldFuel before.lastAccepted call)
          choose workerFuel before.memory) world).run.1 = .completed work completion :=
        (congrArg Prod.fst executed).trans sameOutcome
      have extension := verify
        (NativeGoldHelperVerification.context tables parameters fieldFuel before.lastAccepted call) work before.memory completion next completed accepted width arity
      have afterExtension : relation before.lastAccepted after.lastAccepted := by
        rw [sameAfter]
        exact extension
      exact trans afterExtension ih

theorem trace_extension {Memory : Type} {tables : Tables} {parameters : Parameters Stored} {fieldFuel : ℕ}
    {choose : Scheduler Memory} {workerFuel : ℕ} {world : World} {calls : List (Call Opening)}
    {before : Progress Memory} {result : Result Memory} {log : List NativeTranscript.Observation}
    (trace : Trace tables parameters fieldFuel choose workerFuel world calls before result log)
    (width : parameters.width.val ≤ 4) (arity : parameters.numVariables.val ≤ 21) :
    Extends before.lastAccepted result.progress.lastAccepted :=
  trace_using trace width arity Extends Extends.refl Extends.trans
    (fun ctx work memory completion next computed accepted width arity =>
      NativeGoldPcsCheckedFrames.accepted_extension ctx choose workerFuel memory world work completion computed next accepted width arity)

theorem loop_extension {Memory : Type} (tables : Tables) (parameters : Parameters Stored) (fieldFuel : ℕ)
    (choose : Scheduler Memory) (workerFuel : ℕ) (calls : List (Call Opening)) (before : Progress Memory) (world : World)
    (width : parameters.width.val ≤ 4) (arity : parameters.numVariables.val ≤ 21) :
    Extends before.lastAccepted
      (run (NativeGoldHelperVerification.loop tables parameters fieldFuel choose workerFuel calls before) world).run.1.progress.lastAccepted :=
  trace_extension (NativeGoldHelperVerification.loop_trace tables parameters fieldFuel choose workerFuel calls before world) width arity

theorem program_extension {B Memory : Type} (ctx : NativeGoldHelperVerification.Context B) (choose : Scheduler Memory)
    (memory : Memory) (world : World) (body : NativeSharedLookupBody.Bound) (plan : NativeSharedLookupHelpers.Plan Opening)
    (status : Result Memory)
    (executed : (run (NativeGoldHelperVerification.program ctx choose memory) world).run.1 = .helpers body plan status)
    (width : ctx.helper.width.val ≤ 4) (arity : ctx.helper.numVariables.val ≤ 21) :
    Extends body.parent status.progress.lastAccepted := by
  have origin := NativeGoldHelperVerification.helpers_origin ctx choose memory world body plan status executed
  rw [←origin.helpers]
  exact loop_extension ctx.tables ctx.helper ctx.fieldFuel choose ctx.workerFuel plan.calls ⟨body.parent,memory,[]⟩ world width arity

theorem prepared_extension {Memory : Type}
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (choose : Scheduler Memory) (memory : Memory) (world : World) (prepared : NativeGoldLookupVerification.Prepared Memory)
    (executed : NativeGoldLookupVerification.prepare (run (NativeRegisteredLookup.helpers ctx choose memory) world).run.1 = some prepared)
    (width : ctx.helper.width.val ≤ 4) (arity : ctx.helper.numVariables.val ≤ 21) :
    Extends prepared.body.parent prepared.helpers.lastAccepted := by
  have same := (NativeGoldLookupVerification.prepare_spec _ prepared executed).1
  have erased := congrArg Prod.fst (NativeRegisteredLookup.helpers_erasure ctx choose memory world)
  have native : (run (NativeGoldHelperVerification.program ctx choose memory) world).run.1 =
      .helpers prepared.body prepared.plan (.done prepared.helpers) := by
    rw [←erased,same]
  exact program_extension ctx choose memory world prepared.body prepared.plan (.done prepared.helpers) native width arity

theorem prepared_avoiding {Memory : Type}
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (choose : Scheduler Memory) (memory : Memory) (world : World) (prepared : NativeGoldLookupVerification.Prepared Memory)
    (executed : NativeGoldLookupVerification.prepare (run (NativeRegisteredLookup.helpers ctx choose memory) world).run.1 = some prepared)
    (width : ctx.helper.width.val ≤ 4) (arity : ctx.helper.numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame) (safe : NativeGoldPcsTranscriptExtension.Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker prepared.body.parent prepared.helpers.lastAccepted := by
  have same := (NativeGoldLookupVerification.prepare_spec _ prepared executed).1
  have erased := congrArg Prod.fst (NativeRegisteredLookup.helpers_erasure ctx choose memory world)
  have native : (run (NativeGoldHelperVerification.program ctx choose memory) world).run.1 =
      .helpers prepared.body prepared.plan (.done prepared.helpers) := by
    rw [←erased,same]
  have origin := NativeGoldHelperVerification.helpers_origin ctx choose memory world prepared.body prepared.plan
    (.done prepared.helpers) native
  have extension := trace_using (NativeGoldHelperVerification.loop_trace ctx.tables ctx.helper ctx.fieldFuel choose ctx.workerFuel
    prepared.plan.calls ⟨prepared.body.parent, memory, []⟩ world) width arity
    (NativeTranscriptFraming.AvoidingExtension marker)
    (fun _ => ⟨[], by simp, by simp [TranscriptFrame.encodeMany], rfl, by simp⟩) NativeTranscriptFraming.AvoidingExtension.trans
    (fun pcs work memory completion next computed accepted width arity => by
      rw [(NativeGoldPcsProgram.accepted_flags pcs choose ctx.workerFuel memory world work completion computed next accepted).2.2]
      have preparedAt := (NativeGoldPcsProgram.completed_origin pcs choose ctx.workerFuel memory world work completion computed).prepared
      exact NativeGoldPcsTranscriptExtension.prepared_avoiding pcs world work preparedAt
        (NativeGoldPcsCheckedFrames.prepared_domain pcs world work preparedAt width arity) marker safe)
  rw [origin.helpers] at extension
  exact extension

theorem prepared_resolves {Memory : Type}
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (choose : Scheduler Memory) (memory : Memory) (world : World) (prepared : NativeGoldLookupVerification.Prepared Memory)
    (executed : NativeGoldLookupVerification.prepare (run (NativeRegisteredLookup.helpers ctx choose memory) world).run.1 = some prepared)
    (width : ctx.helper.width.val ≤ 4) (arity : ctx.helper.numVariables.val ≤ 21)
    (state : NativeParentLedger.State) (cache : NativeShakeCache.Cache)
    (framed : NativeTranscriptFraming.Framed prepared.body.parent) (key : NativeCanonicalLookupWire.Source)
    (resolved : key ∈ NativeParentLedger.resolve state cache prepared.body.parent.input) :
    key ∈ NativeParentLedger.resolve state cache prepared.helpers.lastAccepted.input :=
  NativeParentResolutionExtension.resolved state cache framed
    (prepared_extension ctx choose memory world prepared executed width arity) key resolved

end
end FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension
