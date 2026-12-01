module
public import FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension
public import FormalProof4FHE.HasteBoots.NativeGoldLookupParentExtension
public import FormalProof4FHE.HasteBoots.OpeningReceiptProofSource
@[expose] public section

/-! Actual accepted helper prefixes supply framing and response bounds for
all retained receipts. Future, unused and stopped packets need no domains. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames
open NativeGoldHelperVerification (Progress Result Trace)
open NativeGoldBlockCode (Tables Stored)
open NativeBrakedownContext (Parameters)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def Valid {Memory : Type} (tables : Tables) (parameters : Parameters Stored) (fieldFuel : ℕ) (progress : Progress Memory) : Prop :=
  Framed progress.lastAccepted ∧ ∀ receipt ∈ progress.receipts,
    SingleOpeningAvailability.Framed (NativeGoldHelperVerification.context tables parameters fieldFuel receipt.before receipt.call) ∧
    (SingleOpeningColumnLaw.payload receipt.call.opening).length < TranscriptFrame.lengthLimit

theorem trace {Memory : Type} {tables : Tables} {parameters : Parameters Stored} {fieldFuel : ℕ}
    {choose : NativeGoldPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {calls : List (NativeSharedLookupHelpers.Call NativeGoldPcsOpening.Opening)} {before : Progress Memory}
    {result : Result Memory} {log : List NativeTranscript.Observation}
    (executed : Trace tables parameters fieldFuel choose workerFuel world calls before result log)
    (width : parameters.width.val ≤ 4) (arity : parameters.numVariables.val ≤ 21)
    (valid : Valid tables parameters fieldFuel before) : Valid tables parameters fieldFuel result.progress := by
  revert valid
  induction executed with
  | done before => intro valid; exact valid
  | stopped before call rest outcome log executed stopped => intro valid; exact valid
  | passed before after call rest outcome log result later executed advanced tail ih =>
    intro valid
    obtain ⟨work,completion,next,sameOutcome,accepted,sameAfter⟩ := NativeGoldHelperVerification.advance_spec before call outcome after advanced
    have completed := (congrArg Prod.fst executed).trans sameOutcome
    have prepared := (NativeGoldPcsProgram.completed_origin _ choose workerFuel before.memory world work completion completed).prepared
    have domain := NativeGoldPcsCheckedFrames.prepared_domain _ world work prepared width arity
    have extension := NativeGoldPcsTranscriptExtension.accepted _ choose workerFuel before.memory world work completion completed next accepted domain
    apply ih
    rw [sameAfter]
    constructor
    · exact NativeTranscriptFraming.of_extension valid.1 extension
    · intro receipt member
      rcases List.mem_append.mp member with old | added
      · exact valid.2 receipt old
      · obtain rfl := List.mem_singleton.mp added
        obtain ⟨frames,bytes,framed⟩ := valid.1
        exact ⟨⟨frames,bytes,framed,domain.1⟩,domain.2⟩

theorem program {B Memory : Type} (ctx : NativeGoldHelperVerification.Context B) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (body : NativeSharedLookupBody.Bound)
    (plan : NativeSharedLookupHelpers.Plan NativeGoldPcsOpening.Opening) (status : Result Memory)
    (computed : (run (NativeGoldHelperVerification.program ctx choose memory) world).run.1 = .helpers body plan status)
    (framed : Framed body.parent) (width : ctx.helper.width.val ≤ 4) (arity : ctx.helper.numVariables.val ≤ 21) :
    Valid ctx.tables ctx.helper ctx.fieldFuel status.progress := by
  have original := NativeGoldHelperVerification.helpers_origin ctx choose memory world body plan status computed
  have executed := NativeGoldHelperVerification.loop_trace ctx.tables ctx.helper ctx.fieldFuel choose ctx.workerFuel plan.calls ⟨body.parent,memory,[]⟩ world
  rw [original.helpers] at executed
  exact trace executed width arity ⟨framed,by simp⟩

theorem completed {Memory : Type} (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (sources : NativeSharedSourceClaims.Progress) (after : NativeDeferredBatchVerification.Progress Memory)
    (computed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.1.phase =
      .batches lookup sources (.verification (.done after)))
    (framed : Framed ctx.parent) (small : NativeLookupCheckedMessageBounds.Small ctx.requests)
    (count : ctx.registry.val.length ≤ 2^21) (width : ctx.helper.width.val ≤ 4) (arity : ctx.helper.numVariables.val ≤ 21) :
    Valid ctx.tables ctx.helper ctx.fieldFuel lookup.helpers := by
  have actual := NativeGoldLookupVerification.program_batches_origin ctx single batch memory world lookup sources (.verification (.done after)) computed
  have extension := NativeGoldLookupParentExtension.prepared_body ctx single memory world lookup actual.1 small count
  exact program ctx single memory world lookup.body lookup.plan (.done lookup.helpers)
    (OpeningReceiptProofSource.helper_execution ctx single batch memory world lookup sources after computed)
    (NativeTranscriptFraming.of_extension framed extension) width arity

end
end FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames
