module
public import FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames
@[expose] public section

/-! Each actual accepted receipt supplies its own metadata and response
bounds. Stopped calls and unused proof packets need no size certificate. -/
namespace FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains
open NativePrefixCodec (Vector)
open NativeSharedLookupParent (Oracle)
open NativeGoldBlockCode (Stored Tables)
open NativeDeferredBatchVerification (Context Progress Result Trace)
open NativeDeferredBatchFraming (CallFits)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def Domains {Memory : Type} (progress : Progress Memory) : Prop :=
  ∀ receipt ∈ progress.receipts, CallFits receipt.call

theorem trace {Memory : Type} {tables : Tables} {registry : Vector (Oracle Stored)}
    {state : NativeDeferredOpeningBatch.State} {fieldFuel : ℕ} {choose : NativeGoldBatchPcsProgram.Scheduler Memory}
    {workerFuel : ℕ} {world : World} {groups : List (Fin (NativeSourceRegistry.groupCount state.sources))}
    {openings : List NativeGoldBatchOpening.Opening} {before : Progress Memory} {result : Result Memory}
    {log : List NativeTranscript.Observation}
    (executed : Trace tables registry state fieldFuel choose workerFuel world groups openings before result log)
    (small : ∀ slot : Fin registry.val.length, (registry.val.get slot).parameters.width.val ≤ 4 ∧
      (registry.val.get slot).parameters.numVariables.val ≤ 21)
    (counts : ∀ group, (NativeDeferredOpeningBatch.groupClaims state group).length ≤ 2^21)
    (prior : Domains before) : Domains result.progress := by
  revert prior
  induction executed with
  | done => exact id
  | packets => exact id
  | index => exact id
  | stopped => exact id
  | passed group rest opening openings before after planned outcome log result later computed executed advanced tail ih =>
    intro prior
    have spec := NativeDeferredBatchVerification.call_spec registry state group opening planned computed
    have bounds := NativeDeferredBatchCheckedFrames.call_bounds registry small state group opening planned computed
    have count : planned.queries.val.length ≤ 2^21 := by
      rw [spec.2.2.2.1]
      simpa only [NativeDeferredOpeningBatch.groupQueries,List.length_map] using counts group
    obtain ⟨work,completion,next,sameOutcome,accepted,sameAfter⟩ :=
      NativeDeferredBatchVerification.advance_spec before planned outcome after advanced
    have completed := (congrArg Prod.fst executed).trans sameOutcome
    have prepared := (NativeGoldBatchPcsProgram.completed_origin (planned.context tables fieldFuel before.parent)
      choose workerFuel before.memory world work completion completed).prepared
    have fits : CallFits planned := NativeGoldBatchCheckedFrames.prepared_domain
      (planned.context tables fieldFuel before.parent) world work prepared bounds.1 bounds.2 count
    apply ih
    rw [sameAfter]
    intro receipt member
    rcases List.mem_append.mp member with old | added
    · exact prior receipt old
    · cases List.mem_singleton.mp added
      exact fits

theorem program {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (result : Result Memory)
    (executed : (run (NativeDeferredBatchVerification.program ctx choose memory) world).run.1 = .verification result)
    (small : ∀ slot : Fin ctx.registry.val.length, (ctx.registry.val.get slot).parameters.width.val ≤ 4 ∧
      (ctx.registry.val.get slot).parameters.numVariables.val ≤ 21)
    (counts : ∀ group, (NativeDeferredOpeningBatch.groupClaims ctx.state group).length ≤ 2^21) :
    Domains result.progress := by
  have actual := NativeDeferredBatchVerification.program_trace ctx choose memory world result executed
  exact trace actual.2 small counts (by intro receipt member; cases member)

end
end FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains
