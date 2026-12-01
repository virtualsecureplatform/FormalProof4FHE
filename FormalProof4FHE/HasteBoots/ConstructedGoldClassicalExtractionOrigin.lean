module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionHistory
public import FormalProof4FHE.HasteBoots.AllocatedSingleOpeningOrigin
@[expose] public section

/-! Original role-eleven allocation provenance for the actual final single
PCS call. Complete parameter identity is definitional; no code-only match,
primitive root, capacity or replacement source certificate is an input. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionOrigin
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program)
open ConstructedGoldClassicalExtractionObligations (nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def context {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) :=
  NativeGoldExtractionHistory.context (nativeContext ctx prior reached) work
def entry {Memory : Type} (ctx : Context Memory) :=
  ClassicalGoldRoleBundle.entry ctx.monomial.accumulator.radix.ntt.bundle (ClassicalGoldRoleBundle.roleIndex .finalCoefficients)
theorem parameters {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) :
    (context ctx prior reached work).parameters = (entry ctx).initialized.parameters := rfl
def origin {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) :
    CacheBackedSingleOpening.Origin (context ctx prior reached work) :=
  AllocatedSingleOpeningOrigin.ofEntry (entry ctx)
    (ClassicalGoldRoleBundle.entry_good ctx.monomial.accumulator.radix.ntt.bundle (ClassicalGoldRoleBundle.roleIndex .finalCoefficients))
    (context ctx prior reached work) (parameters ctx prior reached work)
theorem origin_data {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) :
    (origin ctx prior reached work).request = (entry ctx).request ∧ (origin ctx prior reached work).config = (entry ctx).config := ⟨rfl,rfl⟩
theorem runtime {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) :
    (context ctx prior reached work).tables = (nativeContext ctx prior reached).tables ∧
      (context ctx prior reached work).transcript = work.machine.inner.state.transcript ∧
      (context ctx prior reached work).root = work.terminal.source.root ∧
      (context ctx prior reached work).query = work.terminal.query ∧
      (context ctx prior reached work).claimed = ctx.proof.extraction.value ∧
      (context ctx prior reached work).opening = ctx.proof.extraction.opening := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ∃ (prepared : NativeGoldPcsWorkers.Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory prepared.jobs.length),
      (run (NativeGoldPcsProgram.program (context ctx prior reached work) ctx.monomial.accumulator.radix.ntt.single
        (nativeContext ctx prior reached).workerFuel reached.completed.batches.memory) world).run.1 = .completed prepared completion ∧
      completion.status = .accepted progress.parent ∧ completion.pool.memory = progress.memory ∧
      (run (NativeGoldPcsProgram.program (context ctx prior reached work) ctx.monomial.accumulator.radix.ntt.single
        (nativeContext ctx prior reached).workerFuel reached.completed.batches.memory) world).run.2.Sublist (run (program ctx memory) world).run.2 ∧
      SingleOpeningFinishing.Finishes (context ctx prior reached work) prepared (origin ctx prior reached work).primitive (origin ctx prior reached work).capacity := by
  obtain ⟨prepared,completion,executed,accepted,afterMemory,observed⟩ :=
    ConstructedGoldClassicalExtractionHistory.initialized_call ctx memory world prior reached work progress computed
  exact ⟨prepared,completion,executed,accepted,afterMemory,observed,
    (origin ctx prior reached work).accepted_finishes ctx.monomial.accumulator.radix.ntt.single
      (nativeContext ctx prior reached).workerFuel reached.completed.batches.memory world prepared completion executed progress.parent accepted⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionOrigin
