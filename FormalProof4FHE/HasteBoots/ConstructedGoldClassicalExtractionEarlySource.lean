module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlyHistory
public import FormalProof4FHE.HasteBoots.NativeGoldBatchPreparedSnapshot
public import FormalProof4FHE.HasteBoots.NativeGoldSingleSelectedTable
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput
@[expose] public section

/-! The final extraction source is the table at an owner log already frozen
in the preceding NTT prefix. Earlier batch framing remains an explicit failure
branch. No future source/view, prefix, authentication or safety certificate
is an initialized input. This is an ordering result, not adaptive soundness. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open ConstructedGoldClassicalExtractionOrigin (context origin)
open ConstructedGoldClassicalExtractionEarlyHistory (before)
open ConstructedGoldClassicalExtractionSource (View)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeRootMessage (Digest)
open NativeRootFamilySourceSelection (Log)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def Frozen {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) : Prop :=
  ∃ (sourceContext : Digest) (sourceLog : Log),
    (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (context ctx prior reached work).parameters) world).run.1 = some sourceContext ∧
    (∀ height : NativeMerkleShapeFamily.Height,
      ⟨(sourceContext,height),⟨work.terminal.source.root,sourceLog⟩⟩ ∈
        (NativeGoldBatchFamilyAvailability.reconstructed dummy (before ctx memory world prior reached)).checkpoints.checkpoints) ∧
    SourceHistoryOwnerLog.selected (before ctx memory world prior reached) sourceContext work.terminal.source.root = sourceLog ∧
    SourceHistoryOwnerLog.selected (run (program ctx memory) world).run.2 sourceContext work.terminal.source.root = sourceLog ∧
    ∀ (prepared : NativeGoldPcsWorkers.Prepared) (view : View dummy ctx memory world prior reached work prepared),
      view.context = sourceContext ∧ view.log = sourceLog ∧ ∀ radius : ℕ,
        view.table radius = GoldCommonSourceTable.rectangular (context ctx prior reached work).parameters
          (origin ctx prior reached work).primitive (origin ctx prior reached work).capacity
          dummy sourceContext work.terminal.source.root sourceLog radius

theorem initialized {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ∃ child : NativeGoldPbsNttLoop.Receipt Memory, child ∈ reached.product.ntt.receipts ∧
      child.call.index = reached.product.front.bound.digits.val ∧
      ctx.proof.ntt.val[reached.product.front.bound.digits.val]? = some child.call.proof ∧
      ∃ receipt : NativeGoldNttRelationOpenings.Receipt Memory, receipt ∈ child.completion.receipts ∧ receipt.call.index = 0 ∧
        receipt.call.source = child.call.coefficients ∧
        receipt.call.source.parameters = (context ctx prior reached work).parameters ∧
        receipt.call.source.root = work.terminal.source.root ∧
        NativeGoldNttRelationOpenings.Checked (nativeContext ctx prior).front.tables (nativeContext ctx prior).front.fieldFuel
          ctx.monomial.accumulator.radix.ntt.batch (nativeContext ctx prior).front.workerFuel world receipt ∧
        (¬NativeGoldBatchSourceRisk.Framed
          (receipt.call.context (nativeContext ctx prior).front.tables (nativeContext ctx prior).front.fieldFuel receipt.before) ∨
          Frozen dummy ctx memory world prior reached work) := by
  classical
  obtain ⟨child,childMember,childIndex,proof,receipt,member,index,source,parameters,root,_,_,_,checked,observed⟩ :=
    ConstructedGoldClassicalExtractionEarlyHistory.initialized ctx memory world prior reached work progress computed
  refine ⟨child,childMember,childIndex,proof,receipt,member,index,source,parameters,root,checked,?_⟩
  let early := receipt.call.context (nativeContext ctx prior).front.tables (nativeContext ctx prior).front.fieldFuel receipt.before
  by_cases framed : NativeGoldBatchSourceRisk.Framed early
  · right
    have batchOrigin := NativeGoldBatchPcsProgram.completed_origin early ctx.monomial.accumulator.radix.ntt.batch
      (nativeContext ctx prior).front.workerFuel receipt.memory world receipt.work receipt.completion checked.1
    have preparationObserved : (run (NativeGoldBatchPcsProgram.prepareProgram early) world).run.2.Sublist
        (run (NativeGoldBatchPcsProgram.program early ctx.monomial.accumulator.radix.ntt.batch
          (nativeContext ctx prior).front.workerFuel receipt.memory) world).run.2 := by
      rw [batchOrigin.log]
      exact List.sublist_append_left _ _
    obtain ⟨sourceContext,sourceLog,hashed,snapshots,selected⟩ := NativeGoldBatchPreparedSnapshot.framed dummy early world receipt.work
      batchOrigin.prepared framed (before ctx memory world prior reached) (preparationObserved.trans observed)
    change (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row receipt.call.source.parameters) world).run.1 = some sourceContext at hashed
    rw [parameters] at hashed
    change ∀ height : NativeMerkleShapeFamily.Height,
      ⟨(sourceContext,height),⟨receipt.call.source.root,sourceLog⟩⟩ ∈
        (NativeGoldBatchFamilyAvailability.reconstructed dummy (before ctx memory world prior reached)).checkpoints.checkpoints at snapshots
    rw [root] at snapshots
    change SourceHistoryOwnerLog.selected (before ctx memory world prior reached) sourceContext receipt.call.source.root = sourceLog at selected
    rw [root] at selected
    have whole : SourceHistoryOwnerLog.selected (run (program ctx memory) world).run.2 sourceContext work.terminal.source.root = sourceLog := by
      rw [ConstructedGoldClassicalExtractionEarlyHistory.initialized_cut ctx memory world prior reached work progress computed,
        SourceHistoryOwnerLog.selected_append dummy _ _ sourceContext work.terminal.source.root 0 sourceLog (snapshots 0)]
      exact selected
    refine ⟨sourceContext,sourceLog,hashed,snapshots,selected,whole,?_⟩
    intro prepared view
    have sameContext : view.context = sourceContext := Option.some.inj (view.hashed.symm.trans hashed)
    have owner := ConstructedGoldClassicalExtractionSource.selected_log dummy ctx memory world prior reached work view
    rw [sameContext,whole] at owner
    have sameLog : view.log = sourceLog := owner.symm
    refine ⟨sameContext,sameLog,?_⟩
    intro radius
    rw [NativeGoldSingleSelectedTable.view_table view radius,sameContext,sameLog]
    rfl
  · exact Or.inl framed

theorem initialized_output {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ∃ child : NativeGoldPbsNttLoop.Receipt Memory, child ∈ reached.product.ntt.receipts ∧
      child.call.index = reached.product.front.bound.digits.val ∧
      ∃ receipt : NativeGoldNttRelationOpenings.Receipt Memory, receipt ∈ child.completion.receipts ∧ receipt.call.index = 0 ∧
        receipt.call.source = child.call.coefficients ∧ receipt.call.source.root = work.terminal.source.root ∧
        (¬NativeGoldBatchSourceRisk.Framed
          (receipt.call.context (nativeContext ctx prior).front.tables (nativeContext ctx prior).front.fieldFuel receipt.before) ∨
          (Frozen dummy ctx memory world prior reached work ∧
            ∃ (prepared : NativeGoldPcsWorkers.Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory prepared.jobs.length),
              (run (NativeGoldPcsProgram.program (context ctx prior reached work) ctx.monomial.accumulator.radix.ntt.single
                (ConstructedGoldClassicalExtractionObligations.nativeContext ctx prior reached).workerFuel reached.completed.batches.memory) world).run.1 =
                  .completed prepared completion ∧ completion.status = .accepted progress.parent ∧ completion.pool.memory = progress.memory ∧
              (¬SingleOpeningAvailability.Framed (context ctx prior reached work) ∨
                NativeRootFamilyLifetime.Bad dummy (run (program ctx memory) world).run.2 ∨
                ∃ view : View dummy ctx memory world prior reached work prepared,
                  ConstructedGoldClassicalExtractionSourceOutput.Coverage dummy ctx memory world prior reached work progress computed view))) := by
  obtain ⟨child,childMember,childIndex,_,receipt,member,index,source,_,root,_,early⟩ :=
    initialized dummy ctx memory world prior reached work progress computed
  refine ⟨child,childMember,childIndex,receipt,member,index,source,root,?_⟩
  rcases early with framing | frozen
  · exact Or.inl framing
  · right
    obtain ⟨prepared,completion,executed,accepted,afterMemory,output⟩ :=
      ConstructedGoldClassicalExtractionSourceOutput.initialized dummy ctx memory world prior reached work progress computed
    refine ⟨frozen,prepared,completion,executed,accepted,afterMemory,?_⟩
    rcases output with framing | bad | covered
    · exact Or.inl framing
    · exact Or.inr (Or.inl bad)
    · obtain ⟨view,_,coverage⟩ := covered
      exact Or.inr (Or.inr ⟨view,coverage⟩)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource
