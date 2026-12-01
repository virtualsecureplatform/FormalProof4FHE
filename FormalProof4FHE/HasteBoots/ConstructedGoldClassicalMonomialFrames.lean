module
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension
public import FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames
@[expose] public section

/-! The actual initialized public-input computation supplies the original
monomial plan. Allocation and native validation derive all source bounds;
the full PBS execution supplies its framed incoming accumulator parent. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialFrames
open ConstructedGoldClassicalMonomialEntry (Context Prefix program)
open NativeGoldMonomialPreparation (Context)
open NativeGoldMonomialProgram (Work)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem initialized {Memory : Type} (ctx : ConstructedGoldClassicalMonomialEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (context : NativeGoldMonomialPreparation.Context)
    (work : Work Memory) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior context (.verification work (.done progress))) :
    Extends prior.progress.parent progress.parent ∧ (Framed prior.progress.parent → Framed progress.parent) := by
  let original := ctx.accumulator.radix.ntt
  let before := prior.prior
  have actual := ConstructedGoldClassicalMonomialEntry.program_origin ctx memory world prior context _ computed
  have allocation := ConstructedGoldClassicalMonomialEntry.nativeContext_spec ctx prior context actual.2.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin ctx.accumulator memory world before prior.shape prior.ntt
    prior.radix prior.built _ actual.1
  have radix := ConstructedGoldClassicalRadixEntry.program_origin ctx.accumulator.radix memory world before prior.shape prior.ntt (.done prior.radix) accumulator.1
  have ntt := ConstructedGoldClassicalNttEntry.program_origin original memory world before prior.shape (.done prior.ntt) radix.1
  have facts := ConstructedGoldClassicalPbsEntry.initialized original.bundle original.id original.lutStep original.repetitions original.binary original.switching
    original.statement original.proof original.runtime original.single memory world before.profile before.parent before.inputs before.binding before.keys before.built
    before.prepared before.machine before.claim before.query before.terminal before.progress ntt.1
  have planned := NativeGoldPublicPlanBounds.build _ original.statement before.inputs facts.2.2.2.1
  have polynomial : context.plan.n.val ≤ 1024 := by
    rw [allocation.2.2.1,planned.1]
    exact Nat.le_refl _
  have rotations : context.plan.rotations.length ≤ 2^21 := by
    rw [allocation.2.2.1,planned.2]
    change 728 ≤ 2^21
    decide +kernel
  have small : context.evaluations.width.val ≤ 4 ∧ context.evaluations.numVariables.val ≤ 21 := by
    rw [allocation.2.2.2.1]
    exact ⟨ClassicalGoldParameterBounds.stage_width original.bundle .monomial,ClassicalGoldParameterBounds.stage_arity original.bundle .monomial⟩
  have extension := NativeGoldMonomialTranscriptExtension.program context original.batch original.single prior.progress.memory world work progress
    actual.2.2 polynomial rotations small
  rw [allocation.2.1] at extension
  exact ⟨extension,fun framed => NativeTranscriptFraming.of_extension framed extension⟩

theorem initialized_full {Memory : Type} (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (memory : Memory) (world : World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result)) :
    Framed prior.progress.parent := by
  have frames := ConstructedGoldClassicalAccumulatorFrames.initialized_full ctx memory world prior reached result computed
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  exact (initialized ctx.monomial memory world prior.prior prior.context prior.work prior.progress actual.1).2 frames

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialFrames
