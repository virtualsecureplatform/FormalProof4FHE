module
public import FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttCheckedFrames
@[expose] public section

/-! The complete original initialized NTT stage extends the accepted Hadamard
parent through all seventeen children. Source parameters and small dimensions
are conclusions of literal allocation routing and the original shape build. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttFullExtension
open ConstructedGoldClassicalNttEntry (Context Prefix program items)
open NativeGoldNttRelationWire (Shape)
open NativeGoldPbsNttLoop (Item Progress)
open NativeGoldPbsParameters (retained)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem item_parameters {RadixChild Memory : Type} (ctx : Context RadixChild Memory) (item : Item) (member : item ∈ items ctx) :
    item.1.1.parameters = retained ctx.bundle 0 ∧ item.1.2.parameters = retained ctx.bundle 1 := by
  have sources := (List.of_mem_zip member).1
  obtain ⟨coRoot,_,co⟩ := List.mem_map.mp (List.of_mem_zip sources).1
  obtain ⟨evRoot,_,ev⟩ := List.mem_map.mp (List.of_mem_zip sources).2
  exact ⟨congrArg NativeSharedLookupParent.Oracle.parameters co.symm,congrArg NativeSharedLookupParent.Oracle.parameters ev.symm⟩

theorem initialized {RadixChild Memory : Type} (ctx : Context RadixChild Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (shape : Shape) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape (.done progress)) :
    progress.receipts.length = 17 ∧ NativeTranscriptExtension.Extends prior.progress.parent progress.parent ∧
      (NativeTranscriptFraming.Framed prior.progress.parent → NativeTranscriptFraming.Framed progress.parent) := by
  have origin := ConstructedGoldClassicalNttEntry.program_origin ctx memory world prior shape (.done progress) computed
  have dimensions := ConstructedGoldClassicalNttEntry.initialized_shape ctx memory world prior shape (.done progress) computed
  have width : shape.width.val ≤ 4 := dimensions.2.1.le
  have polynomial : shape.polynomialSize.val ≤ 1024 := dimensions.1.le
  have small : ∀ item ∈ items ctx,
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21) := by
    intro item member
    have parameters := item_parameters ctx item member
    rw [parameters.1,parameters.2]
    exact ⟨⟨ClassicalGoldParameterBounds.stage_width ctx.bundle .coefficients,ClassicalGoldParameterBounds.stage_arity ctx.bundle .coefficients⟩,
      ⟨ClassicalGoldParameterBounds.stage_width ctx.bundle .evaluations,ClassicalGoldParameterBounds.stage_arity ctx.bundle .evaluations⟩⟩
  have extension := NativeGoldNttFullExtension.loop ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.batch ctx.runtime.workerFuel 0
    (items ctx) ⟨prior.progress.parent,prior.progress.memory,[]⟩ world progress origin.2.2 width polynomial small
  exact ⟨(ConstructedGoldClassicalNttEntry.initialized ctx memory world prior shape progress computed).1,extension,
    fun framed => NativeTranscriptFraming.of_extension framed extension⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttFullExtension
