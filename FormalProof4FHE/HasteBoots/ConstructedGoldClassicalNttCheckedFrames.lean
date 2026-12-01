module
public import FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry
public import FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds
@[expose] public section

/-! All original initialized NTT children derive their two batch message
domains from literal source borrows and actual preparation. No geometry,
framing, root-derived parameters or security certificate is an input. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttCheckedFrames
open ConstructedGoldClassicalNttEntry (Context Prefix program items)
open NativeGoldNttRelationWire (Shape)
open NativeGoldPbsNttLoop (Receipt Progress)
open NativeGoldPbsParameters (retained)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem call_parameters {RadixChild Memory : Type} (ctx : Context RadixChild Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (shape : Shape) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape (.done progress))
    (receipt : Receipt Memory) (member : receipt ∈ progress.receipts) :
    receipt.call.coefficients.parameters = retained ctx.bundle 0 ∧ receipt.call.evaluations.parameters = retained ctx.bundle 1 := by
  have ordered := (ConstructedGoldClassicalNttEntry.initialized ctx memory world prior shape progress computed).2.1
  have named : receipt.call ∈ progress.receipts.map Receipt.call := List.mem_map.mpr ⟨receipt,member,rfl⟩
  rw [ordered] at named
  obtain ⟨entry,inside,same⟩ := List.mem_map.mp named
  have projected (values : List NativeGoldPbsNttLoop.Item) (index : ℕ) (element : NativeGoldPbsNttLoop.Item × ℕ)
      (present : element ∈ values.zipIdx index) : element.1 ∈ values := by
    induction values generalizing index with
    | nil => simp at present
    | cons head tail ih =>
      simp only [List.zipIdx_cons,List.mem_cons] at present
      rcases present with rfl | later
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem head (ih (index+1) later)
  have item := projected (items ctx) 0 entry inside
  change entry.1 ∈ (((NativeGoldPbsParameters.publicSources (retained ctx.bundle 0) ctx.proof.payload.sources.coefficients).val.zip
    (NativeGoldPbsParameters.publicSources (retained ctx.bundle 1) ctx.proof.payload.sources.evaluations).val).zip ctx.proof.payload.ntt.val) at item
  have pair := (List.of_mem_zip item).1
  obtain ⟨coRoot,_,co⟩ := List.mem_map.mp (List.of_mem_zip pair).1
  obtain ⟨evRoot,_,ev⟩ := List.mem_map.mp (List.of_mem_zip pair).2
  rw [←same]
  exact ⟨congrArg NativeSharedLookupParent.Oracle.parameters co.symm,congrArg NativeSharedLookupParent.Oracle.parameters ev.symm⟩

theorem initialized {RadixChild Memory : Type} (ctx : Context RadixChild Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (shape : Shape) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape (.done progress)) :
    ∀ receipt ∈ progress.receipts,
      NativeTranscriptExtension.Extends receipt.work.compression.parent receipt.completion.parent ∧
      ∀ opening ∈ receipt.completion.receipts,
        NativeGoldBatchTranscriptExtension.Domain (opening.call.context ctx.runtime.tables ctx.runtime.fieldFuel opening.before) ∧
          NativeTranscriptExtension.Extends opening.before opening.after := by
  have origin := ConstructedGoldClassicalNttEntry.program_origin ctx memory world prior shape (.done progress) computed
  have trace := NativeGoldPbsNttLoop.loop_trace ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.batch ctx.runtime.workerFuel 0
    (items ctx) ⟨prior.progress.parent,prior.progress.memory,[]⟩ world
  have shapeFacts := ConstructedGoldClassicalNttEntry.initialized_shape ctx memory world prior shape (.done progress) computed
  have rows : shape.width.val ≤ 2^21 := by rw [shapeFacts.2.1]; decide +kernel
  intro receipt member
  rcases trace.receipts progress origin.2.2 receipt member with impossible | checked
  · cases impossible
  · have parameters := call_parameters ctx memory world prior shape progress computed receipt member
    have co : receipt.call.coefficients.parameters.width.val ≤ 4 ∧ receipt.call.coefficients.parameters.numVariables.val ≤ 21 := by
      rw [parameters.1]
      exact ⟨ClassicalGoldParameterBounds.stage_width ctx.bundle .coefficients,ClassicalGoldParameterBounds.stage_arity ctx.bundle .coefficients⟩
    have ev : receipt.call.evaluations.parameters.width.val ≤ 4 ∧ receipt.call.evaluations.parameters.numVariables.val ≤ 21 := by
      rw [parameters.2]
      exact ⟨ClassicalGoldParameterBounds.stage_width ctx.bundle .evaluations,ClassicalGoldParameterBounds.stage_arity ctx.bundle .evaluations⟩
    exact ⟨NativeGoldNttCheckedFrames.program_extension _ ctx.batch receipt.memory world receipt.work receipt.completion checked.1 rows co ev,
      NativeGoldNttCheckedFrames.receipt_domain _ ctx.batch receipt.memory world receipt.work receipt.completion checked.1 rows co ev⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttCheckedFrames
