module
public import FormalProof4FHE.HasteBoots.NativeGoldBatchReadExposure
public import FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk
public import FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog
@[expose] public section

/-! A framed actual batch preparation yields all source-height snapshots in
any history containing its observations. This deterministic adapter requires
no future opening acceptance, source availability or hash-safety assumption. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldBatchPreparedSnapshot
open NativeGoldBatchPcsProgram (Context Prepared)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeRootFamilySourceSelection (Log)
open InputIndexedOracle (World bytes)
open OracleProgram (run)
noncomputable section

theorem framed (dummy : Digest) (ctx : Context) (world : World) (work : Prepared)
    (prepared : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (framed : NativeGoldBatchSourceRisk.Framed ctx) (history : List Observation)
    (observed : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2.Sublist history) :
    ∃ (context : Digest) (sourceLog : Log),
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row ctx.parameters) world).run.1 = some context ∧
      (∀ height : NativeMerkleShapeFamily.Height,
        ⟨(context,height),⟨ctx.root,sourceLog⟩⟩ ∈ (NativeGoldBatchFamilyAvailability.reconstructed dummy history).checkpoints.checkpoints) ∧
      SourceHistoryOwnerLog.selected history context ctx.root = sourceLog := by
  obtain ⟨before,parent,valid,fits⟩ := framed
  obtain ⟨context,hashed,frames,read⟩ := NativeGoldBatchReadExposure.prepared_exposure ctx world work prepared before parent valid fits
  have positive : bytes world
      (NativeGoldBatchExposure.input before (NativeGoldBatchReadExposure.suffix work.geometry.randomCount)
        ⟨context,work.root,work.binding.queries,work.binding.values⟩) 0 8 ≠ [] := by
    rw [←List.length_pos_iff,InputIndexedOracle.bytes_length]
    decide
  obtain ⟨sourceLog,snapshots⟩ := NativeGoldBatchFamilyExposure.history_snapshot dummy history before
    (NativeGoldBatchReadExposure.suffix work.geometry.randomCount) ⟨context,work.root,work.binding.queries,work.binding.values⟩
    frames 0 _ positive (observed.subset read)
  have root := (NativeGoldBatchPcsProgram.prepared_binding ctx world work prepared).1
  change ∀ height : NativeMerkleShapeFamily.Height,
    ⟨(context,height),⟨work.root,sourceLog⟩⟩ ∈ (NativeGoldBatchFamilyAvailability.reconstructed dummy history).checkpoints.checkpoints at snapshots
  rw [root] at snapshots
  exact ⟨context,sourceLog,hashed,snapshots,SourceHistoryOwnerLog.of_snapshot dummy history context ctx.root 0 sourceLog (snapshots 0)⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldBatchPreparedSnapshot
