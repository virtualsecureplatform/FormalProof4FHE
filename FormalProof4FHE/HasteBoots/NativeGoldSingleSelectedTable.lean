module
public import FormalProof4FHE.HasteBoots.GoldCommonSourceTable
public import FormalProof4FHE.HasteBoots.SingleOpeningRectangularAcceptance
@[expose] public section

/-! An actual accepted single view uses the existing parameter-indexed common
decoder. This adapter introduces no replacement word, source or decoder. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleSelectedTable
open NativeRootMessage (Digest)
noncomputable section

theorem view_table {dummy : Digest} {ctx : NativeGoldPcsExecution.Context} {world : InputIndexedOracle.World}
    {work : NativeGoldPcsWorkers.Prepared} {history : List NativeTranscript.Observation} {origin : CacheBackedSingleOpening.Origin ctx}
    (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin) (radius : ℕ) :
    view.table radius = GoldCommonSourceTable.rectangular ctx.parameters origin.primitive origin.capacity dummy view.context ctx.root view.log radius := by
  unfold SingleOpeningRectangularAcceptance.View.table GoldCommonSourceTable.rectangular
  rw [SingleOpeningSelectedWord.prepared_word dummy view.context ctx world work view.prepared origin view.log]
  rfl

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleSelectedTable
