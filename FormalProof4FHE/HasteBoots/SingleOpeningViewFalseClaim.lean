module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning
public import FormalProof4FHE.HasteBoots.GoldHistorySourceTable
@[expose] public section

/-! A false claim against the table of an accepted rectangular view is the
causal `FalseClaim` of the lifetime soundness kernel in the same history: the
log recovered at the first field read is the view's log, by snapshot
uniqueness. Deterministic; no probability bound is claimed. -/
namespace FormalProof4FHE.HasteBoots.SingleOpeningViewFalseClaim
open NativeGoldPcsExecution (Context)
open NativeGoldPcsWorkers (Prepared)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

theorem false_claim {dummy : Digest} {ctx : Context} {world : World} {work : Prepared}
    {history : List Observation} {origin : CacheBackedSingleOpening.Origin ctx}
    (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin)
    {sample : NativeIndexRequest.Result} (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample)
    (framed : SingleOpeningAvailability.Framed ctx)
    (responseFits : (SingleOpeningColumnLaw.payload ctx.opening).length < TranscriptFrame.lengthLimit)
    (decoded : SingleOpeningChallengeLink.View)
    (parsed : SingleOpeningChallengeLink.parse (SingleOpeningColumnLaw.input receipt world) = some decoded) (radius : ℕ)
    (error : SingleOpeningRectangularData.claimed ctx ≠
      matrixEvaluation (SingleOpeningRectangularData.left ctx world work view.prepared)
        (SingleOpeningRectangularData.right ctx world work view.prepared) (view.table radius)) :
    SingleOpeningCausalCoverage.FalseClaim dummy ctx origin decoded history radius := by
  intro sourceLog found
  obtain ⟨context,root⟩ := GoldCommonSourceBinding.single_binding receipt view.prepared framed responseFits decoded parsed
  obtain ⟨before,parent,valid,fits⟩ := framed
  obtain ⟨_,_,_,_,_,_,_,query,claim,_,_,_,_⟩ := SingleOpeningPreparedChallenge.parsed_origin receipt view.prepared
    before parent valid fits responseFits decoded parsed
  have owner := SourceHistoryOwnerLog.single_recovered dummy history decoded.field
    (SingleOpeningFirstFieldSource.linked_field_parsed _ decoded parsed) sourceLog found
  have hashed := view.hashed
  rw [GoldContextCollision.context_run] at hashed
  have sameContext : decoded.field.data.context = view.context := context.trans (Option.some.inj hashed)
  have sameLog : sourceLog = view.log := by
    rw [← owner,sameContext,root]
    exact NativeGoldSingleSourceMeaning.View.selected_log view
  have table : RectangularMatrixOpeningKernel.extract (SingleOpeningConcreteColumnFamily.Domain ctx origin.primitive)
      origin.capacity radius (SingleOpeningConcreteColumnFamily.source dummy ctx decoded sourceLog) = view.table radius := by
    unfold SingleOpeningRectangularAcceptance.View.table SingleOpeningConcreteColumnFamily.source
    rw [SingleOpeningSelectedWord.prepared_word dummy view.context ctx world work view.prepared origin view.log,
      sameContext,root,sameLog]
  rw [query,claim,SingleOpeningFixedResponseData.left_native ctx world work view.prepared,
    SingleOpeningFixedResponseData.right_native ctx world work view.prepared,SingleOpeningFixedResponseData.claimed_native,table]
  exact error

end
end FormalProof4FHE.HasteBoots.SingleOpeningViewFalseClaim
