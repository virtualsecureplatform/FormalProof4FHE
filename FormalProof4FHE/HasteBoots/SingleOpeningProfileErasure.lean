module
public import FormalProof4FHE.HasteBoots.ProfileMetadataErasure
public import FormalProof4FHE.HasteBoots.OriginalHelperJointProbability
@[expose] public section

/-! The single-opening receipt, field and column events do not depend on the
analysis metadata profile. Single-opening counterpart of the batch statements
of `ProfileMetadataErasure`; the absorbed transcript bytes are unchanged and
transcripts with different byte inputs are not identified. -/
namespace FormalProof4FHE.HasteBoots.SingleOpeningProfileErasure
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open ProfileMetadataErasure (transcript phase state execute values index_values)
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

theorem field_phase (view : SingleOpeningFieldInputView.View) (first second : Digest) :
    view.phase second = phase (view.phase first) second := rfl

theorem collected (first second : Digest) (fuel : ℕ) (view : SingleOpeningChallengeLink.View) (world : World) :
    SingleOpeningFreshReceiptDigest.collected second fuel view world =
      (state (SingleOpeningFreshReceiptDigest.collected first fuel view world).1 second,
        (SingleOpeningFreshReceiptDigest.collected first fuel view world).2) := by
  unfold SingleOpeningFreshReceiptDigest.collected
  rw [field_phase view.field first second]
  exact execute NativeFields.goldilocksModulus fuel
    (NativeFieldVector.initial (view.field.phase first) view.field.count.val) second world

theorem field_event {S A : Type} (dummy : Digest) (ctx : NativeGoldPcsExecution.Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2^(NativeGoldBlockCode.logSize ctx.parameters.code+1)))
    (radius : ℕ) (first second : Digest) (step : S → OracleMachine.Command S A)
    (packet : NativeIndexExposureRisk.Packet S A) (world : World) :
    SingleOpeningFieldProximity.event dummy ctx primitive radius first step packet world ↔
      SingleOpeningFieldProximity.event dummy ctx primitive radius second step packet world := by
  unfold SingleOpeningFieldProximity.event SingleOpeningFieldExposure.event
  cases selected : SingleOpeningFieldExposure.select step packet with
  | none => rfl
  | some view =>
    simp only [field_phase view first second, values]

theorem receipt_event {S A : Type} (first second : Digest) (step : S → OracleMachine.Command S A)
    (packet : NativeIndexExposureRisk.Packet S A) (world : World) :
    SingleOpeningEarlyReceiptBound.event first step packet world ↔
      SingleOpeningEarlyReceiptBound.event second step packet world := by
  unfold SingleOpeningEarlyReceiptBound.event SingleOpeningEarlyReceiptBound.finiteEvent
  apply exists_congr
  intro fuel
  cases selected : SingleOpeningEarlyReceiptPrefixRisk.select step packet with
  | none => simp only [SingleOpeningFreshReceiptDigest.run_none _ _ _ _ _ selected, SingleOpeningEarlyReceiptBound.matching]
  | some view =>
    simp only [SingleOpeningFreshReceiptDigest.run_some _ _ _ _ _ _ selected, collected first second]
    rfl

theorem column_collected (first second : Digest) (fuel : ℕ) (view : SingleOpeningChallengeLink.View) (world : World) :
    SingleOpeningFieldColumnLaw.collected second fuel view world =
      (state (SingleOpeningFieldColumnLaw.collected first fuel view world).1 second,
        (SingleOpeningFieldColumnLaw.collected first fuel view world).2) := collected first second fuel view world

theorem column_event (dummy : Digest) (ctx : NativeGoldPcsExecution.Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2^(NativeGoldBlockCode.logSize ctx.parameters.code+1)))
    (first second : Digest) (decoded : SingleOpeningChallengeLink.View)
    (history : List NativeTranscript.Observation) (radius : ℕ) (world : World) :
    SingleOpeningConcreteColumnBound.event dummy ctx primitive first decoded history radius world ↔
      SingleOpeningConcreteColumnBound.event dummy ctx primitive second decoded history radius world := by
  unfold SingleOpeningConcreteColumnBound.event
  cases found : SingleOpeningFirstFieldSource.recover dummy history decoded.field with
  | none => rfl
  | some sourceLog =>
    apply exists_congr
    intro fuel
    unfold SingleOpeningFieldColumnLaw.event
    have request : (decoded.column.index.request second).transcript =
        transcript (decoded.column.index.request first).transcript second := rfl
    rw [request, index_values, column_collected first second]
    rfl

theorem profile_column_event {S A : Type} (dummy : Digest) (ctx : NativeGoldPcsExecution.Context)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2^(NativeGoldBlockCode.logSize ctx.parameters.code+1)))
    (first second : Digest) (step : S → OracleMachine.Command S A)
    (packet : NativeIndexExposureRisk.Packet S A) (radius : ℕ) (world : World) :
    SingleOpeningProfileColumnExposure.event dummy ctx primitive first step packet radius world ↔
      SingleOpeningProfileColumnExposure.event dummy ctx primitive second step packet radius world := by
  unfold SingleOpeningProfileColumnExposure.event
  cases selected : SingleOpeningProfileColumnExposure.select ctx step packet with
  | none => rfl
  | some decoded => exact column_event dummy ctx primitive first second decoded packet.2 radius world

end
end FormalProof4FHE.HasteBoots.SingleOpeningProfileErasure
