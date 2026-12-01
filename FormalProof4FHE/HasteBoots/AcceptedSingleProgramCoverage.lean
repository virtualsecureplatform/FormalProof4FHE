module
public import FormalProof4FHE.HasteBoots.SingleOpeningCausalCoverage
public import FormalProof4FHE.HasteBoots.ProgramStreamReadCoverage
@[expose] public section

/-! Accepted false single openings enter real first-read events in their
containing program. No independent prefix, inherited packet or finite
whole-execution fuel is supplied. Probability pricing remains separate. -/
namespace FormalProof4FHE.HasteBoots.AcceptedSingleProgramCoverage
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
open NativeGoldPcsExecution (Context)
open NativeGoldPcsWorkers (Prepared)
open NativeGoldPcsProgram (Scheduler)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

def Covered {A : Type} (program : Program A) (world : World) (dummy : Digest) (ctx : Context)
    (origin : CacheBackedSingleOpening.Origin ctx) (radius : ℕ) : Prop :=
  CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
    (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2) ∨
  (∃ position, SingleOpeningEarlyReceiptBound.event ctx.transcript.profile OracleProgramMachine.step (runPrefix position program world).run world) ∨
  (∃ position, SingleOpeningFieldProximity.event dummy ctx origin.primitive radius ctx.transcript.profile OracleProgramMachine.step
    (runPrefix position program world).run world) ∨
  ∃ position, SingleOpeningProfileColumnExposure.event dummy ctx origin.primitive ctx.transcript.profile OracleProgramMachine.step
    (runPrefix position program world).run radius world

theorem accepted_coverage {A Memory : Type} (program : Program A) (world : World) (dummy : Digest)
    {ctx : Context} {work : Prepared} {sample : NativeIndexRequest.Result}
    (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample) (origin : CacheBackedSingleOpening.Origin ctx)
    (choose : Scheduler Memory) (verifierFuel : ℕ) (memory : Memory) (decoded : SingleOpeningChallengeLink.View)
    (parsed : SingleOpeningChallengeLink.parse (SingleOpeningColumnLaw.input receipt world) = some decoded)
    (responseFits : (SingleOpeningColumnLaw.payload ctx.opening).length < TranscriptFrame.lengthLimit)
    (accepted : SingleOpeningAvailability.Accepted world (run program world).run.2 ctx choose verifierFuel memory work)
    (radius : ℕ) (width : 3 ≤ ctx.parameters.width.val)
    (falseClaim : SingleOpeningCausalCoverage.FalseClaim dummy ctx origin decoded (run program world).run.2 radius) :
    Covered program world dummy ctx origin radius := by
  have truthful := (OracleProgram.run_replay program).truthful world
  have nativeAccepted := accepted
  obtain ⟨⟨frames,parent,valid,fits⟩,completion,_,executed,_,_⟩ := accepted
  have prepared := (NativeGoldPcsProgram.completed_origin ctx choose verifierFuel memory world work completion executed).prepared
  have touched := (SingleOpeningChallengeHistory.accepted_exposures receipt _ choose verifierFuel memory nativeAccepted).1
  obtain ⟨columnIndex,_,columnFirst,offset,values,after,_,split⟩ := ProgramStreamReadCoverage.coverage program world _ touched
  have acceptedAt : SingleOpeningAvailability.Accepted world
      ((runPrefix columnIndex program world).run.2 ++
        .output (SingleOpeningColumnLaw.input receipt world) offset values :: after) ctx choose verifierFuel memory work := by
    rw [← split]
    exact nativeAccepted
  have truthfulAt : ObservationReplay.Agrees world
      ((runPrefix columnIndex program world).run.2 ++
        .output (SingleOpeningColumnLaw.input receipt world) offset values :: after) := by
    rw [← split]
    exact truthful
  have falseAt : ∀ sourceLog, SingleOpeningFirstFieldSource.recover dummy
      (runPrefix columnIndex program world).run.2 decoded.field = some sourceLog →
      SingleOpeningFixedResponseData.claimed ctx decoded.field.data.claimed ≠ matrixEvaluation
        (SingleOpeningFixedResponseData.left ctx.parameters decoded.field.data.query)
        (SingleOpeningFixedResponseData.right ctx.parameters decoded.field.data.query)
        (RectangularMatrixOpeningKernel.extract (SingleOpeningConcreteColumnFamily.Domain ctx origin.primitive) origin.capacity radius
          (SingleOpeningConcreteColumnFamily.source dummy ctx decoded sourceLog)) := by
    intro sourceLog found
    apply falseClaim sourceLog
    rw [split]
    exact SingleOpeningFirstFieldSource.recover_append dummy _ _ decoded.field sourceLog found
  obtain failed | early | ⟨sourceLog,found,column | proximity⟩ :=
    SingleOpeningFirstColumnCoverage.accepted_first_column_cover dummy receipt origin choose verifierFuel memory OracleProgramMachine.step
      (runPrefix columnIndex program world).run columnFirst _ decoded parsed responseFits acceptedAt truthfulAt radius width falseAt
  · left
    rw [← split] at failed
    exact failed
  · right; left
    exact ⟨columnIndex,early⟩
  · right; right; right
    exact ⟨columnIndex,column⟩
  · have fieldSeen : CausalStreamExposure.seen (runPrefix columnIndex program world).run.2
        (SingleOpeningFirstFieldSource.input decoded.field) = true := by
      cases seen : CausalStreamExposure.seen (runPrefix columnIndex program world).run.2 (SingleOpeningFirstFieldSource.input decoded.field) with
      | true => rfl
      | false =>
        have absent := (SingleOpeningFirstFieldSource.recover_none dummy _ decoded.field).mpr seen
        rw [absent] at found
        contradiction
    obtain ⟨fieldIndex,_,fieldFirst,fieldOffset,fieldValues,middle,fieldPositive,fieldSplit⟩ :=
      ProgramStreamReadCoverage.prefix_coverage program world columnIndex _ fieldSeen
    right; right; left
    exact ⟨fieldIndex,SingleOpeningFieldProximityCoverage.later_proximity dummy receipt prepared frames parent valid fits responseFits decoded parsed
      origin.primitive radius OracleProgramMachine.step (runPrefix fieldIndex program world).run fieldFirst _ sourceLog found
      fieldOffset fieldValues fieldPositive middle fieldSplit proximity⟩

end
end FormalProof4FHE.HasteBoots.AcceptedSingleProgramCoverage
