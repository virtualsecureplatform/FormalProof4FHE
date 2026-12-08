module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPreparation
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupForkCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPrelude
open NativeTranscript (Transcript)
open NativeSharedLookupParent (Oracle models)
open NativeSharedLookupChild (start)
open ConstructedGoldPbsExternalKeySwitchComparisonPreparation (prepare_cost fork_cost)
open ConstructedGoldPbsExternalKeySwitchRadixPreparation (Sources)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ClassicalGoldRoleBundle (Bundle)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- Charge the actual registered final comparison through its two field collectors,
including failed registration, rejected proof shape and either fuel limit. -/
theorem begin_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : Bundle) (roles : Sources b ctx.input)
    (one : ctx.input.config.repetitions.val = 1) (single : NativeGoldPcsProgram.Scheduler M)
    (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M) (w : World)
    (r : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup r out) (f g : ℕ) :
    let l := NativeGoldRadixProgram.lookupContext ctx r
    let log := (run (NativeRegisteredLookup.begin NativeGoldBlockCode.description.row l.registry l.helper l.parent l.requests l.proof f g) w).run.2
    let ticks := 4*f+3*g
    log.length ≤ 86+ticks ∧ observationWork log ≤ 4*l.parent.input.length+202898+ticks*(4096+1470*f+760*g) := by
  intro l log ticks
  let prep := (run (NativeRegisteredLookup.prepare NativeGoldBlockCode.description.row l.registry l.helper l.parent l.requests) w).run
  have charged := prepare_cost b ctx roles single batch mem w r out ran
  have cheap : prep.2.length ≤ 86+ticks ∧ observationWork prep.2 ≤ 4*l.parent.input.length+202898+ticks*(4096+1470*f+760*g) :=
    ⟨charged.2.2.1.trans (by omega),charged.2.2.2.1.trans (by omega)⟩
  dsimp only [log,NativeRegisteredLookup.begin]
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  cases status : prep.1.2 with
  | none => simpa only [run,CanonicalTranscriptSampler.run_pure,List.append_nil] using cheap
  | some pair =>
    obtain ⟨geometry,metadata⟩ := pair
    let reg := l.registry.val.map Oracle.geometry
    let jobs := List.ofFn (models l.requests)
    by_cases ok : NativeSharedLookupValidated.checks .retain reg jobs geometry l.proof.helperOpenings.val.length l.proof.values = true
    · have shape := NativeSharedLookupProofShape.check_spec _ _ _ _ _ ((NativeSharedLookupValidated.checks_iff ..).mp ok).1
      let fork := (run (start prep.1.1 l.proof.multiplicities) w).run
      let post := (run (NativeSharedLookupPrelude.protocol l.requests.property.le (models l.requests) geometry.geometry.1
        l.proof.values.multiplicities l.proof.values.roots l.proof.roots.property 7 f g fork.1.2) w).run.2
      have mapped : prep.1.2.map Prod.fst = some geometry := by rw [status]; rfl
      have priced := fork_cost b ctx roles single batch mem w r out ran geometry mapped shape
      have before : (prep.2++fork.2).length ≤ 86 ∧ observationWork (prep.2++fork.2) ≤ 4*l.parent.input.length+202898 :=
        ⟨priced.2.2.1,priced.2.2.2.1⟩
      have roots : l.proof.roots.val.length = 13*ctx.input.config.repetitions.val := priced.1
      have rootBytes : (NativeRootMessage.encode l.proof.roots.val l.proof.roots.property).length ≤ 841 := by
        rw [NativeRootMessage.encode_length]
        have hdr := NativeUsizeMessage.encode_length (⟨_,l.proof.roots.property⟩ : NativeUsizeMessage.Usize)
        rw [one] at roots; omega
      have sampled := ConstructedGoldPbsExternalRadixCost.registered_collector_cost l geometry f g fork.1.2 w priced.2.2.2.2.2 rootBytes
      have actual := NativeSharedLookupValidated.withChildState_accepted l.requests.property.le (models l.requests) .retain reg geometry
        l.proof.helperOpenings.val.length l.proof.values l.proof.roots.property 7 f g (start prep.1.1 l.proof.multiplicities) w ok
      have split : prep.2++(run (NativeSharedLookupChild.launch l.requests.property.le (models l.requests) .retain reg geometry l.proof f g prep.1.1) w).run.2 =
          (prep.2++fork.2)++post := by
        change prep.2++(run (NativeSharedLookupValidated.withChildState ..) w).run.2 = _
        rw [actual,List.append_assoc]
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      change (prep.2++(run (NativeSharedLookupChild.launch ..) w).run.2).length ≤ _ ∧ observationWork (prep.2++_) ≤ _
      rw [split,List.length_append,ConstructedGoldPbsExternalRadixCost.join]
      exact ⟨Nat.add_le_add before.1 sampled.1,Nat.add_le_add before.2 sampled.2⟩
    · have failed := NativeSharedLookupChild.launch_rejected l.requests.property.le (models l.requests) .retain reg geometry
        l.proof f g prep.1.1 w (Bool.eq_false_iff.mpr ok)
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      change (prep.2++(run (NativeSharedLookupChild.launch ..) w).run.2).length ≤ _ ∧ observationWork (prep.2++_) ≤ _
      rw [failed,List.append_nil]
      exact cheap

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPrelude
