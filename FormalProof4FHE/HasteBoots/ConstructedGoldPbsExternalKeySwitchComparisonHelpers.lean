module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonBody
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupHelpersCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonHelpers
open ConstructedGoldPbsExternalKeySwitchRadixPreparation (Sources)
open ConstructedGoldPbsExternalRadixCost (claimBytes openingBytes helper_trace_cost zipped_openings)
open NativeGoldHelperVerification (Trace)
open NativeGoldPcsOpening (Opening)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- The final lookup calls the helper PCS verifier at most thirteen times.
Every opening is charged against its distinct serialized field. -/
theorem helper_loop_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : ClassicalGoldRoleBundle.Bundle)
    (roles : Sources b ctx.input) (one : ctx.input.config.repetitions.val = 1)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out)
    (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = [])
    (quota : (ClassicalGoldRoleBundle.parameters b .finalHelper).queries.val = 544)
    (f g t : ℕ) (body : NativeSharedLookupBody.Bound) (plan : NativeSharedLookupHelpers.Plan Opening) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    (run (NativeRegisteredLookup.protocol NativeGoldBlockCode.description.row l.registry l.helper l.parent
      l.requests l.proof f g t) w).run.1.1 = some (.bound body) →
    NativeSharedLookupHelpers.handoff l.helper.width l.proof (some (.bound body)) = some plan →
    let loop := (run (NativeGoldHelperVerification.loop l.tables l.helper l.fieldFuel single l.workerFuel plan.calls
      ⟨body.parent,reached.linear.memory,[]⟩) w).run
    let bytes := (l.proof.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length
    let limit := l.parent.input.length+bytes+195673
    plan.calls.length ≤ 13 ∧ loop.1.progress.lastAccepted.input.length ≤ limit ∧ (¬Slow loop.2 w →
      loop.2.length ≤ 5*bytes+182 ∧ observationWork loop.2 ≤ 127972*limit+5*bytes) := by
  intro l closed built loop bytes limit
  let row := NativeGoldBlockCode.description.row
  have parent := (ConstructedGoldPbsExternalKeySwitchComparisonBody.protocol_cost ctx b roles one single batch mem w reached out ran f g t).2 body closed
  change body.parent.input.length ≤ l.parent.input.length+39673 at parent
  have erased := congrArg Prod.fst (NativeRegisteredLookup.protocol_erasure row l.registry l.helper l.parent
    l.requests l.proof f g t w)
  have geom := NativeSharedLookupHelpers.completed_geometry row l.registry l.helper l.parent l.requests l.proof
    f g t w body (erased.symm.trans closed)
  change NativeSharedLookupHelpers.build l.helper.width body.terminal.point l.proof = some plan at built
  have ordered := (NativeSharedLookupHelpers.build_spec _ _ _ _ built).ordered
  obtain ⟨geometry,launched,selected,_,executed,_⟩ := NativeSharedLookupExecution.bound_origin row l.registry l.helper l.parent l.requests
    l.proof f g t w body (erased.symm.trans closed)
  have launch := NativeSharedLookupChild.launch_spec l.requests.property.le (NativeSharedLookupParent.models l.requests) .retain
    (l.registry.val.map NativeSharedLookupParent.Oracle.geometry) geometry l.proof f g
    (run (NativeSharedLookupParent.prepare row l.registry l.helper l.parent l.requests) w).run.1.1 w launched.1 launched.2 executed
  obtain ⟨_,_,eq,prepared,_,_⟩ := NativeSharedLookupParent.begin_spec _ _ _ _ _ _ _ _ _ _ selected
  cases eq
  have original := NativeRegisteredLookup.prepare_erasure row l.registry l.helper l.parent l.requests w
  have mapped := congrArg Prod.snd (congrArg Prod.fst original)
  have fork := ConstructedGoldPbsExternalKeySwitchComparisonPreparation.fork_cost b ctx roles single batch mem w reached out ran geometry
    (mapped.trans prepared) launch.2.1
  have small : l.proof.roots.val.length ≤ 13 := by
    have size := fork.1
    rw [one,Nat.mul_one] at size
    exact size.le
  have cnt := (NativeSharedLookupHelpers.no_truncation _ _ _ _ built geom.2.2.2.1 geom.2.2.2.2).le.trans small
  have checked := NativeSharedLookupHelpers.calls_checked _ _ _ _ built geom.1 geom.2.1
  have role : l.helper = ClassicalGoldRoleBundle.parameters b .finalHelper := roles.helper
  have width : l.helper.width.val ≤ 4 := role ▸ ClassicalGoldParameterBounds.stage_width _ _
  have vars : l.helper.numVariables.val = 11 := role ▸ (ClassicalGoldRoleBundle.stage_geometry b .finalHelper).1
  have claims (c) (member : c ∈ plan.calls) : claimBytes c ≤ 6858 := by
    obtain ⟨n,k,matrices⟩ := (NativeGoldPcsBinding.check_iff ..).mp (checked _ member)
    have query := CheckedPcsMetadataSize.query_length _ _ width matrices
    have values := CheckedPcsMetadataSize.row_length c.values
    dsimp only [claimBytes]
    omega
  have packet : (plan.calls.map openingBytes).sum ≤ bytes := by rw [ordered]; exact zipped_openings ..
  have trace := NativeGoldHelperVerification.loop_trace l.tables l.helper l.fieldFuel single l.workerFuel plan.calls
    ⟨body.parent,reached.linear.memory,[]⟩ w
  change Trace l.tables l.helper l.fieldFuel single l.workerFuel w plan.calls ⟨body.parent,reached.linear.memory,[]⟩ loop.1 loop.2 at trace
  rw [role] at trace
  have cap := helper_trace_cost b .finalHelper l.tables l.fieldFuel l.workerFuel single quiet quota w trace claims limit (by
    dsimp only [limit]; omega)
  refine ⟨cnt,cap.1,?_⟩
  intro safe
  obtain ⟨count,volume⟩ := cap.2 safe
  have scale := Nat.mul_le_mul_right (9844*limit) cnt
  exact ⟨by omega,volume.trans ((Nat.add_le_add scale (Nat.mul_le_mul_left 5 packet)).trans_eq (by ring))⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonHelpers
