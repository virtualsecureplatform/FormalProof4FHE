module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetupTargets
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (target)
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup setup_fixed_on_prefix)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory ProbabilityTheory
noncomputable section

/-- The two native batch failure selectors read the actual next primitive
and parse its framed input. The profile digest is recovered from the trusted
setup's public bytes, on the same execution as the query being scored. -/
theorem native_batch_prefix {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M))
    (a : Machine) (t : Tape) (n fuel : ℕ) (w : World) (role : Fin 4) (dummy : Digest) :
    let pre := setup ctx key decode
    let profile := fun other => (fun i : Fin 64 => ((run pre other).run.1.publicData[i.val]?).getD 0)
    let p := primitivePrefix ctx.bundle pre a t n fuel
    let x := target ctx.bundle role
    let r := NativeBrakedownCalibration.radius .goldilocks x.role
    let step := @OracleProgramMachine.step PrivateCoinByteMachine.State
    let bad := fun id (other : World) => NativeGoldBatchFieldProximity.event dummy x.ctx x.primitive r id step (p other).run other ∨
      NativeGoldBatchProfileColumnExposure.event dummy x.ctx x.primitive id step (p other).run r other
    (law[|{other | (p other).run = (p w).run}]) {other | bad (profile other) other} ≤
      1/(2 : ENNReal)^164 + 1/2^141 := by
  intro pre profile p x r step bad
  have replay := primitive_replay ctx.bundle pre a t n fuel
  rw [NativeShakeProjection.conditional_event_congr replay w _ (bad (profile w)) (fun other same => by
    change bad (fun i => ((run pre other).run.1.publicData[i.val]?).getD 0) other ↔ _
    rw [setup_fixed_on_prefix ctx.bundle pre a t n fuel w other same])]
  let f := fun other => NativeGoldBatchFieldProximity.event dummy x.ctx x.primitive r (profile w) step (p other).run other
  let c := fun other => NativeGoldBatchProfileColumnExposure.event dummy x.ctx x.primitive (profile w) step (p other).run r other
  change (law[|{other | (p other).run = (p w).run}]) ({other | f other} ∪ {other | c other}) ≤ _
  have valid := NativeGoldBatchCalibration.radius_valid x.ctx x.tables x.message x.block x.blowup x.constructed x.primitive x.role x.compatible
  apply (measure_union_le _ _).trans
  apply (add_le_add (NativeGoldBatchFieldProximity.conditional_bound dummy x.ctx x.primitive r (profile w) step replay w valid.1 valid.2)
    (NativeGoldBatchProfileColumnExposure.conditional_bound replay dummy x.ctx x.primitive (profile w) step w r)).trans
  apply (add_le_add (NativeGoldBatchCalibration.field_risk_le_loss dummy x.ctx x.primitive r step _)
    (NativeGoldBatchProfileColumnExposure.risk_le_loss dummy x.ctx x.primitive step _ r)).trans
  rw [NativeGoldBatchArithmetic.combined x.ctx x.tables x.message x.block x.blowup x.constructed x.primitive,
    x.compatible.width,x.compatible.height,x.compatible.message]
  apply (GoldPBSArithmeticCalibration.opening_coe x.role x.ctx.parameters.queries.val).ge.trans
  have bound := ENNReal.coe_le_coe.mpr (GoldPBSArithmeticCalibration.opening_le x.role _ x.compatible.queries)
  simpa only [ENNReal.coe_add,ENNReal.coe_div (by positivity : (2 : NNReal)^164 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^141 ≠ 0),ENNReal.coe_pow,ENNReal.coe_ofNat,ENNReal.coe_one] using bound

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
