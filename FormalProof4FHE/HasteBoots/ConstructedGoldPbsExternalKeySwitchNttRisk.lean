module
public import FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundleExists
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalWireExcess
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchNttWireCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (decode)
open OracleProgram (run)
open MeasureTheory
noncomputable section

/-- All stage quotas in the risk theorem follow from the single deployed descriptor. -/
theorem calibrated_stage_quota (b : ClassicalGoldRoleBundle.Bundle)
    (calibrated : b.specification = ClassicalGoldRoleBundleExists.calibrated) (stage : ClassicalGoldRoleBundle.Stage) :
    (ClassicalGoldRoleBundle.parameters b stage).queries.val = 544 := by
  have header := (ClassicalGoldRoleBundle.entry_descriptor b (ClassicalGoldRoleBundle.roleIndex stage)).2.2
  change (ClassicalGoldRoleBundle.entry b _).initialized.parameters.queries.val = 544
  rw [header,calibrated]
  exact ClassicalGoldRoleBundleExists.calibrated_queries _

abbrev switchNttExceptions {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine) :=
  wireExceptions ctx key initial a (switchNttRemainder ctx key initial)

/-- If the residual work on completed final-transform, slow-field or expensive lookup-body submissions satisfies the
two adaptive expectations, lifetime false acceptance costs at least 2^128 per unit probability. -/
theorem switch_ntt_exception_work_128 {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)
    (coins : Measure PrivateCoinReplay.Tape) (dummy : NativeRootMessage.Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (counts : ∀ n, (∫⁻ e, (switchNttExceptions ctx key initial a n).indicator
      (fun x => ((firstLookupExcess ctx key initial a n x).1 : ENNReal)) e ∂coins.prod InputIndexedOracle.law) ≤
      424 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod InputIndexedOracle.law)
    (volumes : ∀ n, (∫⁻ e, (switchNttExceptions ctx key initial a n).indicator
      (fun x => ((firstLookupExcess ctx key initial a n x).2 : ENNReal)) e ∂coins.prod InputIndexedOracle.law) ≤
      156435456 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod InputIndexedOracle.law) :
    let pre := setup ctx key (decode initial)
    (2 : ENNReal)^128 * (coins.prod InputIndexedOracle.law) {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      expectedServiceWork ctx.bundle pre a (coins.prod InputIndexedOracle.law) := by
  have quota := calibrated_stage_quota ctx.bundle profile .coefficients
  have helperQuota := calibrated_stage_quota ctx.bundle profile .helper
  have finalQuota := calibrated_stage_quota ctx.bundle profile .finalInput
  exact wire_exception_work_128 ctx key initial a (switchNttRemainder ctx key initial) coins dummy cache reachable backend
    quota single batch (fun w bytes absent safe => (wire_through_switch_ntts ctx key initial w bytes quota helperQuota finalQuota single batch absent safe).2)
    counts volumes

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
