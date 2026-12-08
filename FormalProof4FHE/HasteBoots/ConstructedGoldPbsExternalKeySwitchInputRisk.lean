module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalWireExcess
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchInputWireCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (decode)
open OracleProgram (run)
open MeasureTheory
noncomputable section

abbrev switchInputExceptions {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine) :=
  wireExceptions ctx key initial a (switchInputRemainder ctx key initial)

/-- If the residual work on final-transform, slow-field or expensive lookup-body submissions satisfies the
two adaptive expectations, lifetime false acceptance costs at least 2^128 per unit probability. -/
theorem switch_input_exception_work_128 {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)
    (coins : Measure PrivateCoinReplay.Tape) (dummy : NativeRootMessage.Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (finalQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalInput).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (counts : ∀ n, (∫⁻ e, (switchInputExceptions ctx key initial a n).indicator
      (fun x => ((firstLookupExcess ctx key initial a n x).1 : ENNReal)) e ∂coins.prod InputIndexedOracle.law) ≤
      424 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod InputIndexedOracle.law)
    (volumes : ∀ n, (∫⁻ e, (switchInputExceptions ctx key initial a n).indicator
      (fun x => ((firstLookupExcess ctx key initial a n x).2 : ENNReal)) e ∂coins.prod InputIndexedOracle.law) ≤
      156435456 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod InputIndexedOracle.law) :
    let pre := setup ctx key (decode initial)
    (2 : ENNReal)^128 * (coins.prod InputIndexedOracle.law) {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      expectedServiceWork ctx.bundle pre a (coins.prod InputIndexedOracle.law) := by
  exact wire_exception_work_128 ctx key initial a (switchInputRemainder ctx key initial) coins dummy cache reachable backend
    quota single batch (fun w bytes absent safe => (wire_through_switch_input ctx key initial w bytes quota helperQuota finalQuota single batch absent safe).2)
    counts volumes

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
