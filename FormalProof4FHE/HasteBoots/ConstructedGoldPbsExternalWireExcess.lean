module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalFirstLookupRisk
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (decode)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open InputIndexedOracle (Input World)
open OracleProgram (run)
noncomputable section

/-- Transfer a proved whole-request price to the support of positive adaptive excess. -/
theorem wire_excess_support {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)
    (rem : World → Input → Prop)
    (n : ℕ) (e : PrivateCoinReplay.Tape × World)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (price : ∀ w bytes, ¬rem w bytes → ¬Slow (wireLog ctx key initial w bytes) w →
      (wireLog ctx key initial w bytes).length ≤ 16*(1+bytes.length) ∧
      observationWork (wireLog ctx key initial w bytes) ≤ 112000000*(1+bytes.length))
    (positive : firstLookupExcess ctx key initial a n e ≠ (0,0)) :
    let pre := setup ctx key (decode initial)
    let bytes := ((state ctx.bundle (run pre e.2).run.1 a e n).machine.tapes 0)
    e ∈ sent ctx.bundle pre a n ∧ (rem e.2 bytes ∨ Slow (wireLog ctx key initial e.2 bytes) e.2) := by
  intro pre bytes
  have sentAt := (first_lookup_excess_support ctx key initial a n e quota single batch positive).1
  refine ⟨sentAt,?_⟩
  by_contra! h
  have charge := price e.2 bytes h.1 h.2
  let d := (run pre e.2).run.1
  let s := state ctx.bundle d a e n
  change (run (verifyProgram ctx.bundle d (s.machine.tapes 0)) e.2).run.2.length ≤ 16*(1+(s.machine.tapes 0).length) ∧
    observationWork (run (verifyProgram ctx.bundle d (s.machine.tapes 0)) e.2).run.2 ≤ 112000000*(1+(s.machine.tapes 0).length) at charge
  have yes : calls a s = true := sentAt
  have count : tickObservations ctx key (decode initial) a n e ≤ 16*paidWork ctx key (decode initial) a n e := by
    simp only [tickObservations,paidWork,prefix_value]
    change (run (advanceProgram ctx.bundle d a e.1 s) e.2).run.2.length ≤ 16*tickPrice a d s
    simpa only [advanceProgram,tickPrice,yes,↓reduceIte,OracleProgram.run_bind,ObservationReplay.run_bind,
      run,CanonicalTranscriptSampler.run_pure,List.append_nil] using charge.1
  have volume : tickVolume ctx key (decode initial) a n e ≤ 112000000*paidWork ctx key (decode initial) a n e := by
    simp only [tickVolume,paidWork,prefix_value]
    change observationWork (run (advanceProgram ctx.bundle d a e.1 s) e.2).run.2 ≤ 112000000*tickPrice a d s
    simpa only [advanceProgram,tickPrice,yes,↓reduceIte,OracleProgram.run_bind,ObservationReplay.run_bind,
      run,CanonicalTranscriptSampler.run_pure,List.append_nil] using charge.2
  exact positive (by simp only [firstLookupExcess,Nat.sub_eq_zero_of_le count,Nat.sub_eq_zero_of_le volume])

/-- Adaptive ticks on which resource excess may remain after applying a proved whole-request charge. -/
def wireExceptions {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine) (rem : World → Input → Prop) (n : ℕ) :
    Set (PrivateCoinReplay.Tape × World) :=
  let pre := setup ctx key (decode initial)
  {e | let bytes := (state ctx.bundle (run pre e.2).run.1 a e n).machine.tapes 0
       e ∈ sent ctx.bundle pre a n ∧ (rem e.2 bytes ∨ Slow (wireLog ctx key initial e.2 bytes) e.2)}

open MeasureTheory

/-- The remaining count and volume integrals in the lifetime risk theorem only charge exceptional submissions.
Expectations are taken in the original adaptive experiment, including every earlier response and prequery. -/
theorem wire_exception_work_128 {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)
    (rem : World → Input → Prop)
    (coins : Measure PrivateCoinReplay.Tape) (dummy : NativeRootMessage.Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (price : ∀ w bytes, ¬rem w bytes → ¬Slow (wireLog ctx key initial w bytes) w →
      (wireLog ctx key initial w bytes).length ≤ 16*(1+bytes.length) ∧
      observationWork (wireLog ctx key initial w bytes) ≤ 112000000*(1+bytes.length))
    (counts : ∀ n, (∫⁻ e, (wireExceptions ctx key initial a rem n).indicator
      (fun x => ((firstLookupExcess ctx key initial a n x).1 : ENNReal)) e ∂coins.prod InputIndexedOracle.law) ≤
      424 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod InputIndexedOracle.law)
    (volumes : ∀ n, (∫⁻ e, (wireExceptions ctx key initial a rem n).indicator
      (fun x => ((firstLookupExcess ctx key initial a n x).2 : ENNReal)) e ∂coins.prod InputIndexedOracle.law) ≤
      156435456 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod InputIndexedOracle.law) :
    let pre := setup ctx key (decode initial)
    (2 : ENNReal)^128 * (coins.prod InputIndexedOracle.law) {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      expectedServiceWork ctx.bundle pre a (coins.prod InputIndexedOracle.law) := by
  have outside (n e) (absent : e ∉ wireExceptions ctx key initial a rem n) :
      firstLookupExcess ctx key initial a n e = (0,0) := by
    by_contra positive
    exact absent (wire_excess_support ctx key initial a rem n e quota single batch price positive)
  apply first_lookup_excess_work_128 ctx key initial a coins dummy cache reachable backend
  · intro n
    refine le_trans (lintegral_mono fun e => ?_) (counts n)
    by_cases inside : e ∈ wireExceptions ctx key initial a rem n
    · rw [Set.indicator_of_mem inside]
    · simp [Set.indicator_of_notMem inside,outside n e inside]
  · intro n
    refine le_trans (lintegral_mono fun e => ?_) (volumes n)
    by_cases inside : e ∈ wireExceptions ctx key initial a rem n
    · rw [Set.indicator_of_mem inside]
    · simp [Set.indicator_of_notMem inside,outside n e inside]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
