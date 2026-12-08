module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalComparisonCost
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalWireExcess
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardWireCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (requestCodec decode)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalRadixCost (first_complete_comparison_cost shortComparison bodyAllowance linearProofBytes)
open NativeGoldPbsRadixLoop (prepare)
open InputIndexedOracle (Input World)
open OracleProgram (run)
noncomputable section

/-- A submission passes the first complete comparison, or its registered body uses enough work
to escape both the short-run and measured allowances. All components come from the actual wire execution. -/
def comparisonRemainder {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input) : Prop :=
  ∃ call mem prior shape ntt half reached out,
    ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
    (nttRun call mem w).1 = .verification prior shape (.done ntt) ∧
    prepare (ConstructedGoldClassicalRadixEntry.loopInput (radixCtx call)) 0 = some half ∧
    (childRun call ntt half w).1 = .lookup reached out ∧
    let l := NativeGoldRadixProgram.lookupContext
      (half.context (ConstructedGoldClassicalRadixEntry.loopInput (radixCtx call)).runtime ntt.parent) reached
    NativeGoldRadixProgram.completion out ≠ none ∨ ¬(shortComparison l w ∨ bodyAllowance l bytes.length w)

private theorem whole_price (b L O n v h u j x : ℕ) (minimum : 139264 ≤ b) (paid : L+O ≤ b)
    (front : n ≤ 10*b+8188 ∧ v ≤ volume b 544+(340000*(3*b+1569753)+5*b))
    (linear : h ≤ 5*L+585 ∧ u ≤ 180000*(3*b+1479753+L+216129)+5*L)
    (lookup : j ≤ b/2+5*O+367 ∧ x ≤ 8400000*(1+b)) :
    n+(h+j) ≤ 16*(1+b) ∧ v+(u+x) ≤ 112000000*(1+b) := by
  unfold volume at front
  constructor <;> omega

set_option maxHeartbeats 1600000 in
/-- Rejection during the first comparison stays within the existing per-submission charge,
including the setup-dependent header checks and every preceding verifier phase. -/
theorem wire_through_first_comparison {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (covered : ¬comparisonRemainder ctx key initial w bytes) (safe : ¬Slow (wireLog ctx key initial w bytes) w) :
    let result := (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run
    result.1 = false ∧ result.2.length ≤ 16*(1+bytes.length) ∧ observationWork result.2 ≤ 112000000*(1+bytes.length) := by
  by_cases seen : reachesFirstLookup ctx key initial w bytes
  case neg => exact wire_before_first_lookup_allowance ctx key initial w bytes quota single batch seen safe
  obtain ⟨call,mem,prior,shape,ntt,half,reached,out,loaded,entered,selected,ran⟩ := seen
  let rc := radixCtx call
  let input := ConstructedGoldClassicalRadixEntry.loopInput rc
  let child := half.context input.runtime ntt.parent
  let l := NativeGoldRadixProgram.lookupContext child reached
  have cut : ¬(NativeGoldRadixProgram.completion out ≠ none ∨ ¬(shortComparison l w ∨ bodyAllowance l bytes.length w)) :=
    fun beyond => covered ⟨call,mem,prior,shape,ntt,half,reached,out,loaded,entered,selected,ran,beyond⟩
  have stopped := not_not.mp (not_or.mp cut).1
  have short := not_not.mp (not_or.mp cut).2
  let tail := (run (ConstructedGoldClassicalRadixEntry.tailProgram rc ntt) w).run
  have adv : NativeGoldPbsRadixLoop.advance ⟨ntt.parent,ntt.memory,[]⟩ half (childRun call ntt half w).1 = none := by
    rw [ran]; simp only [NativeGoldPbsRadixLoop.advance,stopped,Option.map_none]
  have tailEq : tail = (.stopped ⟨ntt.parent,ntt.memory,[]⟩ half (childRun call ntt half w).1,(childRun call ntt half w).2) := by
    simp only [tail,rc,ConstructedGoldClassicalRadixEntry.tailProgram,NativeGoldPbsRadixLoop.loop,selected,
      OracleProgram.run_bind,ObservationReplay.run_bind]
    unfold childRun at adv
    rw [adv]
    simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  have returned := stopped_verifier call mem w prior shape ntt entered (by
    intro final
    change tail.1 ≠ _
    rw [tailEq]; intro bad; contradiction)
  intro result
  have verdict : result.1 = false ∧ result.2 = (nttRun call mem w).2++(childRun call ntt half w).2 := by
    dsimp only [result]
    simp only [verifyProgram,loaded,OracleProgram.run_bind,ObservationReplay.run_bind,returned,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact ⟨by simp [returned],congrArg ((nttRun call mem w).2 ++ ·) (congrArg Prod.snd tailEq)⟩
  change ¬Slow result.2 w at safe
  rw [verdict.2] at safe
  have front := safe_of_subset safe (List.subset_append_left ..)
  have back := safe_of_subset safe (List.subset_append_right ..)
  obtain ⟨p,roots,same,bundle,trusted,id,callId,proof,stmt,one,many⟩ := loaded_packet ctx key initial w bytes call mem loaded
  let b := (requestCodec.encode p).length
  have head := ntt_history call mem w prior shape ntt entered
  have rootAt : roots.id = InputIndexedOracle.sha512 w (profileInput call.bundle) := by rw [id,bundle]
  rw [←bundle] at quota helperQuota
  rw [←one] at single
  rw [←many] at batch
  have nttPaid := ntt_run_cost call mem w p roots trusted stmt proof callId rootAt ((head.1.trans callId).trans rootAt)
    head.2.1 quota single batch front
  have nttSafe := safe_of_subset front head.2.2
  have previous := (ConstructedGoldPbsExternalNttLoopCost.handoff_loop_cost rc.ntt roots p mem w prior shape (.done ntt)
    trusted callId stmt proof entered quota batch nttSafe).2.2 ntt rfl
  have minimum := ConstructedGoldPbsExternalNttLoopCost.handoff_request_minimum rc.ntt p mem w prior shape ntt proof entered
  let L := linearProofBytes half.proof
  let O := (l.proof.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length+
    (l.proof.sourceOpening.val.flatMap NativeGoldBatchOpening.codec.encode).length
  have disjoint : L+O ≤ b := by
    dsimp only [O]
    rw [←Nat.add_assoc]
    exact ConstructedGoldPbsExternalRadixCost.prepared_radix_opening_bytes rc p 0 half proof selected
  have fixed : input.setup.config = ConstructedGoldPbsHadamardEntry.config 1 1 := congrArg NativeGoldPbsSetupWire.Setup.config trusted
  have roles := ConstructedGoldPbsExternalRadixCost.prepared_sources rc 0 half fixed selected
  obtain ⟨pre,split,charge⟩ := ConstructedGoldPbsExternalRadixCost.before_lookup child call.bundle roles w quota call.single
    single call.batch ntt.memory
  change (childRun call ntt half w).2 = pre++ConstructedGoldPbsExternalRadixCost.lookupLog child call.single call.batch w
    (childRun call ntt half w).1 at split
  rw [ran] at split
  let log := (run (NativeGoldLookupVerification.program l call.single call.batch reached.linear.memory) w).run.2
  change (childRun call ntt half w).2 = pre++log at split
  rw [split] at back
  obtain ⟨h,v⟩ := charge (safe_of_subset back (List.subset_append_left ..))
  change pre.length ≤ 5*L+585 at h
  change observationWork pre ≤ 180000*(ntt.parent.input.length+L+216129)+5*L at v
  change ntt.parent.input.length ≤ 3*b+1479753 at previous
  have short' : shortComparison l w ∨ bodyAllowance l b w := by simpa only [b,same] using short
  have price := (first_complete_comparison_cost rc roots p mem w prior shape ntt half trusted callId stmt proof entered selected
    quota helperQuota single batch nttSafe reached out ran).2 short' (safe_of_subset back (List.subset_append_right ..))
  change log.length ≤ b/2+5*O+367 ∧ observationWork log ≤ 8400000*(1+b) at price
  have total := whole_price b L O _ _ _ _ _ _ minimum disjoint nttPaid ⟨h,v.trans (by omega)⟩ price
  rw [verdict.2,split,List.length_append,List.length_append,join,join]
  simpa only [b,same] using And.intro verdict.1 total

/-- Positive excess on an actual adaptive tick requires a submission, and either a slow field
stream, a completed first comparison, or a registered body exceeding its allowance. -/
theorem comparison_excess_support {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)
    (n : ℕ) (e : PrivateCoinReplay.Tape × World)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (positive : firstLookupExcess ctx key initial a n e ≠ (0,0)) :
    let pre := setup ctx key (decode initial)
    let bytes := ((state ctx.bundle (run pre e.2).run.1 a e n).machine.tapes 0)
    e ∈ sent ctx.bundle pre a n ∧ (comparisonRemainder ctx key initial e.2 bytes ∨ Slow (wireLog ctx key initial e.2 bytes) e.2) := by
  exact wire_excess_support ctx key initial a (comparisonRemainder ctx key initial) n e quota single batch
    (fun w bytes absent safe => (wire_through_first_comparison ctx key initial w bytes quota helperQuota single batch absent safe).2) positive

/-- Adaptive ticks on which resource excess may remain after pricing the first comparison. -/
def comparisonExceptions {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine) (n : ℕ) :
    Set (PrivateCoinReplay.Tape × World) :=
  wireExceptions ctx key initial a (comparisonRemainder ctx key initial) n

open MeasureTheory

/-- The remaining count and volume integrals in the lifetime risk theorem only charge exceptional submissions.
Expectations are taken in the original adaptive experiment, including every earlier response and prequery. -/
theorem comparison_exception_work_128 {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)
    (coins : Measure PrivateCoinReplay.Tape) (dummy : NativeRootMessage.Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (counts : ∀ n, (∫⁻ e, (comparisonExceptions ctx key initial a n).indicator
      (fun x => ((firstLookupExcess ctx key initial a n x).1 : ENNReal)) e ∂coins.prod InputIndexedOracle.law) ≤
      424 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod InputIndexedOracle.law)
    (volumes : ∀ n, (∫⁻ e, (comparisonExceptions ctx key initial a n).indicator
      (fun x => ((firstLookupExcess ctx key initial a n x).2 : ENNReal)) e ∂coins.prod InputIndexedOracle.law) ≤
      156435456 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod InputIndexedOracle.law) :
    let pre := setup ctx key (decode initial)
    (2 : ENNReal)^128 * (coins.prod InputIndexedOracle.law) {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      expectedServiceWork ctx.bundle pre a (coins.prod InputIndexedOracle.law) := by
  exact wire_exception_work_128 ctx key initial a (comparisonRemainder ctx key initial) coins dummy cache reachable backend
    quota single batch (fun w bytes absent safe => (wire_through_first_comparison ctx key initial w bytes quota helperQuota single batch absent safe).2)
    counts volumes

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
