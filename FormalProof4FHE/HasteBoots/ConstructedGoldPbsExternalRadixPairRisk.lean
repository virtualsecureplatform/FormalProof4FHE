module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixBodyAllowance
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalComparisonRisk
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
open ConstructedGoldPbsExternalRadixCost (radixBodyLogs radix_pair_packet_cost shortRadixBodies radix_pair_short_allowance)
open InputIndexedOracle (Input World)
open OracleProgram (run)
noncomputable section

/-- The two-half loop completes or its reached bodies escape both the effective-fuel and joint measured allowances. -/
def radixPairRemainder {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input) : Prop :=
  ∃ call mem prior shape ntt,
    ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
    (nttRun call mem w).1 = .verification prior shape (.done ntt) ∧
    let rc := radixCtx call
    let tail := (run (ConstructedGoldClassicalRadixEntry.tailProgram rc ntt) w).run
    let body := radixBodyLogs rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    (∃ final, tail.1 = .done final) ∨ ¬(shortRadixBodies rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length)))

private theorem pair_price (b D n v h u k j : ℕ) (minimum : 139264 ≤ b) (bytes : D ≤ b)
    (front : n ≤ 10*b+8188 ∧ v ≤ volume b 544+(340000*(3*b+1569753)+5*b))
    (radix : h ≤ k+5*D+1904 ∧ u ≤ j+852200*(3*b+D+4500179+25291)+5*D)
    (body : k ≤ b/2 ∧ j ≤ 3420000*(1+b)) :
    n+h ≤ 16*(1+b) ∧ v+u ≤ 112000000*(1+b) := by
  unfold volume at front
  constructor <;> omega

/-- The same per-request charge covers the complete radix loop on any submission that stops
within either half and meets the joint body and field allowances. -/
theorem wire_through_radix_pair {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (covered : ¬radixPairRemainder ctx key initial w bytes) (safe : ¬Slow (wireLog ctx key initial w bytes) w) :
    let result := (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run
    result.1 = false ∧ result.2.length ≤ 16*(1+bytes.length) ∧ observationWork result.2 ≤ 112000000*(1+bytes.length) := by
  by_cases seen : reachesFirstLookup ctx key initial w bytes
  case neg => exact wire_before_first_lookup_allowance ctx key initial w bytes quota single batch seen safe
  obtain ⟨call,mem,prior,shape,ntt,_,_,_,loaded,entered,_⟩ := seen
  let rc := radixCtx call
  let tail := (run (ConstructedGoldClassicalRadixEntry.tailProgram rc ntt) w).run
  let body := radixBodyLogs rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
  have cut : ¬((∃ final, tail.1 = .done final) ∨ ¬(shortRadixBodies rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length)))) :=
    fun beyond => covered ⟨call,mem,prior,shape,ntt,loaded,entered,beyond⟩
  have returned := stopped_verifier call mem w prior shape ntt entered (fun final eq => (not_or.mp cut).1 ⟨final,eq⟩)
  intro result
  have verdict : result.1 = false ∧ result.2 = (nttRun call mem w).2++tail.2 := by
    dsimp only [result]
    simp only [verifyProgram,loaded,OracleProgram.run_bind,ObservationReplay.run_bind,returned,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact ⟨by simp [returned],rfl⟩
  change ¬Slow result.2 w at safe
  rw [verdict.2] at safe
  have front := safe_of_subset safe (List.subset_append_left ..)
  have back := safe_of_subset safe (List.subset_append_right ..)
  obtain ⟨p,roots,same,bundle,trusted,id,callId,proof,stmt,one,many⟩ := loaded_packet ctx key initial w bytes call mem loaded
  let b := (requestCodec.encode p).length
  let D := (p.proof.payload.decomposition.val.flatMap ConstructedGoldPbsExternalPacketCodec.radixCodec.encode).length
  have head := ntt_history call mem w prior shape ntt entered
  have rootAt : roots.id = InputIndexedOracle.sha512 w (profileInput call.bundle) := by rw [id,bundle]
  rw [←bundle] at quota helperQuota
  rw [←one] at single
  rw [←many] at batch
  have paid := ntt_run_cost call mem w p roots trusted stmt proof callId rootAt ((head.1.trans callId).trans rootAt)
    head.2.1 quota single batch front
  have minimum := ConstructedGoldPbsExternalNttLoopCost.handoff_request_minimum rc.ntt p mem w prior shape ntt proof entered
  obtain ⟨space,_,price⟩ := radix_pair_packet_cost rc roots p mem w prior shape ntt trusted callId stmt proof entered quota helperQuota
    single batch (safe_of_subset front head.2.2)
  have tailPaid := price back
  change tail.2.length ≤ body.length+5*D+1904 ∧
    observationWork tail.2 ≤ observationWork body+852200*(3*b+D+4500179+25291)+5*D at tailPaid
  have bodyPaid : body.length ≤ b/2 ∧ observationWork body ≤ 3420000*(1+b) := by
    rcases not_not.mp (not_or.mp cut).2 with short | measured
    · exact radix_pair_short_allowance rc roots p mem w prior shape ntt trusted callId stmt proof entered quota helperQuota
        single batch (safe_of_subset front head.2.2) short
    · simpa only [b,same] using measured
  have total := pair_price b D _ _ _ _ _ _ minimum space paid tailPaid bodyPaid
  rw [verdict.2,List.length_append,join]
  simpa only [b,same] using And.intro verdict.1 total

/-- Positive excess on an actual adaptive tick requires a submission, and either a slow field
stream, two completed radix halves, or registered bodies exceeding their joint allowance. -/
theorem radix_pair_excess_support {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)
    (n : ℕ) (e : PrivateCoinReplay.Tape × World)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (positive : firstLookupExcess ctx key initial a n e ≠ (0,0)) :
    let pre := setup ctx key (decode initial)
    let bytes := ((state ctx.bundle (run pre e.2).run.1 a e n).machine.tapes 0)
    e ∈ sent ctx.bundle pre a n ∧ (radixPairRemainder ctx key initial e.2 bytes ∨ Slow (wireLog ctx key initial e.2 bytes) e.2) := by
  exact wire_excess_support ctx key initial a (radixPairRemainder ctx key initial) n e quota single batch
    (fun w bytes absent safe => (wire_through_radix_pair ctx key initial w bytes quota helperQuota single batch absent safe).2) positive

/-- Adaptive ticks on which resource excess may remain after pricing both radix halves. -/
def radixPairExceptions {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine) (n : ℕ) :
    Set (PrivateCoinReplay.Tape × World) :=
  wireExceptions ctx key initial a (radixPairRemainder ctx key initial) n

open MeasureTheory

/-- The remaining count and volume integrals in the lifetime risk theorem only charge exceptional submissions.
Expectations are taken in the original adaptive experiment, including every earlier response and prequery. -/
theorem radix_pair_exception_work_128 {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)
    (coins : Measure PrivateCoinReplay.Tape) (dummy : NativeRootMessage.Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (counts : ∀ n, (∫⁻ e, (radixPairExceptions ctx key initial a n).indicator
      (fun x => ((firstLookupExcess ctx key initial a n x).1 : ENNReal)) e ∂coins.prod InputIndexedOracle.law) ≤
      424 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod InputIndexedOracle.law)
    (volumes : ∀ n, (∫⁻ e, (radixPairExceptions ctx key initial a n).indicator
      (fun x => ((firstLookupExcess ctx key initial a n x).2 : ENNReal)) e ∂coins.prod InputIndexedOracle.law) ≤
      156435456 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod InputIndexedOracle.law) :
    let pre := setup ctx key (decode initial)
    (2 : ENNReal)^128 * (coins.prod InputIndexedOracle.law) {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      expectedServiceWork ctx.bundle pre a (coins.prod InputIndexedOracle.law) := by
  exact wire_exception_work_128 ctx key initial a (radixPairRemainder ctx key initial) coins dummy cache reachable backend
    quota single batch (fun w bytes absent safe => (wire_through_radix_pair ctx key initial w bytes quota helperQuota single batch absent safe).2)
    counts volumes

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
