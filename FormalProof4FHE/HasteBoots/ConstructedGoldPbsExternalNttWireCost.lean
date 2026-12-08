module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHeaderCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPublicBudget
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context original)
open ConstructedGoldPbsExternalSetup (Key Packet Roots publicSetup setup deploy)
open ConstructedGoldPbsExternalPacketCodec (requestCodec decode)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World sha512)
open OracleProgram (run)
noncomputable section

def nttRun {M : Type} (call : Context M) (mem : M) (w : World) :=
  (run (ConstructedGoldClassicalNttEntry.program (original call).monomial.accumulator.radix.ntt mem) w).run

def passedNtt {M : Type} : ConstructedGoldClassicalNttEntry.Outcome M → Bool
  | .verification _ _ (.done _) => true
  | _ => false

/-- The outer verifier starts radix verification exactly on this handoff. -/
def reachesRadix {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input) : Prop :=
  ∃ call mem, ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
    passedNtt (nttRun call mem w).1 = true

private theorem radix_absent {M : Type} (call : Context M) (mem : M) (w : World) (stopped : passedNtt (nttRun call mem w).1 = false) :
    (run (ConstructedGoldClassicalStandardEntry.program call mem) w).run =
      (.prior (.prior (.prior (.prior (nttRun call mem w).1))),(nttRun call mem w).2) := by
  simp only [ConstructedGoldClassicalStandardEntry.program,ConstructedGoldClassicalKeySwitchEntry.program,
    ConstructedGoldClassicalMonomialEntry.program,ConstructedGoldClassicalAccumulatorEntry.program,
    ConstructedGoldClassicalRadixEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
  unfold nttRun at *
  cases out : (run (ConstructedGoldClassicalNttEntry.program (original call).monomial.accumulator.radix.ntt mem) w).run.1 <;>
    simp only [out,passedNtt] at stopped
  case' verification prior shape result => cases result <;> try contradiction
  all_goals simp only [ConstructedGoldClassicalRadixEntry.afterNtt,ConstructedGoldClassicalAccumulatorEntry.afterRadix,
    ConstructedGoldClassicalMonomialEntry.afterAccumulator,ConstructedGoldClassicalKeySwitchEntry.afterMonomial,
    run,CanonicalTranscriptSampler.run_pure,List.append_nil]

private theorem ntt_run_cost {M : Type} (call : Context M) (initial : M) (w : World) (p : Packet Unit) (roots : Roots)
    (trusted : (expectedSetup call).inner = publicSetup roots) (stmt : call.statement = p.statement) (proof : call.proof = p.proof)
    (callId : call.id = roots.id) (rootAt : roots.id = sha512 w (profileInput call.bundle))
    (proofId : call.proof.profileId = sha512 w (profileInput call.bundle)) (version : call.proof.protocolVersion = 12)
    (profile : (ClassicalGoldRoleBundle.parameters call.bundle .coefficients).queries.val = 544)
    (single : ∀ q ws m v, (run (call.single q ws m) v).run.2 = [])
    (batch : ∀ q ws m v, (run (call.batch q ws m) v).run.2 = []) :
    let b := (requestCodec.encode p).length
    ¬Slow (nttRun call initial w).2 w → (nttRun call initial w).2.length ≤ 10*b+8188 ∧
      observationWork (nttRun call initial w).2 ≤ volume b 544 + (340000*(3*b+1569753)+5*b) := by
  intro b safe
  let ctx := (original call).monomial.accumulator.radix.ntt
  let pre := earlyPrefix call initial w
  have sub : pre.2 ⊆ (nttRun call initial w).2 := by
    simp only [nttRun,ConstructedGoldClassicalNttEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.subset_append_left ..
  have paid := authenticated_prefix_cost call initial w p roots trusted stmt proof (callId.trans rootAt) rootAt proofId version single
    (safe_of_subset safe sub)
  rw [profile] at paid
  change pre.2.length ≤ 5*b+4516 ∧ observationWork pre.2 ≤ volume b 544 at paid
  have parts : nttRun call initial w =
      let tail := (run (ConstructedGoldClassicalNttEntry.afterPrefix ctx pre.1) w).run
      (tail.1,pre.2++tail.2) := by simp only [nttRun,ConstructedGoldClassicalNttEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]; rfl
  cases handoff : ConstructedGoldClassicalNttEntry.handoff pre.1 with
  | none =>
    have same : (nttRun call initial w).2 = pre.2 := by
      rw [parts]; simp only [ConstructedGoldClassicalNttEntry.afterPrefix,handoff,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    rw [same]; exact ⟨by omega,Nat.le_trans paid.2 (Nat.le_add_right ..)⟩
  | some prior =>
    cases built : NativeGoldNttRelationWire.construct ctx.runtime.tables (NativeGoldPbsParameters.retained ctx.bundle 0) 1024 with
    | none =>
      have same : (nttRun call initial w).2 = pre.2 := by
        rw [parts]; simp only [ConstructedGoldClassicalNttEntry.afterPrefix,handoff,built,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      rw [same]; exact ⟨by omega,Nat.le_trans paid.2 (Nat.le_add_right ..)⟩
    | some shape =>
      let tail := (run (ConstructedGoldClassicalNttEntry.tailProgram ctx prior shape) w).run
      have both : nttRun call initial w = (.verification prior shape tail.1,pre.2++tail.2) := by
        rw [parts]; simp only [tail,ConstructedGoldClassicalNttEntry.afterPrefix,handoff,built,OracleProgram.run_bind,ObservationReplay.run_bind,
          run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      rw [both] at safe ⊢
      have later := ConstructedGoldPbsExternalNttLoopCost.handoff_loop_cost ctx roots p initial w prior shape tail.1 trusted callId stmt proof
        (congrArg Prod.fst both) profile batch (safe_of_subset safe (List.subset_append_right ..))
      change tail.2.length ≤ 5*b+3672 ∧ observationWork tail.2 ≤ 340000*(3*b+1569753)+5*b ∧ _ at later
      rw [List.length_append,join]
      exact ⟨by omega,Nat.add_le_add paid.2 later.2.1⟩

set_option maxHeartbeats 1400000 in
/-- Every external request returning before radix rejects. This includes
arbitrary malformed bytes and partial progress in any of the 17 transforms. -/
theorem wire_before_radix_meter {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (stopped : ¬reachesRadix ctx key initial w bytes) (safe : ¬Slow (wireLog ctx key initial w bytes) w) :
    let result := (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run
    result.1 = false ∧ result.2.length ≤ 12*(1+bytes.length) ∧ observationWork result.2 ≤ 112000000*(1+bytes.length) := by
  let d := (run (setup ctx key (decode initial)) w).run.1
  cases parsed : NativeExactCodec.read requestCodec bytes with
  | none =>
    have failed : d.decode bytes = none := by
      simp only [d,setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
        run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,deploy,decode,parsed,Option.map_none]
    have empty : (run (verifyProgram ctx.bundle d bytes) w).run = (false,[]) := by
      simp only [verifyProgram,failed,run,CanonicalTranscriptSampler.run_pure]
    intro result
    rw [show result = (false,[]) from empty]
    exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
  | some p =>
    have same := (NativeExactCodec.read_iff _ _ _).mp parsed
    have atLeast : 128 ≤ bytes.length := by
      rw [←same,ConstructedGoldPbsExternalPacketCodec.encode_request,List.length_append]
      exact (ConstructedGoldPbsExternalPacketCodec.proof_size _).trans (Nat.le_add_left ..)
    have decoded : ∃ (roots : Roots) (call : Context M), d.decode bytes = some (call,initial) ∧
        call.bundle = ctx.bundle ∧ (expectedSetup call).inner = publicSetup roots ∧ roots.id = sha512 w (profileInput ctx.bundle) ∧
        call.id = roots.id ∧ call.proof = p.proof ∧ call.statement = p.statement ∧ call.single = ctx.single ∧ call.batch = ctx.batch := by
      simp only [d,setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
        run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,deploy,decode,parsed,Option.map_some]
      exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨roots,call,loaded,bundle,trusted,id,callId,proof,stmt,one,many⟩ := decoded
    intro result
    by_cases good : p.proof.profileId = sha512 w (profileInput ctx.bundle) ∧ p.proof.protocolVersion = 12 ∧
        (NativeGoldPbsPublicInputs.build (ConstructedGoldPbsHadamardEntry.config 1 1) p.statement).isSome
    · by_cases valid : payloadShape p.proof.payload
      · have noRadix : passedNtt (nttRun call initial w).1 = false := by
          cases reached : passedNtt (nttRun call initial w).1 with
          | false => rfl
          | true => exact (stopped ⟨call,initial,loaded,reached⟩).elim
        have returned := radix_absent call initial w noRadix
        have verdict : result.1 = false ∧ result.2 = (nttRun call initial w).2 := by
          change (run (verifyProgram ctx.bundle d bytes) w).run.1 = false ∧ (run (verifyProgram ctx.bundle d bytes) w).run.2 = _
          simp only [verifyProgram,loaded,OracleProgram.run_bind,ObservationReplay.run_bind,returned,
            run,CanonicalTranscriptSampler.run_pure,List.append_nil]
          exact ⟨by simp [returned],trivial⟩
        change ¬Slow result.2 w at safe
        rw [verdict.2] at safe
        have rootAt : roots.id = sha512 w (profileInput call.bundle) := by rw [id,bundle]
        have paid := ntt_run_cost call initial w p roots trusted stmt proof callId rootAt (by rw [proof,bundle]; exact good.1)
          (by rw [proof]; exact good.2.1) (bundle ▸ quota) (one ▸ single) (many ▸ batch) safe
        have minimum := payload_request_size p good.2.2 valid
        rw [same] at minimum paid
        refine ⟨verdict.1,?_⟩
        rw [verdict.2]
        unfold volume at paid
        exact ⟨by omega,by omega⟩
      · have config : (expectedSetup call).inner.config = ConstructedGoldPbsHadamardEntry.config 1 1 := by rw [trusted]; rfl
        have rejected := payload_rejected_cost d call initial bytes w loaded (by rw [callId,id,bundle])
          (by rw [proof,bundle]; exact good.1) (by rw [proof]; exact good.2.1) config (by rw [proof]; exact valid)
        rw [bundle] at rejected
        change result.1 = false ∧ result.2.length ≤ 63 ∧ observationWork result.2 ≤ 35455 at rejected
        exact ⟨rejected.1,by omega,by omega⟩
    · have rejected := canonical_preflight_reject ctx key initial w p good
      rw [same] at rejected
      change result.1 = false ∧ result.2.length ≤ 24 ∧ observationWork result.2 ≤ 15448 at rejected
      exact ⟨rejected.1,by omega,by omega⟩

theorem wire_before_radix_allowance {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (stopped : ¬reachesRadix ctx key initial w bytes) (safe : ¬Slow (wireLog ctx key initial w bytes) w) :
    let result := (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run
    result.1 = false ∧ result.2.length ≤ 500*(1+bytes.length) ∧ observationWork result.2 ≤ 112000000*(1+bytes.length) := by
  obtain ⟨verdict,count,volume⟩ := wire_before_radix_meter ctx key initial w bytes quota single batch stopped safe
  exact ⟨verdict,count.trans (Nat.mul_le_mul_right _ (by decide : 12 ≤ 500)),volume⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
