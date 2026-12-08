module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixHandoff
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttMinimum
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardWireCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context original)
open ConstructedGoldPbsExternalSetup (Key Packet Roots publicSetup setup deploy)
open ConstructedGoldPbsExternalPacketCodec (requestCodec decode)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalRadixCost (first_radix_handoff lookupLog)
open NativeGoldPbsRadixLoop (prepare)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World sha512)
open OracleProgram (run)
noncomputable section

abbrev radixCtx {M : Type} (call : Context M) := (original call).monomial.accumulator.radix
abbrev childRun {M : Type} (call : Context M) (ntt : NativeGoldPbsNttLoop.Progress M)
    (half : NativeGoldPbsRadixLoop.Call) (w : World) :=
  (run (NativeGoldRadixProgram.program
    (half.context (ConstructedGoldClassicalRadixEntry.loopInput (radixCtx call)).runtime ntt.parent)
    (radixCtx call).ntt.single (radixCtx call).ntt.batch ntt.memory) w).run

/-- The first radix half actually called the comparison lookup verifier,
including calls whose lookup subsequently rejects. -/
def reachesFirstLookup {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input) : Prop :=
  ∃ call mem prior shape ntt half reached out,
    ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
    (nttRun call mem w).1 = .verification prior shape (.done ntt) ∧
    prepare (ConstructedGoldClassicalRadixEntry.loopInput (radixCtx call)) 0 = some half ∧
    (childRun call ntt half w).1 = .lookup reached out

private theorem first_stopped {M : Type} (call : Context M) (ntt : NativeGoldPbsNttLoop.Progress M) (w : World)
    (absent : ∀ half, prepare (ConstructedGoldClassicalRadixEntry.loopInput (radixCtx call)) 0 = some half →
      ∀ reached out, (childRun call ntt half w).1 ≠ .lookup reached out) :
    let input := ConstructedGoldClassicalRadixEntry.loopInput (radixCtx call)
    let tail := (run (ConstructedGoldClassicalRadixEntry.tailProgram (radixCtx call) ntt) w).run
    (∀ finished, tail.1 ≠ .done finished) ∧
      (tail.2 = [] ∨ ∃ half, prepare input 0 = some half ∧ tail.2 = (childRun call ntt half w).2 ∧
        lookupLog (half.context input.runtime ntt.parent) call.single call.batch w (childRun call ntt half w).1 = []) := by
  intro input tail
  cases prepared : prepare input 0 with
  | none =>
    simp only [tail,ConstructedGoldClassicalRadixEntry.tailProgram,NativeGoldPbsRadixLoop.loop,
      show prepare (ConstructedGoldClassicalRadixEntry.loopInput (radixCtx call)) 0 = none from prepared,
      run,CanonicalTranscriptSampler.run_pure]
    exact ⟨fun _ h => by contradiction,Or.inl trivial⟩
  | some half =>
    have skip : NativeGoldPbsRadixLoop.advance ⟨ntt.parent,ntt.memory,[]⟩ half (childRun call ntt half w).1 = none ∧
        lookupLog (half.context input.runtime ntt.parent) call.single call.batch w (childRun call ntt half w).1 = [] := by
      cases result : (childRun call ntt half w).1 <;> try exact ⟨rfl,rfl⟩
      exact (absent half prepared _ _ result).elim
    have same : tail = (.stopped ⟨ntt.parent,ntt.memory,[]⟩ half (childRun call ntt half w).1,(childRun call ntt half w).2) := by
      simp only [tail,ConstructedGoldClassicalRadixEntry.tailProgram,NativeGoldPbsRadixLoop.loop,
        show prepare (ConstructedGoldClassicalRadixEntry.loopInput (radixCtx call)) 0 = some half from prepared,
        OracleProgram.run_bind,ObservationReplay.run_bind]
      have adv := skip.1
      unfold childRun at adv
      rw [adv]
      simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    rw [same]
    exact ⟨fun _ h => by contradiction,Or.inr ⟨half,rfl,rfl,skip.2⟩⟩

private theorem stopped_verifier {M : Type} (call : Context M) (mem : M) (w : World) (prior shape ntt)
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    : let tail := (run (ConstructedGoldClassicalRadixEntry.tailProgram (radixCtx call) ntt) w).run
      (∀ finished, tail.1 ≠ .done finished) →
      (run (ConstructedGoldClassicalStandardEntry.program call mem) w).run =
      (.prior (.prior (.prior (.verification prior shape ntt tail.1))),(nttRun call mem w).2++tail.2) := by
  intro tail halt
  dsimp only [tail] at halt ⊢
  simp only [ConstructedGoldClassicalStandardEntry.program,ConstructedGoldClassicalKeySwitchEntry.program,
    ConstructedGoldClassicalMonomialEntry.program,ConstructedGoldClassicalAccumulatorEntry.program,
    ConstructedGoldClassicalRadixEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
  unfold nttRun at entered
  rw [entered]
  simp only [ConstructedGoldClassicalRadixEntry.afterNtt,OracleProgram.run_bind,ObservationReplay.run_bind,
    run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  cases result : (run (ConstructedGoldClassicalRadixEntry.tailProgram (radixCtx call) ntt) w).run.1 with
  | done final => exact (halt _ result).elim
  | unavailable | stopped =>
    simp only [ConstructedGoldClassicalAccumulatorEntry.afterRadix,ConstructedGoldClassicalMonomialEntry.afterAccumulator,
      ConstructedGoldClassicalKeySwitchEntry.afterMonomial,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    rfl

private theorem loaded_packet {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (call : Context M) (mem : M)
    (loaded : ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem)) :
    ∃ (p : Packet Unit) (roots : Roots), requestCodec.encode p = bytes ∧
      call.bundle = ctx.bundle ∧ (expectedSetup call).inner = publicSetup roots ∧
      roots.id = sha512 w (profileInput ctx.bundle) ∧ call.id = roots.id ∧
      call.proof = p.proof ∧ call.statement = p.statement ∧ call.single = ctx.single ∧ call.batch = ctx.batch := by
  cases parsed : NativeExactCodec.read requestCodec bytes with
  | none =>
    simp only [setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
      run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,deploy,decode,parsed,Option.map_none] at loaded
    contradiction
  | some p =>
    simp only [setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
      run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,deploy,decode,parsed,Option.map_some] at loaded
    cases loaded
    exact ⟨p,_,(NativeExactCodec.read_iff _ _ _).mp parsed,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem ntt_history {M : Type} (call : Context M) (mem : M) (w : World) (prior shape ntt)
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt)) :
    call.proof.profileId = call.id ∧ call.proof.protocolVersion = 12 ∧
      (run (ConstructedGoldClassicalNttEntry.tailProgram (radixCtx call).ntt prior shape) w).run.2 ⊆ (nttRun call mem w).2 := by
  let ctx := (radixCtx call).ntt
  have origin := ConstructedGoldClassicalNttEntry.program_origin ctx mem w prior shape (.done ntt) entered
  have start := ConstructedGoldClassicalPbsEntry.program_origin ctx.bundle ctx.id ctx.lutStep ctx.repetitions ctx.binary ctx.switching
    ctx.statement ctx.proof ctx.runtime ctx.single mem w prior.profile _ origin.1
  have outer := NativeGoldClassicalPbsEntry.program_origin prior.profile (NativeGoldPbsParameters.retained ctx.bundle)
    (ConstructedGoldClassicalPbsEntry.expected ctx.id ctx.lutStep ctx.repetitions ctx.binary ctx.switching)
    ctx.statement ctx.proof ctx.runtime ctx.single mem w prior.parent prior.inputs _ start.2
  refine ⟨outer.2.2.1.trans outer.2.1.symm,outer.2.2.2.2.1,?_⟩
  have hand : ConstructedGoldClassicalNttEntry.handoff (run (ConstructedGoldClassicalNttEntry.prefixProgram ctx mem) w).run.1 =
      some prior := by rw [origin.1]; rfl
  change _ ⊆ (run (ConstructedGoldClassicalNttEntry.program ctx mem) w).run.2
  simp only [ConstructedGoldClassicalNttEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind,
    ConstructedGoldClassicalNttEntry.afterPrefix,hand,origin.2.1,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact List.subset_append_right ..

private theorem packet_total (b n v h u : ℕ) (floor : 139264 ≤ b)
    (first : n ≤ 10*b+8188 ∧ v ≤ volume b 544+(340000*(3*b+1569753)+5*b))
    (second : h ≤ 5*b+585 ∧ u ≤ 180000*(4*b+1695882)+5*b) :
    n+h ≤ 16*(1+b) ∧ v+u ≤ 112000000*(1+b) := by
  unfold volume at first
  constructor <;> omega

set_option maxHeartbeats 1500000 in
/-- Every submitted packet that returns before its first comparison lookup
rejects. Price all of its prior verifier reads on the same oracle history. -/
theorem wire_before_first_lookup_allowance {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (stopped : ¬reachesFirstLookup ctx key initial w bytes) (safe : ¬Slow (wireLog ctx key initial w bytes) w) :
    let result := (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run
    result.1 = false ∧ result.2.length ≤ 16*(1+bytes.length) ∧ observationWork result.2 ≤ 112000000*(1+bytes.length) := by
  by_cases reached : reachesRadix ctx key initial w bytes
  case neg =>
    obtain ⟨verdict,count,volume⟩ := wire_before_radix_meter ctx key initial w bytes quota single batch reached safe
    exact ⟨verdict,count.trans (Nat.mul_le_mul_right _ (by decide : 12 ≤ 16)),volume⟩
  obtain ⟨call,mem,loaded,passed⟩ := reached
  have completed : ∃ prior shape ntt, (nttRun call mem w).1 = .verification prior shape (.done ntt) := by
    cases out : (nttRun call mem w).1 <;> simp only [out,passedNtt] at passed <;> try contradiction
    case verification prior shape status =>
      cases status <;> try contradiction
      exact ⟨_,_,_,rfl⟩
  obtain ⟨prior,shape,ntt,entered⟩ := completed
  obtain ⟨p,roots,same,bundle,trusted,id,callId,proof,stmt,one,many⟩ := loaded_packet ctx key initial w bytes call mem loaded
  let input := ConstructedGoldClassicalRadixEntry.loopInput (radixCtx call)
  let tail := (run (ConstructedGoldClassicalRadixEntry.tailProgram (radixCtx call) ntt) w).run
  have halt := first_stopped call ntt w (fun half prepared reach out ran =>
    stopped ⟨call,mem,prior,shape,ntt,half,reach,out,loaded,entered,prepared,ran⟩)
  have returned := stopped_verifier call mem w prior shape ntt entered halt.1
  intro result
  have verdict : result.1 = false ∧ result.2 = (nttRun call mem w).2++tail.2 := by
    dsimp only [result]
    simp only [verifyProgram,loaded,OracleProgram.run_bind,ObservationReplay.run_bind,returned,
      run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact ⟨by simp [returned],rfl⟩
  change ¬Slow result.2 w at safe
  rw [verdict.2] at safe
  have front := safe_of_subset safe (List.subset_append_left ..)
  have back := safe_of_subset safe (List.subset_append_right ..)
  have head := ntt_history call mem w prior shape ntt entered
  have rootAt : roots.id = sha512 w (profileInput call.bundle) := by rw [id,bundle]
  rw [←bundle] at quota
  rw [←one] at single
  rw [←many] at batch
  have paid := ntt_run_cost call mem w p roots trusted stmt proof callId rootAt
    ((head.1.trans callId).trans rootAt) head.2.1 quota single batch front
  have minimum := ConstructedGoldPbsExternalNttLoopCost.handoff_request_minimum (radixCtx call).ntt p mem w prior shape ntt proof entered
  have later : tail.2.length ≤ 5*(requestCodec.encode p).length+585 ∧
      observationWork tail.2 ≤ 180000*(4*(requestCodec.encode p).length+1695882)+5*(requestCodec.encode p).length := by
    rcases halt.2 with empty | ⟨half,prepared,logs,absent⟩
    · change tail.2 = [] at empty
      rw [empty]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    · have cut := (first_radix_handoff (radixCtx call) roots p mem w prior shape ntt half trusted callId stmt proof entered prepared
        quota single batch (safe_of_subset front head.2.2)).1
      obtain ⟨pre,split,price⟩ := cut
      change (childRun call ntt half w).2 = pre++lookupLog (half.context input.runtime ntt.parent) call.single call.batch w (childRun call ntt half w).1 at split
      rw [absent,List.append_nil] at split
      change tail.2 = (childRun call ntt half w).2 at logs
      have eq := logs.trans split
      rw [eq] at back ⊢
      exact price back
  rw [same] at paid later minimum
  refine ⟨verdict.1,?_⟩
  rw [verdict.2,List.length_append,join]
  exact packet_total _ _ _ _ _ minimum paid later

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
