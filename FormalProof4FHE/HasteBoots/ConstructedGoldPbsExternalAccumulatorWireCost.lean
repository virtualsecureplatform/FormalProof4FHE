module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorCost
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixPairRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardWireCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context original)
open ConstructedGoldPbsExternalSetup (Key Packet setup deploy)
open ConstructedGoldPbsExternalPacketCodec (requestCodec radixCodec decode)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalRadixCost (radixProgress radixBodyLogs shortRadixBodies radix_pair_packet_cost radix_pair_short_allowance)
open ConstructedGoldPbsExternalAccumulatorCost (accumulator_cost built_inputs lastProgress)
open InputIndexedOracle (Input World)
open OracleProgram (run)
noncomputable section

abbrev radixRun {M : Type} (call : Context M) (ntt : NativeGoldPbsNttLoop.Progress M) (w : World) :=
  (run (ConstructedGoldClassicalRadixEntry.tailProgram (radixCtx call) ntt) w).run
abbrev accumulatorRun {M : Type} (call : Context M) (prior shape ntt) (radix : NativeGoldPbsRadixLoop.Progress M) (w : World) :=
  (run (ConstructedGoldClassicalAccumulatorEntry.afterRadix (original call).monomial.accumulator
    (.verification prior shape ntt (.done radix))) w).run

/-- The front verifier can exceed its current charge if the accumulator completes, or if the original
lookup bodies escape their effective-fuel and measured allowances. -/
def accumulatorRemainder {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input) : Prop :=
  ∃ call mem prior shape ntt,
    ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
    (nttRun call mem w).1 = .verification prior shape (.done ntt) ∧
    let rc := radixCtx call
    let body := radixBodyLogs rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    (¬(shortRadixBodies rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
        (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length)))) ∨
      ∃ radix finished, (radixRun call ntt w).1 = .done radix ∧
        (accumulatorRun call prior shape ntt radix w).1 = ConstructedGoldClassicalMonomialEntry.Prefix.outcome finished

private theorem loaded_later {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (p : Packet Unit)
    (call : Context M) (mem : M)
    (loaded : ((run (setup ctx key (decode initial)) w).run.1).decode (requestCodec.encode p) = some (call,mem)) :
    call.accumulatorProof = p.accumulator ∧ call.monomialProof = p.monomial ∧ call.keySwitchProof = p.switching := by
  have parsed := (NativeExactCodec.read_iff requestCodec (requestCodec.encode p) p).mpr rfl
  simp only [setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
    run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,deploy,decode,parsed,Option.map_some] at loaded
  cases loaded
  exact ⟨rfl,rfl,rfl⟩

theorem radix_accumulator_bytes (p : Packet Unit) :
    (p.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (p.accumulator.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length ≤ (requestCodec.encode p).length := by
  simp only [requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,ConstructedGoldPbsExternalPacketCodec.headerCodec,
    NativeGoldAccumulatorWire.proofCodec,NativeGoldAccumulatorWire.proofEquiv,NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,
    NativePrefixCodec.vector,List.length_append]
  omega

theorem accumulator_program_run {M : Type} (call : Context M) (mem : M) (w : World) (prior shape ntt radix)
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix) :
    let tail := accumulatorRun call prior shape ntt radix w
    (run (ConstructedGoldClassicalAccumulatorEntry.program (original call).monomial.accumulator mem) w).run =
      (tail.1,(nttRun call mem w).2++(radixRun call ntt w).2++tail.2) := by
  intro tail
  have radixAt : (run (ConstructedGoldClassicalRadixEntry.program (radixCtx call) mem) w).run =
      (.verification prior shape ntt (.done radix),(nttRun call mem w).2++(radixRun call ntt w).2) := by
    dsimp only [nttRun] at entered
    simp only [ConstructedGoldClassicalRadixEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind,entered,
      ConstructedGoldClassicalRadixEntry.afterNtt,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    change (ConstructedGoldClassicalRadixEntry.Outcome.verification prior shape ntt (radixRun call ntt w).1,_) = _
    rw [passed]
    rfl
  simp only [ConstructedGoldClassicalAccumulatorEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
  change (_, (run (ConstructedGoldClassicalRadixEntry.program (radixCtx call) mem) w).run.2++_) = _
  rw [radixAt]

private theorem after_accumulator_stop {M : Type} (call : Context M) (mem : M) (w : World) (prior shape ntt radix)
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (stop : ∀ final, (accumulatorRun call prior shape ntt radix w).1 ≠ ConstructedGoldClassicalMonomialEntry.Prefix.outcome final) :
    let tail := accumulatorRun call prior shape ntt radix w
    (run (ConstructedGoldClassicalStandardEntry.program call mem) w).run =
      (.prior (.prior tail.1),(nttRun call mem w).2++(radixRun call ntt w).2++tail.2) := by
  intro tail
  have mono : ConstructedGoldClassicalMonomialEntry.afterAccumulator (original call).monomial tail.1 = .pure (.prior tail.1) := by
    cases eq : tail.1 <;> try rfl
    rename_i pre sh n rad built out
    cases out <;> try rfl
    rename_i work res
    cases res <;> try rfl
    exact (stop ⟨_,_,_,_,_,_,_⟩ eq).elim
  have accAt := accumulator_program_run call mem w prior shape ntt radix entered passed
  change (run (ConstructedGoldClassicalAccumulatorEntry.program (original call).monomial.accumulator mem) w).run =
    (tail.1,(nttRun call mem w).2++(radixRun call ntt w).2++tail.2) at accAt
  simp only [ConstructedGoldClassicalStandardEntry.program,ConstructedGoldClassicalKeySwitchEntry.program,
    ConstructedGoldClassicalMonomialEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind,accAt,mono,
    ConstructedGoldClassicalKeySwitchEntry.afterMonomial,run,CanonicalTranscriptSampler.run_pure,List.append_nil]

/-- Opening bytes and retained parent for an accumulator that actually follows the radix verifier,
including an unavailable construction. -/
theorem accumulator_tail_cost {M : Type} (call : Context M) (prior shape ntt radix) (w : World)
    (quota : (ClassicalGoldRoleBundle.parameters call.bundle .coefficients).queries.val = 544)
    (batch : ∀ p ws m v, (run (call.batch p ws m) v).run.2 = []) :
    let result := accumulatorRun call prior shape ntt radix w
    let B := (call.accumulatorProof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length
    let cap := radix.parent.input.length+B+644424
    (∀ final, result.1 = ConstructedGoldClassicalMonomialEntry.Prefix.outcome final → final.progress.parent.input.length ≤ cap) ∧
      (¬Slow result.2 w → result.2.length ≤ 5*B+409 ∧ observationWork result.2 ≤ 70000*(cap+81181)+5*B) := by
  intro result B cap
  let ac := (original call).monomial.accumulator
  dsimp only [result,accumulatorRun,ConstructedGoldClassicalAccumulatorEntry.afterRadix]
  cases builtAt : ConstructedGoldClassicalAccumulatorEntry.build ac prior with
  | none =>
    simp only [ac] at builtAt
    simp only [run,CanonicalTranscriptSampler.run_pure]
    exact ⟨fun _ eq => by contradiction,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  | some built =>
    let child := ConstructedGoldClassicalAccumulatorEntry.nativeContext ac built radix
    have price := accumulator_cost child call.bundle (built_inputs ac prior built radix builtAt) w call.batch batch quota radix.memory
    dsimp only [ac] at builtAt
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    refine ⟨?_,price.2⟩
    intro final eq
    obtain ⟨_,_,_,_,_,h⟩ := ConstructedGoldClassicalAccumulatorEntry.Outcome.verification.inj eq
    exact price.1 _ _ h

private theorem accumulator_price (b D B n v h u a z k j P : ℕ) (minimum : 139264 ≤ b) (bytes : D+B ≤ b)
    (front : n ≤ 10*b+8188 ∧ v ≤ volume b 544+(340000*(3*b+1569753)+5*b))
    (radix : h ≤ k+5*D+1904 ∧ u ≤ j+852200*(3*b+D+4500179+25291)+5*D)
    (body : k ≤ b/2 ∧ j ≤ 3420000*(1+b)) (parent : P ≤ 3*b+D+4500179)
    (acc : a ≤ 5*B+409 ∧ z ≤ 70000*(P+B+644424+81181)+5*B) :
    n+h+a ≤ 10*b+5*(D+B)+k+10501 ∧ n+h+a ≤ 16*(1+b) ∧ v+u+z ≤ 60000000*(1+b) := by
  unfold volume at front
  refine ⟨by omega,by omega,by omega⟩

/-- Work and parent length carried into monomial verification. The prefix includes every actual
observation since the external request began, even when a later verifier stage continues. -/
theorem accumulator_prefix_details {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (call : Context M) (mem : M) (prior shape ntt radix)
    (loaded : ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem))
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = []) :
    let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    let acc := accumulatorRun call prior shape ntt radix w
    let log := (nttRun call mem w).2++(radixRun call ntt w).2++acc.2
    let fields := (call.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (call.accumulatorProof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length
    (shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length))) →
    ¬Slow log w → 139264 ≤ bytes.length ∧ body.length ≤ bytes.length/2 ∧ log.length ≤ 10*bytes.length+5*fields+body.length+10501 ∧ log.length ≤ 16*(1+bytes.length) ∧
      observationWork log ≤ 60000000*(1+bytes.length) ∧ ∀ final, acc.1 = ConstructedGoldClassicalMonomialEntry.Prefix.outcome final →
        final.progress.parent.input.length ≤ 3*bytes.length+fields+5144603 := by
  intro body acc log fields cover safe
  let rc := radixCtx call
  let tail := radixRun call ntt w
  change ¬Slow ((nttRun call mem w).2++tail.2++acc.2) w at safe
  have left := safe_of_subset safe (List.subset_append_left ..)
  have front := safe_of_subset left (List.subset_append_left ..)
  have radSafe := safe_of_subset left (List.subset_append_right ..)
  have accSafe := safe_of_subset safe (List.subset_append_right ..)
  obtain ⟨p,roots,same,bundle,trusted,id,callId,proof,stmt,one,many⟩ := loaded_packet ctx key initial w bytes call mem loaded
  let b := (requestCodec.encode p).length
  let D := (p.proof.payload.decomposition.val.flatMap radixCodec.encode).length
  let B := (p.accumulator.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length
  have matchProof := (loaded_later ctx key initial w p call mem (same ▸ loaded)).1
  have head := ntt_history call mem w prior shape ntt entered
  have rootAt : roots.id = InputIndexedOracle.sha512 w (profileInput call.bundle) := by rw [id,bundle]
  rw [←bundle] at quota helperQuota
  rw [←one] at single
  rw [←many] at batch
  have paid := ntt_run_cost call mem w p roots trusted stmt proof callId rootAt ((head.1.trans callId).trans rootAt)
    head.2.1 quota single batch front
  have minimum := ConstructedGoldPbsExternalNttLoopCost.handoff_request_minimum rc.ntt p mem w prior shape ntt proof entered
  have nttSafe := safe_of_subset front head.2.2
  obtain ⟨_,parent,price⟩ := radix_pair_packet_cost rc roots p mem w prior shape ntt trusted callId stmt proof entered quota helperQuota single batch nttSafe
  change (radixProgress tail.1).parent.input.length ≤ 3*b+D+4500179 at parent
  change tail.1 = .done radix at passed
  rw [passed] at parent
  have pairPaid := price radSafe
  change tail.2.length ≤ body.length+5*D+1904 ∧ observationWork tail.2 ≤ observationWork body+852200*(3*b+D+4500179+25291)+5*D at pairPaid
  have bodyPaid : body.length ≤ b/2 ∧ observationWork body ≤ 3420000*(1+b) := by
    rcases cover with short | measured
    · exact radix_pair_short_allowance rc roots p mem w prior shape ntt trusted callId stmt proof entered quota helperQuota single batch nttSafe short
    · simpa only [b,same] using measured
  have accumulator := accumulator_tail_cost call prior shape ntt radix w quota batch
  have last := accumulator.2 accSafe
  rw [matchProof] at last
  change acc.2.length ≤ 5*B+409 ∧ observationWork acc.2 ≤ 70000*(radix.parent.input.length+B+644424+81181)+5*B at last
  have total := accumulator_price b D B _ _ _ _ _ _ _ _ radix.parent.input.length minimum (radix_accumulator_bytes p)
    paid pairPaid bodyPaid parent last
  have spelling : fields = D+B := by dsimp only [fields,D,B]; rw [proof,matchProof]
  have bound (final : ConstructedGoldClassicalMonomialEntry.Prefix M) (eq : acc.1 = final.outcome) :
      final.progress.parent.input.length ≤ 3*b+(D+B)+5144603 := by
    have size := accumulator.1 final eq
    rw [matchProof] at size
    change final.progress.parent.input.length ≤ radix.parent.input.length+B+644424 at size
    change radix.parent.input.length ≤ 3*b+D+4500179 at parent
    omega
  dsimp only [log]
  rw [List.length_append,List.length_append,join,join,spelling]
  simpa only [b,same] using And.intro minimum (And.intro bodyPaid.1 (And.intro total.1 (And.intro total.2.1 (And.intro total.2.2 bound))))

theorem accumulator_prefix_cost {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (call : Context M) (mem : M) (prior shape ntt radix)
    (loaded : ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem))
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = []) :
    let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    let acc := accumulatorRun call prior shape ntt radix w
    let log := (nttRun call mem w).2++(radixRun call ntt w).2++acc.2
    let fields := (call.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (call.accumulatorProof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length
    (shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length))) →
    ¬Slow log w → log.length ≤ 10*bytes.length+5*fields+body.length+10501 ∧ log.length ≤ 16*(1+bytes.length) ∧
      observationWork log ≤ 60000000*(1+bytes.length) ∧ ∀ final, acc.1 = ConstructedGoldClassicalMonomialEntry.Prefix.outcome final →
        final.progress.parent.input.length ≤ 3*bytes.length+fields+5144603 := by
  intro body acc log fields cover safe
  exact (accumulator_prefix_details ctx key initial w bytes call mem prior shape ntt radix loaded entered passed quota helperQuota
    single batch cover safe).2.2

/-- The front verifier rejects within its original byte allowance up to and including the
accumulator, with the actual lookup and field allowances on the joint adaptive history. -/
theorem wire_through_accumulator {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (covered : ¬accumulatorRemainder ctx key initial w bytes) (safe : ¬Slow (wireLog ctx key initial w bytes) w) :
    let result := (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run
    result.1 = false ∧ result.2.length ≤ 16*(1+bytes.length) ∧ observationWork result.2 ≤ 112000000*(1+bytes.length) := by
  by_cases seen : ∃ call mem prior shape ntt radix,
      ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
      (nttRun call mem w).1 = .verification prior shape (.done ntt) ∧ (radixRun call ntt w).1 = .done radix
  case neg =>
    apply wire_through_radix_pair ctx key initial w bytes quota helperQuota single batch _ safe
    rintro ⟨call,mem,prior,shape,ntt,loaded,entered,h⟩
    rcases h with ⟨radix,done⟩ | excess
    · exact seen ⟨call,mem,prior,shape,ntt,radix,loaded,entered,done⟩
    · exact covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl excess⟩
  obtain ⟨call,mem,prior,shape,ntt,radix,loaded,entered,passed⟩ := seen
  let rc := radixCtx call
  let tail := radixRun call ntt w
  let acc := accumulatorRun call prior shape ntt radix w
  let body := radixBodyLogs rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
  have cover : shortRadixBodies rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length)) := by
    by_contra h; exact covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl h⟩
  have returned := after_accumulator_stop call mem w prior shape ntt radix entered passed (fun final eq =>
    covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inr ⟨radix,final,passed,eq⟩⟩)
  intro result
  have verdict : result.1 = false ∧ result.2 = (nttRun call mem w).2++tail.2++acc.2 := by
    dsimp only [result]
    simp only [verifyProgram,loaded,OracleProgram.run_bind,ObservationReplay.run_bind,returned,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact ⟨by simp [returned],rfl⟩
  change ¬Slow result.2 w at safe
  rw [verdict.2] at safe
  obtain ⟨_,h,v,_⟩ := accumulator_prefix_cost ctx key initial w bytes call mem prior shape ntt radix loaded entered passed quota helperQuota
    single batch cover safe
  rw [verdict.2]
  exact ⟨verdict.1,h,v.trans (Nat.mul_le_mul_right _ (by decide : 60000000 ≤ 112000000))⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
