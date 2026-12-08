module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupScalarCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixLookupCost
import all FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames
import all FormalProof4FHE.HasteBoots.NativeFinalReconstructionBudget
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
open NativeSharedLookupParent (Oracle models)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (run)
open ConstructedGoldPbsExternalVerifier (observationWork)
noncomputable section

theorem terminal_bytes_bounded {S B : Type} (registry : List NativeLookupBindGeometry.Parameters)
    (jobs : List NativeSharedLookupStatement.Request) (geom : NativeSharedLookupPreflight.Output)
    (p : NativeSharedLookupProofData.Proof S B)
    (shape : NativeSharedLookupProofShape.Accepted registry jobs geom p.helperOpenings.val.length p.values)
    (n k : ℕ) (sources : registry.length ≤ n) (helpers : geom.repetitions.val ≤ k) (width : geom.geometry.2.val ≤ 4) :
    (NativeSharedLookupProofData.terminal p).length ≤ 18+45*n+28*k := by
  have count := shape.sources
  change (p.sources.val.map Subtype.val).length = registry.length at count
  rw [List.length_map] at count
  have table := NativeLookupCheckedMessageBounds.table_length p.sources 4
    (fun row h => (shape.width row.val (List.mem_map_of_mem h)).le.trans width)
  have n : p.helpers.val.length = geom.repetitions.val := shape.helpers
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeFieldWire.goldExtension p.helpers.val 28
    (fun v _ => CheckedScalarStatementSize.gold_length v)
  have header := NativeUsizeMessage.encode_length (⟨_,p.helpers.property⟩ : NativeUsizeMessage.Usize)
  rw [NativeSharedLookupProofData.terminal_encode]
  simp only [List.length_append]
  omega

/-- A successful registration fixes both transcripts used at child close,
including the original parent binding and the exact submitted terminal values. -/
theorem comparison_close_frames {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : ClassicalGoldRoleBundle.Bundle)
    (roles : Sources b ctx.input) (bits : ctx.input.config.bits.val = 8) (one : ctx.input.config.repetitions.val = 1)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out)
    (f g : ℕ) (prepared : NativeSharedLookupExecution.Preparation) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    (run (NativeRegisteredLookup.begin NativeGoldBlockCode.description.row l.registry l.helper l.parent
      l.requests l.proof f g) w).run.1.1 = some prepared →
    prepared.2.1.parent.input.length ≤ l.parent.input.length+132457 ∧
      prepared.2.1.binding.label = NativeSharedLookupChild.childLabel ∧
      (NativeSharedLookupProofData.terminal l.proof).length ≤ 1007 ∧ l.proof.roots.val.length ≤ 8 := by
  intro l success
  let row := NativeGoldBlockCode.description.row
  let reg := l.registry.val.map Oracle.geometry
  let jobs := List.ofFn (models l.requests)
  let pre := (run (NativeRegisteredLookup.prepare row l.registry l.helper l.parent l.requests) w).run
  obtain ⟨_,geom,_,selected⟩ := NativeRegisteredLookup.begin_metadata _ _ _ _ _ _ _ _ _ _ success
  simp only [NativeRegisteredLookup.begin,OracleProgram.run_bind,ObservationReplay.run_bind,selected,
    run,CanonicalTranscriptSampler.run_pure] at success
  obtain ⟨⟨state,ready⟩,started,rfl⟩ := Option.map_eq_some_iff.mp success
  obtain ⟨original,shape,_,_⟩ := NativeSharedLookupChild.launch_spec _ _ _ _ _ _ _ _ pre.1.1 w state ready started
  have counts := comparison_counts ctx b roles single batch mem w reached out ran
  have origin := NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ran
  have formed := origin.2.2.2.2.1
  have size : jobs.length ≤ 8 := by simp only [jobs,List.length_ofFn]; exact counts.1
  have radial : NativeGoldPbsDigits.radix ctx.input.config.bits = 256 := by unfold NativeGoldPbsDigits.radix; rw [bits]; decide
  have short (j) (h : j ∈ jobs) : j.table.length ≤ 512 := by
    change j ∈ List.ofFn (models reached.requests) at h
    rw [NativeSharedLookupParent.models_list] at h
    obtain ⟨request,member,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,table,_⟩ := NativeFinalReconstructionBudget.gold_radix_lookup_request_origin _ _ formed request member
    change (request.config.table.val.map Subtype.val).length ≤ 512
    rw [List.length_map,table,NativeGoldRadixConstruction.tableRows_length,radial]
  have prep := (NativeRegisteredLookup.prepare_origin _ _ _ _ _ _ _ _ selected).2.2
  have numeric := NativeSharedLookupParent.preflight_numeric _ _ _ _ _ _ _ prep
  have reps := (NativeSharedLookupPreflight.preflight_spec _ _ _ _ numeric).repetitions
  obtain ⟨digits,_,len,paired⟩ := NativeGoldRadixConstruction.requests_spec _ _ formed
  have total := NativeGoldRadixChildFrames.sum_repetitions _ _ paired
  rw [List.length_range,←len,one,Nat.mul_one] at total
  change geom.repetitions.val = ((reached.requests.val.map NativeLookupRequestWire.Request.toModel).map _).sum at reps
  simp only [List.map_map] at reps
  change geom.repetitions.val = (reached.requests.val.map (fun j => j.config.repetitions.val)).sum at reps
  have eight := reps.le.trans (total.le.trans counts.1)
  have bound := (checked_multiplicity_bytes reg jobs geom l.proof shape size short pre.1.1).2
  have growth := comparison_prepare_growth ctx b roles bits single batch mem w reached out ran
  change pre.1.1.input.length ≤ l.parent.input.length+57433 at growth
  have fork := (NativeFinalReconstructionBudget.gold_lookup_child_start_input_work_budget pre.1.1 l.proof.multiplicities w
    (l.parent.input.length+131433) (by omega)).2.1
  rw [NativeSharedLookupChild.run_start] at fork
  obtain ⟨first,head,_,width,_⟩ := NativeSharedLookupPreflight.registry_geometry _ _ _ _ numeric
  have member := List.mem_of_mem_head? (show first ∈ reg.head? by rw [show reg.head? = some first from head]; rfl)
  obtain ⟨s,atS,rfl⟩ := List.mem_map.mp member
  have assembly := NativeGoldRadixConstruction.assemble_spec _ _ _ _ origin.2.1
  change s ∈ reached.assembly.registry.val at atS
  rw [assembly.2.2.2.1,assembly.2.1] at atS
  have sourceWidth : s.parameters.width.val ≤ 4 := by
    rcases List.mem_append.mp atS with digit | borrow
    · rw [roles.digit _ digit]; exact ClassicalGoldParameterBounds.stage_width _ _
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp borrow
      change ctx.input.borrow.width.val ≤ 4
      rw [roles.borrow]; exact ClassicalGoldParameterBounds.stage_width _ _
  refine ⟨?_,?_,terminal_bytes_bounded reg jobs geom _ shape 17 8 ?_ eight (width ▸ sourceWidth),shape.roots.le.trans eight⟩
  · change state.parent.input.length ≤ _
    rw [original]; exact fork
  · change state.binding.label = _
    rw [original]; rfl
  · simp only [reg,List.length_map]; exact counts.2

private theorem linked_parent_length {S B : Type} {count dimension : ℕ}
    (requests : Fin count → NativeSharedLookupStatement.Request) (reg : List NativeLookupBindGeometry.Parameters)
    (width : ℕ) (state : NativeSharedLookupChild.State) (ready : NativeSharedLookupPrelude.Ready dimension)
    (proof : NativeSharedLookupProofData.Proof S B) (w : World) (result : NativeSharedLookupBody.Bound)
    (contract : NativeSharedLookupBody.BoundContract requests reg width state ready proof w result) :
    result.parent.input.length = state.parent.input.length + (17+state.binding.label.length+64) := by
  let child := NativeSharedLookupChild.bindTerminal result.machine.state.transcript proof
  let finished := TypedTranscriptChild.finishExecute w (some state.parent) ⟨some child,some state.binding⟩
  have output := contract.finished
  change (run (TypedTranscriptChild.finish (some state.parent) ⟨some child,some state.binding⟩) w).run.1 = _ at output
  rw [TypedTranscriptChild.run_finish] at output
  have accepted : finished.1.outcome = .ok () := congrArg TypedTranscriptChild.FinishResult.outcome output
  obtain ⟨hp,hc,ck⟩ := (TypedTranscriptChild.finish_accepts_iff w state.parent child state.binding).mp accepted
  rw [TypedTranscriptChild.finish_success w state.parent child state.binding hp hc ck] at output
  have same := congrArg TypedTranscriptChild.FinishResult.parent output
  have eq := Option.some.inj same
  rw [←eq]
  change (NativeTranscript.absorb state.parent 7 state.binding.label
    (NativeTranscript.challengeBytes w child (NativeTranscript.utf8 "classical child finish") 64).run.1.1).input.length = _
  rw [NativeBabyBearLookupLogBudget.absorb_input_length,NativeTranscript.challenge_length]

/-- Price the scalar verifier and child close together for all outcomes. A
successful close appends just the 64-byte fingerprint frame to the parent. -/
theorem registered_body_cost {B : Type} (l : NativeGoldHelperVerification.Context B)
    (t key parentExtra terminalBytes : ℕ) (prepared : NativeSharedLookupExecution.Preparation) (w : World)
    (frames : prepared.2.1.parent.input.length ≤ l.parent.input.length+parentExtra ∧
      prepared.2.1.binding.label = NativeSharedLookupChild.childLabel ∧ (NativeSharedLookupProofData.terminal l.proof).length ≤ terminalBytes)
    (pricing : let ready := prepared.2.2
      let scalar := (run (NativeScalarBatchVerifier.verifyPrefix t ready.equality.transcript ready.statement l.proof.algebra) w).run
      scalar.2.length ≤ 3*t ∧ observationWork scalar.2 ≤ 3*t*(key+1) ∧ scalar.1.state.transcript.input.length ≤ key) :
    let body := (run (NativeSharedLookupExecution.continueBody l.registry l.requests l.proof t prepared) w).run
    (body.2.length ≤ 3*t+4 ∧ observationWork body.2 ≤ 3*t*(key+2)+2*l.parent.input.length+2*key+(2*parentExtra+2*terminalBytes+372)) ∧
      ∀ result, body.1 = .bound result → result.parent.input.length = prepared.2.1.parent.input.length+116 ∧
        result.parent.input.length ≤ l.parent.input.length+(parentExtra+116) := by
  intro body
  let ready := prepared.2.2
  let state := prepared.2.1
  let scalar := (run (NativeScalarBatchVerifier.verifyPrefix t ready.equality.transcript ready.statement l.proof.algebra) w).run
  change scalar.2.length ≤ _ ∧ observationWork scalar.2 ≤ _ ∧ scalar.1.state.transcript.input.length ≤ _ at pricing
  have scalarInput : ClosedByteMachineRootBudget.inputWork scalar.2 ≤ 3*t*(key+1) := (Nat.le_add_left _ _).trans pricing.2.1
  let closeBytes := 2*l.parent.input.length+2*key+(2*parentExtra+2*terminalBytes+368)
  have meter := NativeFinalReconstructionBudget.gold_lookup_body_input_budget (models l.requests) (l.registry.val.map Oracle.geometry)
    prepared.1.geometry.2.val state ready l.proof t w (3*t) (3*t*(key+1)) closeBytes ⟨pricing.1,scalarInput⟩
    (fun machine _ _ _ atMachine _ _ _ => by
      have finalSize := pricing.2.2
      change scalar.1 = machine at atMachine
      rw [atMachine] at finalSize
      have terminal : (NativeSharedLookupChild.bindTerminal machine.state.transcript l.proof).input.length ≤ key+(terminalBytes+46) := by
        unfold NativeSharedLookupChild.bindTerminal NativeTranscript.appendBytes
        rw [NativeBabyBearLookupLogBudget.absorb_input_length]
        have label : NativeSharedLookupChild.terminalLabel.length = 29 := by decide +kernel
        omega
      have finish := NativeFinalReconstructionBudget.gold_lookup_finish_input_work_budget state l.proof machine w
        (l.parent.input.length+parentExtra) (key+(terminalBytes+46)) frames.1 terminal
      refine ⟨finish.1,finish.2.trans ?_⟩
      unfold NativeBabyBearLookupLogBudget.finishCap closeBytes
      rw [show (NativeTranscript.utf8 "parent checkpoint").length = 17 by decide +kernel,
        show (NativeTranscript.utf8 "classical child finish").length = 22 by decide +kernel]
      omega)
  change body.2.length ≤ 3*t+4 ∧ ClosedByteMachineRootBudget.inputWork body.2 ≤ 3*t*(key+1)+closeBytes at meter
  refine ⟨⟨meter.1,(Nat.add_le_add meter.1 meter.2).trans ?_⟩,?_⟩
  · dsimp only [closeBytes]
    rw [show 3*t*(key+2) = 3*t*(key+1)+3*t by ring]
    omega
  · intro result returned
    have contract := (NativeSharedLookupBody.body_bound (models l.requests) (l.registry.val.map Oracle.geometry)
      prepared.1.geometry.2.val state ready l.proof t w result returned).2
    have length := linked_parent_length _ _ _ _ _ _ _ _ contract
    rw [frames.2.1,show NativeSharedLookupChild.childLabel.length = 35 by decide +kernel] at length
    have bound : state.parent.input.length ≤ l.parent.input.length+parentExtra := frames.1
    exact ⟨length,by omega⟩

theorem comparison_body_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : ClassicalGoldRoleBundle.Bundle)
    (roles : Sources b ctx.input) (bits : ctx.input.config.bits.val = 8) (one : ctx.input.config.repetitions.val = 1)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out)
    (f g t : ℕ) (prepared : NativeSharedLookupExecution.Preparation) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    (run (NativeRegisteredLookup.begin NativeGoldBlockCode.description.row l.registry l.helper l.parent
      l.requests l.proof f g) w).run.1.1 = some prepared →
    let body := (run (NativeSharedLookupExecution.continueBody l.registry l.requests l.proof t prepared) w).run
    let key := 4096+1470*f+760*g+4096*t
    (body.2.length ≤ 3*t+4 ∧ observationWork body.2 ≤ 3*t*(key+2)+2*l.parent.input.length+2*key+267300) ∧
      ∀ result, body.1 = .bound result → result.parent.input.length = prepared.2.1.parent.input.length+116 ∧
        result.parent.input.length ≤ l.parent.input.length+132573 := by
  intro l success body key
  let ready := prepared.2.2
  let state := prepared.2.1
  let scalar := (run (NativeScalarBatchVerifier.verifyPrefix t ready.equality.transcript ready.statement l.proof.algebra) w).run
  have frames := comparison_close_frames ctx b roles bits one single batch mem w reached out ran f g prepared success
  change state.parent.input.length ≤ l.parent.input.length+132457 ∧
    state.binding.label = NativeSharedLookupChild.childLabel ∧ (NativeSharedLookupProofData.terminal l.proof).length ≤ 1007 ∧ l.proof.roots.val.length ≤ 8 at frames
  have pricing := (comparison_scalar_cost ctx b roles one single batch mem w reached out ran f g t prepared success).2.2
  change scalar.2.length ≤ 3*t ∧ observationWork scalar.2 ≤ 3*t*(key+1) ∧ scalar.1.state.transcript.input.length ≤ key at pricing
  exact registered_body_cost l t key 132457 1007 prepared w ⟨frames.1,frames.2.1,frames.2.2.1⟩ pricing

/-- From registered lookup entry through the child close, all failures,
suspensions and successes obey the same budget on each oracle history. -/
theorem comparison_protocol_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : ClassicalGoldRoleBundle.Bundle)
    (roles : Sources b ctx.input) (bits : ctx.input.config.bits.val = 8) (one : ctx.input.config.repetitions.val = 1)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out) (f g t : ℕ) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    let result := (run (NativeRegisteredLookup.protocol NativeGoldBlockCode.description.row l.registry l.helper l.parent
      l.requests l.proof f g t) w).run
    let ticks := 4*f+3*g
    let child := 4096+1470*f+760*g
    let key := child+4096*t
    (result.2.length ≤ 60+ticks+3*t ∧ observationWork result.2 ≤
      6*l.parent.input.length+826368+ticks*child+3*t*(key+2)+2*key) ∧
      ∀ bound, result.1.1 = some (.bound bound) → bound.parent.input.length ≤ l.parent.input.length+132573 := by
  intro l result ticks child key
  let entry := (run (NativeRegisteredLookup.begin NativeGoldBlockCode.description.row l.registry l.helper l.parent
    l.requests l.proof f g) w).run
  have pre := comparison_begin_cost ctx b roles bits one single batch mem w reached out ran f g
  change entry.2.length ≤ 56+ticks ∧ observationWork entry.2 ≤ 4*l.parent.input.length+559068+ticks*child at pre
  dsimp only [result,NativeRegisteredLookup.protocol]
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  cases selected : entry.1.1 with
  | none =>
    change _ = none at selected
    simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil,reduceCtorEq,IsEmpty.forall_iff]
    change (entry.2.length ≤ _ ∧ observationWork entry.2 ≤ _) ∧ _
    exact ⟨⟨by omega,by omega⟩,by simp⟩
  | some ready =>
    let body := (run (NativeSharedLookupExecution.continueBody l.registry l.requests l.proof t ready) w).run
    have tail := comparison_body_cost ctx b roles bits one single batch mem w reached out ran f g t ready selected
    change (body.2.length ≤ 3*t+4 ∧ observationWork body.2 ≤ 3*t*(key+2)+2*l.parent.input.length+2*key+267300) ∧ _ at tail
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    change ((entry.2++body.2).length ≤ _ ∧ observationWork (entry.2++body.2) ≤ _) ∧ _
    rw [List.length_append,ConstructedGoldPbsExternalRadixCost.join]
    refine ⟨⟨by omega,by omega⟩,?_⟩
    intro bound success
    exact (tail.2 bound (Option.some.inj success)).2

/-- On a successful child close, additional lookup, equality, and scalar
ticks preserve the returned parent, registry metadata and every observation. -/
theorem closed_protocol_extra {C S B : Type} (row : NativeBrakedownContext.RowDescription C)
    (registry : NativePrefixCodec.Vector (Oracle C)) (helper : NativeBrakedownContext.Parameters C)
    (parent : Transcript) (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (proof : NativeSharedLookupProofData.Proof S B) (f g t df dg dt : ℕ) (w : World)
    (result : NativeSharedLookupBody.Bound) :
    let check := fun x y z => (run (NativeRegisteredLookup.protocol row registry helper parent requests proof x y z) w).run
    (check f g t).1.1 = some (.bound result) → check (f+df) (g+dg) (t+dt) = check f g t := by
  intro check success
  let begin := fun x y => (run (NativeRegisteredLookup.begin row registry helper parent requests proof x y) w).run
  cases start : (begin f g).1.1 with
  | none =>
    dsimp only [begin] at start
    simp only [check,NativeRegisteredLookup.protocol,OracleProgram.run_bind,ObservationReplay.run_bind,start,
      run,CanonicalTranscriptSampler.run_pure] at success
    contradiction
  | some ready =>
    have same := completed_registration_extra row registry helper parent requests proof f g df dg w ready start
    dsimp only [begin] at start
    simp only [check,NativeRegisteredLookup.protocol,OracleProgram.run_bind,ObservationReplay.run_bind,same,start,
      run,CanonicalTranscriptSampler.run_pure,List.append_nil] at success ⊢
    have completed := (NativeSharedLookupBody.body_bound (models requests) (registry.val.map Oracle.geometry)
      ready.1.geometry.2.val ready.2.1 ready.2.2 proof t w result (Option.some.inj success))
    have terminal := completed.2.scalar
    rw [completed.1] at terminal
    have stable := scalar_terminal_extra ready.2.2.statement proof.algebra ready.2.2.equality.transcript t dt w
      (.inl ⟨result.claims,by simpa only [NativeScalarBatchVerifier.verifyPrefix,NativeScalarBatchVerifier.run_steps] using terminal⟩)
    simp only [NativeSharedLookupExecution.continueBody,NativeSharedLookupBody.body,
      OracleProgram.run_bind,ObservationReplay.run_bind,stable]

open ConstructedGoldClassicalRadixEntry (Context loopInput)
open NativeGoldPbsRadixLoop (Call prepare)
open ConstructedGoldPbsExternalSetup (Packet Roots publicSetup)
open ConstructedGoldPbsExternalPacketCodec (requestCodec)
open ConstructedGoldPbsExternalRetryRisk (Slow)

/-- Packet-denominated charge through the first comparison child close. -/
theorem first_closed_lookup_packet_cost {M : Type} (ctx : Context M) (roots : Roots) (p : Packet Unit)
    (mem : M) (w : World) (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (shape : NativeGoldNttRelationWire.Shape) (ntt : NativeGoldPbsNttLoop.Progress M) (call : Call)
    (setup : (ConstructedGoldClassicalPbsEntry.expected ctx.ntt.id ctx.ntt.lutStep ctx.ntt.repetitions
      ctx.ntt.binary ctx.ntt.switching).inner = publicSetup roots)
    (id : ctx.ntt.id = roots.id) (statement : ctx.ntt.statement = p.statement) (payload : ctx.ntt.proof = p.proof)
    (entered : (run (ConstructedGoldClassicalNttEntry.program ctx.ntt mem) w).run.1 = .verification prior shape (.done ntt))
    (prepared : prepare (loopInput ctx) 0 = some call)
    (profile : (ClassicalGoldRoleBundle.parameters ctx.ntt.bundle .coefficients).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.ntt.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.ntt.batch p ws m) v).run.2 = [])
    (safeNtt : ¬Slow (run (ConstructedGoldClassicalNttEntry.tailProgram ctx.ntt prior shape) w).run.2 w)
    (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program (call.context (loopInput ctx).runtime ntt.parent)
      ctx.ntt.single ctx.ntt.batch ntt.memory) w).run.1 = .lookup reached out)
    (f g t : ℕ) (hf : f ≤ 1024) (hg : g ≤ 8192) (ht : t ≤ 512) :
    let b := (requestCodec.encode p).length
    let l := NativeGoldRadixProgram.lookupContext (call.context (loopInput ctx).runtime ntt.parent) reached
    let check := fun x y z => (run (NativeRegisteredLookup.protocol NativeGoldBlockCode.description.row l.registry
      l.helper l.parent l.requests l.proof x y z) w).run
    let charge := fun x y z => (check x y z).2.length ≤ 1+b ∧ observationWork (check x y z).2 ≤ 1710000*(1+b)
    charge f g t ∧ ∀ result, (check f g t).1.1 = some (.bound result) →
      result.parent.input.length ≤ 4*b+1827972 ∧ ∀ df dg dt, charge (f+df) (g+dg) (t+dt) := by
  intro b l check charge
  let child := call.context (loopInput ctx).runtime ntt.parent
  have minimum := ConstructedGoldPbsExternalNttLoopCost.handoff_request_minimum ctx.ntt p mem w prior shape ntt payload entered
  change 139264 ≤ b at minimum
  have start := (first_radix_handoff ctx roots p mem w prior shape ntt call setup id statement payload entered
    prepared profile single batch safeNtt).2 reached out ran
  change l.parent.input.length ≤ 4*b+1695399 at start
  have fixed : (loopInput ctx).setup.config = ConstructedGoldPbsHadamardEntry.config 1 1 :=
    congrArg NativeGoldPbsSetupWire.Setup.config setup
  have roles := prepared_sources ctx 0 call fixed prepared
  obtain ⟨_,_,_,_,_,_,_,_,_,_,callEq⟩ := NativeGoldPbsRadixLoop.prepare_spec _ _ _ prepared
  have params : child.input.config.bits.val = 8 ∧ child.input.config.repetitions.val = 1 := by
    dsimp only [child,NativeGoldPbsRadixLoop.Call.context]; rw [callEq]; simp only [fixed]; exact ⟨rfl,rfl⟩
  have cost := comparison_protocol_cost child ctx.ntt.bundle roles params.1 params.2 ctx.ntt.single ctx.ntt.batch
    ntt.memory w reached out ran f g t
  let init := 4096+1470*f+760*g
  let key := init+4096*t
  change ((check f g t).2.length ≤ 60+(4*f+3*g)+3*t ∧ observationWork (check f g t).2 ≤
    6*l.parent.input.length+826368+(4*f+3*g)*init+3*t*(key+2)+2*key) ∧ _ at cost
  have ci : init ≤ 7735296 := by dsimp only [init]; omega
  have ck : key ≤ 9832448 := by dsimp only [key]; omega
  have first := Nat.mul_le_mul (show 4*f+3*g ≤ 28672 by omega) ci
  have later := Nat.mul_le_mul (show 3*t ≤ 1536 by omega) (show key+2 ≤ 9832450 by omega)
  have low : charge f g t := by dsimp only [charge]; exact ⟨by omega,by omega⟩
  refine ⟨low,?_⟩
  intro result closed
  have growth := cost.2 result closed
  change result.parent.input.length ≤ l.parent.input.length+132573 at growth
  refine ⟨by omega,?_⟩
  intro df dg dt
  have same := closed_protocol_extra _ _ _ _ _ _ f g t df dg dt w result closed
  change check (f+df) (g+dg) (t+dt) = check f g t at same
  simpa only [charge,same] using low

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
