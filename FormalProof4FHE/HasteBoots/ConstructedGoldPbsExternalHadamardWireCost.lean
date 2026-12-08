module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHeaderCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPublicBudget
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context original)
open ConstructedGoldPbsExternalSetup (Key Packet Roots publicSetup setup deploy)
open ConstructedGoldPbsExternalPacketCodec (requestCodec decode)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open NativeTranscript (Observation Transcript)
open InputIndexedOracle (Input World sha512)
open OracleProgram (run)
noncomputable section

private theorem join (x y : List Observation) : observationWork (x++y) = observationWork x+observationWork y := by
  simp only [observationWork,List.length_append,ClosedByteMachineRootBudget.inputWork_append]; omega

private def volume (b q : ℕ) := 52897+3957*(46*b+23783)+324852*(47*b+23665+33*(6865+8*q))+5*b

/-- True exactly when the submitted bytes decode and the verifier passes
the Hadamard result to the first NTT child. -/
def reachesNtt {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input) : Prop :=
  ∃ call mem, ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
    (ConstructedGoldClassicalNttEntry.handoff (run (ConstructedGoldClassicalNttEntry.prefixProgram
      (original call).monomial.accumulator.radix.ntt mem) w).run.1).isSome

private theorem after_cost {M : Type} (ctx : Context M) (mem : M) (w : World) (p : Packet Unit) (roots : Roots)
    (trusted : (expectedSetup ctx).inner = publicSetup roots) (stmt : ctx.statement = p.statement) (proof : ctx.proof = p.proof)
    (version : ctx.proof.protocolVersion = 12)
    (quiet : ∀ q ws m v, (run (ctx.single q ws m) v).run.2 = []) :
    let b := (requestCodec.encode p).length
    let q := (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val
    let parent := NativeGoldProfileParent.parent (NativeGoldProfileConstruction.description ctx.bundle.specification) roots.id
    let log := (after ctx mem parent w).2
    ¬Slow log w → log.length ≤ 5*b+4514 ∧ observationWork log ≤ volume b q-4162 := by
  intro b q parent
  dsimp only
  let valid := (run (NativeGoldPbsValidation.validate (NativeGoldPbsParameters.retained ctx.bundle) (expectedSetup ctx).inner) w).run
  have budget := ConstructedGoldPbsValidationCost.validation_cost ctx.bundle (expectedSetup ctx).inner w
  change valid.2.length ≤ 22 ∧ observationWork valid.2 ≤ 11286 at budget
  have cheap : valid.2.length ≤ 5*b+4514 ∧ observationWork valid.2 ≤ volume b q-4162 := by
    unfold volume; constructor <;> omega
  simp only [after,NativeGoldClassicalPbsEntry.afterParent,ite_eq_right (not_not.mpr version),OracleProgram.run_bind,ObservationReplay.run_bind]
  cases passed : valid.1 with
  | false =>
    simp only [Bool.not_false,ite_true,run,CanonicalTranscriptSampler.run_pure,List.append_nil]; exact fun _ => cheap
  | true =>
    have dec : NativeGoldPbsValidation.decomposition (expectedSetup ctx).inner.config = some (2097152,8) := by
      rw [trusted]; exact calibrated_decomposition
    simp only [Bool.not_true,Bool.false_eq_true,ite_false,dec]
    cases pub : NativeGoldPbsPublicInputs.build (expectedSetup ctx).inner.config ctx.statement with
    | none => simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]; exact fun _ => cheap
    | some inputs =>
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      let execution := NativeGoldClassicalPbsEntry.execution ctx.runtime parent
      let entry := (run (NativeGoldPbsHadamardEntry.program (NativeGoldPbsParameters.retained ctx.bundle)
        (expectedSetup ctx).inner ctx.statement ctx.proof.payload execution ctx.single mem) w).run.2
      change ¬Slow (valid.2++entry) w → (valid.2++entry).length ≤ _ ∧ observationWork (valid.2++entry) ≤ _
      intro safe
      have localSafe := safe_of_subset safe (List.sublist_append_right valid.2 entry).subset
      have facts : entry.length ≤ 5*b+4492 ∧ observationWork entry ≤
          37449+3957*(46*b+23783)+324852*(47*b+23665+33*(6865+8*q))+5*b := by
        unfold entry at localSafe ⊢
        rw [trusted,stmt,proof] at localSafe ⊢
        exact ConstructedGoldPbsExternalZeroCost.hadamard_entry_cost ctx.bundle roots p w execution rfl ctx.single quiet mem localSafe
      rw [List.length_append,join]
      unfold volume
      constructor <;> omega

private theorem authenticated_prefix_cost {M : Type} (call : Context M) (initial : M) (w : World) (p : Packet Unit) (roots : Roots)
    (trusted : (expectedSetup call).inner = publicSetup roots) (stmt : call.statement = p.statement) (proof : call.proof = p.proof)
    (setupId : call.id = sha512 w (profileInput call.bundle)) (rootAt : roots.id = sha512 w (profileInput call.bundle))
    (proofId : call.proof.profileId = sha512 w (profileInput call.bundle)) (version : call.proof.protocolVersion = 12)
    (quiet : ∀ q ws m v, (run (call.single q ws m) v).run.2 = [])
    (safe : ¬Slow (earlyPrefix call initial w).2 w) :
    (earlyPrefix call initial w).2.length ≤ 5*(requestCodec.encode p).length+4516 ∧
      observationWork (earlyPrefix call initial w).2 ≤ volume (requestCodec.encode p).length
        (ClassicalGoldRoleBundle.parameters call.bundle .coefficients).queries.val := by
  cases built : NativeGoldProfileConstruction.build call.bundle.specification with
  | error err =>
    simp only [earlyPrefix,ConstructedGoldClassicalNttEntry.prefixProgram,original,ConstructedGoldClassicalPbsEntry.program,built]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | ok profile =>
    have desc := (NativeGoldProfileConstruction.build_spec _ _ built).1
    subst profile
    have opened := opened_prefix call initial w built setupId proofId
    rw [opened] at safe ⊢
    let parent := NativeGoldProfileParent.parent (NativeGoldProfileConstruction.description call.bundle.specification)
      (sha512 w (profileInput call.bundle))
    let rest := (after call initial parent w).2
    let hash := Observation.hash (profileInput call.bundle) (List.ofFn (sha512 w (profileInput call.bundle)))
    change ¬Slow ([hash,hash]++rest) w at safe
    have localSafe := safe_of_subset safe (List.sublist_append_right [hash,hash] rest).subset
    have paid := after_cost call initial w p roots trusted stmt proof version quiet
    rw [rootAt] at paid
    specialize paid localSafe
    change rest.length ≤ 5*(requestCodec.encode p).length+4514 ∧ observationWork rest ≤
      volume (requestCodec.encode p).length (ClassicalGoldRoleBundle.parameters call.bundle .coefficients).queries.val-4162 at paid
    have hdr := header_size call.bundle [hash,hash] (by change 2 ≤ 2; decide) (by
      intro e hit; simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hit; subst e; rfl)
    change ([hash,hash]++rest).length ≤ _ ∧ observationWork ([hash,hash]++rest) ≤ _
    rw [List.length_append,join]
    change 2+rest.length ≤ _ ∧ _ ≤ volume (requestCodec.encode p).length (ClassicalGoldRoleBundle.parameters call.bundle .coefficients).queries.val
    unfold volume at paid ⊢
    constructor <;> omega

set_option maxHeartbeats 1400000 in
/-- Complete external verifier call on arbitrary bytes whenever the transform
handoff is absent. The caller and verifier may share all earlier oracle reads. -/
theorem wire_before_ntt {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quiet : ∀ q ws m v, (run (ctx.single q ws m) v).run.2 = [])
    (stopped : ¬reachesNtt ctx key initial w bytes) :
    let q := (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val
    let result := (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run
    ¬Slow result.2 w → result.1 = false ∧ result.2.length ≤ 5*bytes.length+4516 ∧ observationWork result.2 ≤
      52897+3957*(46*bytes.length+23783)+324852*(47*bytes.length+23665+33*(6865+8*q))+5*bytes.length := by
  let d := (run (setup ctx key (decode initial)) w).run.1
  cases parsed : NativeExactCodec.read requestCodec bytes with
  | none =>
    have failed : d.decode bytes = none := by
      simp only [d,setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
        run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,deploy,decode,parsed,Option.map_none]
    have done : (run (verifyProgram ctx.bundle d bytes) w).run = (false,[]) := by
      simp only [verifyProgram,failed,run,CanonicalTranscriptSampler.run_pure]
    intro q result _
    rw [show result = (false,[]) from done]
    exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
  | some p =>
    have same := (NativeExactCodec.read_iff _ _ _).mp parsed
    have decoded : ∃ (roots : Roots) (call : Context M), d.decode bytes = some (call,initial) ∧
        call.bundle = ctx.bundle ∧ (expectedSetup call).inner = publicSetup roots ∧ roots.id = sha512 w (profileInput ctx.bundle) ∧
        call.id = roots.id ∧ call.proof = p.proof ∧ call.statement = p.statement ∧ call.single = ctx.single := by
      simp only [d,setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
        run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,deploy,decode,parsed,Option.map_some]
      exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨roots,call,loaded,bundle,trusted,id,callId,proof,stmt,scheduler⟩ := decoded
    have stop : ConstructedGoldClassicalNttEntry.handoff (earlyPrefix call initial w).1 = none := by
      cases handoff : ConstructedGoldClassicalNttEntry.handoff (earlyPrefix call initial w).1 with
      | none => rfl
      | some next => exact (stopped ⟨call,initial,loaded,show (ConstructedGoldClassicalNttEntry.handoff (earlyPrefix call initial w).1).isSome from by simp only [handoff,Option.isSome_some]⟩).elim
    intro q result safe
    have verdict : result.1 = false ∧ result.2 = (earlyPrefix call initial w).2 := by
      change (run (verifyProgram ctx.bundle d bytes) w).run.1 = false ∧ (run (verifyProgram ctx.bundle d bytes) w).run.2 = _
      simp only [verifyProgram,loaded,OracleProgram.run_bind,ObservationReplay.run_bind,early_return call initial w stop,
        run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      exact ⟨by simp [early_return call initial w stop],trivial⟩
    refine ⟨verdict.1,?_⟩
    by_cases good : call.proof.profileId = sha512 w (profileInput call.bundle) ∧ call.proof.protocolVersion = 12
    · rw [verdict.2] at safe ⊢
      have rootAt : roots.id = sha512 w (profileInput call.bundle) := by rw [id,bundle]
      have paid := authenticated_prefix_cost call initial w p roots trusted stmt proof (callId.trans rootAt) rootAt good.1 good.2 (scheduler ▸ quiet) safe
      rw [same,bundle] at paid
      exact paid
    · have bad : call.proof.profileId ≠ sha512 w (profileInput call.bundle) ∨ call.proof.protocolVersion ≠ 12 := by tauto
      have rejected := header_rejected_cost d call initial bytes w loaded bad
      rw [bundle] at rejected
      change result.1 = false ∧ result.2.length ≤ 2 ∧ observationWork result.2 ≤ 4162 at rejected
      constructor <;> omega


/-- Discharges the external per-packet resource allowance for every call
that stops before the NTT children, on the 544-query profile, outside Slow.
This also covers malformed wire encodings and very short requests. -/
theorem wire_before_ntt_allowance {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (quiet : ∀ q ws m v, (run (ctx.single q ws m) v).run.2 = [])
    (stopped : ¬reachesNtt ctx key initial w bytes) (safe : ¬Slow (wireLog ctx key initial w bytes) w) :
    let log := wireLog ctx key initial w bytes
    log.length ≤ 500*(1+bytes.length) ∧ observationWork log ≤ 34000000*(1+bytes.length) := by
  intro log
  by_cases minimum : 6939 ≤ bytes.length
  · have paid := (wire_before_ntt ctx key initial w bytes quiet stopped safe).2
    rw [quota] at paid
    change log.length ≤ 5*bytes.length+4516 ∧ observationWork log ≤
      52897+3957*(46*bytes.length+23783)+324852*(47*bytes.length+23665+33*(6865+8*544))+5*bytes.length at paid
    constructor <;> omega
  cases parsed : NativeExactCodec.read requestCodec bytes with
  | none =>
    have none : log = [] := wireLog_of_parse_failure ctx key initial w bytes parsed
    rw [none]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some p =>
    have same := (NativeExactCodec.read_iff _ _ _).mp parsed
    by_cases passes : p.proof.profileId = sha512 w (profileInput ctx.bundle) ∧ p.proof.protocolVersion = 12 ∧
        (NativeGoldPbsPublicInputs.build (ConstructedGoldPbsHadamardEntry.config 1 1) p.statement).isSome
    · have bad : ¬payloadShape p.proof.payload := fun shape => minimum (same ▸ payload_request_size p passes.2.2 shape)
      obtain ⟨call,loaded,bundle,proof,_,setupId,cfg⟩ := canonical_context ctx key initial w p
      have rejected := payload_rejected_cost _ call initial _ w loaded (by simpa only [bundle] using setupId)
        (by rw [proof,bundle]; exact passes.1) (by rw [proof]; exact passes.2.1) cfg (by rw [proof]; exact bad)
      rw [bundle,same] at rejected
      change _ ∧ log.length ≤ 63 ∧ observationWork log ≤ 35455 at rejected
      constructor <;> omega
    · have rejected := canonical_preflight_reject ctx key initial w p passes
      rw [same] at rejected
      change _ ∧ log.length ≤ 24 ∧ observationWork log ≤ 15448 at rejected
      constructor <;> omega

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
