module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalWireBudget
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsValidationCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (Context original)
open ConstructedGoldPbsExternalSetup (Packet Key setup deploy)
open ConstructedGoldPbsExternalPacketCodec (decode requestCodec)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World sha512 law)
open NativeTranscript (Observation)
open OracleProgram (run)
noncomputable section

def profileInput (bundle : Bundle) : Input :=
  NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description bundle.specification)

private def earlyPrefix {M : Type} (ctx : Context M) (memory : M) (w : World) :=
  (run (ConstructedGoldClassicalNttEntry.prefixProgram (original ctx).monomial.accumulator.radix.ntt memory) w).run

/-- A prefix that supplies no NTT handoff returns through all five enclosing
stages with its original observation history. -/
private theorem early_return {M : Type} (ctx : Context M) (memory : M) (w : World)
    (stop : ConstructedGoldClassicalNttEntry.handoff (earlyPrefix ctx memory w).1 = none) :
    (run (ConstructedGoldClassicalStandardEntry.program ctx memory) w).run =
      (.prior (.prior (.prior (.prior (.prior (earlyPrefix ctx memory w).1)))),(earlyPrefix ctx memory w).2) := by
  unfold earlyPrefix at *
  simp only [ConstructedGoldClassicalStandardEntry.program,ConstructedGoldClassicalKeySwitchEntry.program,
    ConstructedGoldClassicalMonomialEntry.program,ConstructedGoldClassicalAccumulatorEntry.program,
    ConstructedGoldClassicalRadixEntry.program,ConstructedGoldClassicalNttEntry.program,
    OracleProgram.run_bind,ObservationReplay.run_bind,ConstructedGoldClassicalNttEntry.afterPrefix,stop,
    ConstructedGoldClassicalRadixEntry.afterNtt,ConstructedGoldClassicalAccumulatorEntry.afterRadix,
    ConstructedGoldClassicalMonomialEntry.afterAccumulator,ConstructedGoldClassicalKeySwitchEntry.afterMonomial,
    run,CanonicalTranscriptSampler.run_pure,List.append_nil]

def expectedSetup {M : Type} (ctx : Context M) :=
  ConstructedGoldClassicalPbsEntry.expected ctx.id ctx.lutStep ctx.repetitions ctx.binary
    (ConstructedGoldClassicalStandardEntry.switching ctx.switchingContext ctx.switchingRoots ctx.switchingRepetitions)

private def after {M : Type} (ctx : Context M) (memory : M) (parent : NativeTranscript.Transcript) (w : World) :=
  (run (NativeGoldClassicalPbsEntry.afterParent (NativeGoldPbsParameters.retained ctx.bundle)
    (expectedSetup ctx) ctx.statement ctx.proof ctx.runtime parent ctx.single memory) w).run

private theorem opened_prefix {M : Type} (ctx : Context M) (memory : M) (w : World)
    (built : NativeGoldProfileConstruction.build ctx.bundle.specification =
      .ok (NativeGoldProfileConstruction.description ctx.bundle.specification))
    (setupId : ctx.id = sha512 w (profileInput ctx.bundle))
    (proofId : ctx.proof.profileId = sha512 w (profileInput ctx.bundle)) :
    let profile := NativeGoldProfileConstruction.description ctx.bundle.specification
    let hash := Observation.hash (profileInput ctx.bundle) (List.ofFn (sha512 w (profileInput ctx.bundle)))
    let parent := NativeGoldProfileParent.parent profile (sha512 w (profileInput ctx.bundle))
    let rest := after ctx memory parent w
    earlyPrefix ctx memory w = (.ran profile rest.1,hash :: hash :: rest.2) := by
  have prim : (NativeGoldProfileConstruction.description ctx.bundle.specification).prime = NativeBrakedownContext.modulus := rfl
  have checks : ¬ (sha512 w (profileInput ctx.bundle) ≠ ctx.id ∨ sha512 w (profileInput ctx.bundle) ≠ ctx.proof.profileId) :=
    not_or.mpr ⟨not_not.mpr setupId.symm,not_not.mpr proofId.symm⟩
  unfold profileInput at checks
  simp only [earlyPrefix,ConstructedGoldClassicalNttEntry.prefixProgram,original,ConstructedGoldClassicalPbsEntry.program,built,
    NativeGoldClassicalPbsEntry.program,NativeGoldProfileConstruction.description_field,Bool.not_true,Bool.false_eq_true,ite_false,
    OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,ConstructedGoldClassicalPbsEntry.expected,
    checks,NativeGoldProfileParent.start,prim,ite_true,run,CanonicalTranscriptSampler.run_pure,List.append_nil,List.singleton_append]
  rfl

private theorem header_prefix {M : Type} (ctx : Context M) (memory : M) (w : World)
    (bad : ctx.proof.profileId ≠ sha512 w (profileInput ctx.bundle) ∨ ctx.proof.protocolVersion ≠ 12) :
    let result := earlyPrefix ctx memory w
    ConstructedGoldClassicalNttEntry.handoff result.1 = none ∧ result.2.length ≤ 2 ∧
      ∀ entry ∈ result.2, NativeParentLedgerPools.inputOf entry = profileInput ctx.bundle := by
  intro result
  simp only [result,earlyPrefix,ConstructedGoldClassicalNttEntry.prefixProgram,original,
    ConstructedGoldClassicalPbsEntry.program]
  cases built : NativeGoldProfileConstruction.build ctx.bundle.specification with
  | error _ =>
    exact ⟨rfl,Nat.zero_le _,fun _ mem => (List.not_mem_nil mem).elim⟩
  | ok profile =>
    have desc := (NativeGoldProfileConstruction.build_spec _ _ built).1
    subst profile
    simp only [NativeGoldClassicalPbsEntry.program,NativeGoldProfileConstruction.description_field,Bool.not_true,
      Bool.false_eq_true,ite_false,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
      ConstructedGoldClassicalPbsEntry.expected]
    by_cases mismatch : sha512 w (profileInput ctx.bundle) ≠ ctx.id ∨
        sha512 w (profileInput ctx.bundle) ≠ ctx.proof.profileId
    · unfold profileInput at mismatch
      simp only [mismatch,ite_true,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      exact ⟨rfl,(show 1 ≤ 2 by decide),fun _ mem => (List.mem_singleton.mp mem) ▸ rfl⟩
    · have version : ctx.proof.protocolVersion ≠ 12 := bad.resolve_left fun different => mismatch (Or.inr (Ne.symm different))
      have prim : (NativeGoldProfileConstruction.description ctx.bundle.specification).prime = NativeBrakedownContext.modulus := rfl
      unfold profileInput at mismatch
      simp only [mismatch,ite_false,NativeGoldProfileParent.start,prim,ite_true,OracleProgram.run_bind,
        ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,run,CanonicalTranscriptSampler.run_pure,List.append_nil,List.singleton_append]
      have halted (parent : NativeTranscript.Transcript) :
          NativeGoldClassicalPbsEntry.afterParent (NativeGoldPbsParameters.retained ctx.bundle) (expectedSetup ctx)
            ctx.statement ctx.proof ctx.runtime parent ctx.single memory = .pure (.versionRejected parent) := ite_eq_left version
      change ConstructedGoldClassicalNttEntry.handoff (.ran _ (after ctx memory _ w).1) = none ∧
        (_ :: _ :: (after ctx memory _ w).2).length ≤ 2 ∧ ∀ e ∈ _ :: _ :: (after ctx memory _ w).2, _ = _
      simp only [after,halted,run,CanonicalTranscriptSampler.run_pure]
      refine ⟨rfl,Nat.le_refl 2,?_⟩
      intro e mem
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at mem
      exact mem ▸ rfl

private theorem header_size (bundle : Bundle) (log : List Observation) (count : log.length ≤ 2)
    (onlyProfile : ∀ entry ∈ log, NativeParentLedgerPools.inputOf entry = profileInput bundle) :
    observationWork log ≤ 4162 := by
  have bytes : ClosedByteMachineRootBudget.inputWork log = log.length*(profileInput bundle).length := by
    induction log with
    | nil => simp [ClosedByteMachineRootBudget.inputWork]
    | cons head tail ih =>
      have small : tail.length ≤ 2 := by simp only [List.length_cons] at count; omega
      have later := ih small (fun item h => onlyProfile item (List.mem_cons_of_mem _ h))
      change (NativeParentLedgerPools.inputOf head).length + ClosedByteMachineRootBudget.inputWork tail = (tail.length+1)*_
      rw [onlyProfile head List.mem_cons_self,later,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  have limit := Nat.mul_le_mul count (ConstructedGoldPbsSetupInputLengths.profile_bytes bundle)
  unfold observationWork
  rw [bytes]
  exact (Nat.add_le_add count limit).trans (by decide)

theorem header_rejected_cost {M : Type} (d : Deployment M) (ctx : Context M) (memory : M)
    (bytes : Input) (w : World) (parsed : d.decode bytes = some (ctx,memory))
    (bad : ctx.proof.profileId ≠ sha512 w (profileInput ctx.bundle) ∨ ctx.proof.protocolVersion ≠ 12) :
    let result := (run (verifyProgram ctx.bundle d bytes) w).run
    result.1 = false ∧ result.2.length ≤ 2 ∧ observationWork result.2 ≤ 4162 := by
  obtain ⟨stop,count,keys⟩ := header_prefix ctx memory w bad
  simp only [verifyProgram,parsed,OracleProgram.run_bind,ObservationReplay.run_bind,early_return ctx memory w stop,
    run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact ⟨by simp [early_return ctx memory w stop],count,header_size _ _ count keys⟩

private theorem public_rejection {M : Type} (ctx : Context M) (memory : M) (w : World) (parent : NativeTranscript.Transcript)
    (version : ctx.proof.protocolVersion = 12)
    (bad : NativeGoldPbsPublicInputs.build (expectedSetup ctx).inner.config ctx.statement = none) :
    let result := after ctx memory parent w
    (∀ profile, ConstructedGoldClassicalNttEntry.handoff (.ran profile result.1) = none) ∧
      result.2.length ≤ 22 ∧ observationWork result.2 ≤ 11286 := by
  let valid := run (NativeGoldPbsValidation.validate (NativeGoldPbsParameters.retained ctx.bundle) (expectedSetup ctx).inner) w
  have bounds := ConstructedGoldPbsValidationCost.validation_cost ctx.bundle (expectedSetup ctx).inner w
  simp only [after,NativeGoldClassicalPbsEntry.afterParent,ite_eq_right (not_not.mpr version),OracleProgram.run_bind,ObservationReplay.run_bind]
  cases passed : valid.run.1 with
  | false =>
    simp only [Bool.not_false,ite_true,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact ⟨fun _ => rfl,bounds⟩
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,ite_false]
    cases NativeGoldPbsValidation.decomposition (expectedSetup ctx).inner.config with
    | none => simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]; exact ⟨fun _ => rfl,bounds⟩
    | some _ => simp only [bad,run,CanonicalTranscriptSampler.run_pure,List.append_nil]; exact ⟨fun _ => rfl,bounds⟩

private theorem opened_rejected_cost {M : Type} (d : Deployment M) (ctx : Context M) (memory : M)
    (bytes : Input) (w : World) (parsed : d.decode bytes = some (ctx,memory))
    (setupId : ctx.id = sha512 w (profileInput ctx.bundle)) (proofId : ctx.proof.profileId = sha512 w (profileInput ctx.bundle))
    (reads cost : ℕ)
    (rejected : ∀ parent : NativeTranscript.Transcript, let result := after ctx memory parent w
      (∀ profile, ConstructedGoldClassicalNttEntry.handoff (.ran profile result.1) = none) ∧
        result.2.length ≤ reads ∧ observationWork result.2 ≤ cost) :
    let result := (run (verifyProgram ctx.bundle d bytes) w).run
    result.1 = false ∧ result.2.length ≤ reads+2 ∧ observationWork result.2 ≤ cost+4162 := by
  let pre := earlyPrefix ctx memory w
  suffices facts : ConstructedGoldClassicalNttEntry.handoff pre.1 = none ∧ pre.2.length ≤ reads+2 ∧ observationWork pre.2 ≤ cost+4162 by
    obtain ⟨stop,bounds⟩ := facts
    simp only [verifyProgram,parsed,OracleProgram.run_bind,ObservationReplay.run_bind,early_return ctx memory w stop,
      run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact ⟨by simp [early_return ctx memory w stop],bounds⟩
  cases built : NativeGoldProfileConstruction.build ctx.bundle.specification with
  | error _ =>
    simp only [pre,earlyPrefix,ConstructedGoldClassicalNttEntry.prefixProgram,original,ConstructedGoldClassicalPbsEntry.program,built]
    exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
  | ok profile =>
    have same := (NativeGoldProfileConstruction.build_spec _ _ built).1
    subst profile
    let parent := NativeGoldProfileParent.parent (NativeGoldProfileConstruction.description ctx.bundle.specification)
      (sha512 w (profileInput ctx.bundle))
    obtain ⟨stop,count,volume⟩ := rejected parent
    rw [show pre = _ from opened_prefix ctx memory w built setupId proofId]
    refine ⟨stop _,by change (after ctx memory parent w).2.length+1+1 ≤ reads+2; omega,?_⟩
    have size := ConstructedGoldPbsSetupInputLengths.profile_bytes ctx.bundle
    change (profileInput ctx.bundle).length ≤ 2080 at size
    change _ + ((profileInput ctx.bundle).length + ((profileInput ctx.bundle).length +
      ClosedByteMachineRootBudget.inputWork (after ctx memory parent w).2)) ≤ cost+4162
    change (after ctx memory parent w).2.length + ClosedByteMachineRootBudget.inputWork (after ctx memory parent w).2 ≤ cost at volume
    change (after ctx memory parent w).2.length+1+1 + ((profileInput ctx.bundle).length + ((profileInput ctx.bundle).length +
      ClosedByteMachineRootBudget.inputWork (after ctx memory parent w).2)) ≤ cost+4162
    omega

theorem public_rejected_cost {M : Type} (d : Deployment M) (ctx : Context M) (memory : M)
    (bytes : Input) (w : World) (parsed : d.decode bytes = some (ctx,memory))
    (setupId : ctx.id = sha512 w (profileInput ctx.bundle))
    (proofId : ctx.proof.profileId = sha512 w (profileInput ctx.bundle))
    (version : ctx.proof.protocolVersion = 12)
    (bad : NativeGoldPbsPublicInputs.build (expectedSetup ctx).inner.config ctx.statement = none) :
    let result := (run (verifyProgram ctx.bundle d bytes) w).run
    result.1 = false ∧ result.2.length ≤ 24 ∧ observationWork result.2 ≤ 15448 := by
  exact opened_rejected_cost d ctx memory bytes w parsed setupId proofId 22 11286
    (fun parent => public_rejection ctx memory w parent version bad)

/-- Counts checked by version-12 binding and by the entry to the Hadamard relation. -/
def payloadShape {N R : Type} (p : NativeGoldPbsHadamardEntry.Proof N R) : Prop :=
  p.sources.coefficients.val.length = 17 ∧ p.sources.evaluations.val.length = 17 ∧
  p.sources.inputs.val.length = 2 ∧ p.sources.accumulators.val.length = 4 ∧
  p.sources.finalAccumulator.val.length = 2048 ∧ p.ntt.val.length = 17 ∧ p.decomposition.val.length = 2

private theorem calibrated_decomposition :
    NativeGoldPbsValidation.decomposition (ConstructedGoldPbsHadamardEntry.config 1 1) =
      some (2097152,8) := by decide +kernel

private theorem payload_rejection {M : Type} (ctx : Context M) (memory : M) (w : World)
    (parent : NativeTranscript.Transcript) (cfg : (expectedSetup ctx).inner.config = ConstructedGoldPbsHadamardEntry.config 1 1)
    (bad : ¬payloadShape ctx.proof.payload) :
    let s := (expectedSetup ctx).inner
    let pp := NativeGoldPbsParameters.retained ctx.bundle
    let result := (run (NativeGoldPbsHadamardEntry.program pp s ctx.statement ctx.proof.payload
      (NativeGoldClassicalPbsEntry.execution ctx.runtime parent) ctx.single memory) w).run
    (∀ profile before inputs, ConstructedGoldClassicalNttEntry.handoff (.ran profile (.entered before inputs result.1)) = none) ∧
      result.2.length ≤ 39 ∧ observationWork result.2 ≤ 20007 := by
  intro s pp result
  have dec : NativeGoldPbsValidation.decomposition s.config = some (2097152,8) := cfg ▸ calibrated_decomposition
  have budget := ConstructedGoldPbsValidationCost.inner_binding_cost ctx.bundle s ctx.statement ctx.proof.payload.sources parent w
  simp only [result,NativeGoldPbsHadamardEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
  simp only [NativeGoldClassicalPbsEntry.execution]
  cases got : (run (NativeGoldPbsInnerBinding.start pp s ctx.statement ctx.proof.payload.sources parent) w).run.1 with
  | none =>
    simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact ⟨fun _ _ _ => rfl,budget⟩
  | some binding =>
    obtain ⟨length,digits,found,counts⟩ :=
      (NativeGoldPbsInnerBinding.start_origin pp s ctx.statement ctx.proof.payload.sources parent w binding got).2.1
    rw [dec] at found
    cases found
    have dim : s.config.n.val = 1024 := by rw [show s.config = _ from cfg]; rfl
    simp only [NativeGoldPbsInnerBinding.counts,Bool.and_eq_true,decide_eq_true_eq,dim] at counts
    have children : ctx.proof.payload.ntt.val.length ≠ 17 ∨ ctx.proof.payload.decomposition.val.length ≠ 2 := by
      by_cases ntt : ctx.proof.payload.ntt.val.length = 17
      · right
        intro radix
        exact bad ⟨counts.1.1.1.1,counts.1.1.1.2,counts.1.1.2,counts.1.2,counts.2,ntt,radix⟩
      · exact Or.inl ntt
    simp only [NativeGoldPbsHadamardEntry.afterBinding,dec]
    change ctx.proof.payload.ntt.val.length ≠ 2*(8 : NativeUsizeMessage.Usize).val+1 ∨ ctx.proof.payload.decomposition.val.length ≠ 2 at children
    rw [ite_eq_left children]
    simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact ⟨fun _ _ _ => rfl,budget⟩

private theorem after_payload_rejection {M : Type} (ctx : Context M) (memory : M) (w : World)
    (parent : NativeTranscript.Transcript) (version : ctx.proof.protocolVersion = 12)
    (cfg : (expectedSetup ctx).inner.config = ConstructedGoldPbsHadamardEntry.config 1 1)
    (bad : ¬payloadShape ctx.proof.payload) :
    let result := after ctx memory parent w
    (∀ profile, ConstructedGoldClassicalNttEntry.handoff (.ran profile result.1) = none) ∧
      result.2.length ≤ 61 ∧ observationWork result.2 ≤ 31293 := by
  let valid := run (NativeGoldPbsValidation.validate (NativeGoldPbsParameters.retained ctx.bundle) (expectedSetup ctx).inner) w
  have bounds := ConstructedGoldPbsValidationCost.validation_cost ctx.bundle (expectedSetup ctx).inner w
  have cheap : valid.run.2.length ≤ 61 ∧ observationWork valid.run.2 ≤ 31293 :=
    ⟨bounds.1.trans (by decide),bounds.2.trans (by decide)⟩
  simp only [after,NativeGoldClassicalPbsEntry.afterParent,ite_eq_right (not_not.mpr version),OracleProgram.run_bind,ObservationReplay.run_bind]
  cases passed : valid.run.1 with
  | false =>
    simp only [Bool.not_false,ite_true,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact ⟨fun _ => rfl,cheap⟩
  | true =>
    have dec : NativeGoldPbsValidation.decomposition (expectedSetup ctx).inner.config = some (2097152,8) := cfg ▸ calibrated_decomposition
    simp only [Bool.not_true,Bool.false_eq_true,ite_false,dec]
    cases pub : NativeGoldPbsPublicInputs.build (expectedSetup ctx).inner.config ctx.statement with
    | none =>
      simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      exact ⟨fun _ => rfl,cheap⟩
    | some inputs =>
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      obtain ⟨stop,reads,work⟩ := payload_rejection ctx memory w parent cfg bad
      refine ⟨fun profile => stop profile parent inputs,?_,?_⟩
      · exact (List.length_append ..) ▸ Nat.add_le_add bounds.1 reads
      · simp only [observationWork,List.length_append,ClosedByteMachineRootBudget.inputWork_append] at work ⊢
        have first := bounds.2
        unfold observationWork at first
        omega

theorem payload_rejected_cost {M : Type} (d : Deployment M) (ctx : Context M) (memory : M)
    (bytes : Input) (w : World) (parsed : d.decode bytes = some (ctx,memory))
    (setupId : ctx.id = sha512 w (profileInput ctx.bundle)) (proofId : ctx.proof.profileId = sha512 w (profileInput ctx.bundle))
    (version : ctx.proof.protocolVersion = 12) (cfg : (expectedSetup ctx).inner.config = ConstructedGoldPbsHadamardEntry.config 1 1)
    (bad : ¬payloadShape ctx.proof.payload) :
    let result := (run (verifyProgram ctx.bundle d bytes) w).run
    result.1 = false ∧ result.2.length ≤ 63 ∧ observationWork result.2 ≤ 35455 :=
  opened_rejected_cost d ctx memory bytes w parsed setupId proofId 61 31293
    (fun parent => after_payload_rejection ctx memory w parent version cfg bad)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
