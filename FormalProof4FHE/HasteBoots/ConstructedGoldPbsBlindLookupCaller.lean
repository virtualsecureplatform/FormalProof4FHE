module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLookupWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLookupCaller
open ConstructedGoldClassicalStandardEntry (program original)
open ConstructedGoldPbsBlindRadixLookup (runtime Lookup)
open ConstructedGoldNativeLookupChallengeWork (RebuiltCaller)
open NativeGoldRadixProgram (lookupContext)
open ClassicalGoldRoleBundle (parameters)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeLookupScalarCheckedFrames (repetitions)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

variable {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M) (world : World)
  (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (reached : NativeGoldKeySwitchProgram.Reached M)
  (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress M)
  (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
  (r : NativeGoldPbsRadixLoop.Receipt M) (member : r ∈ prior.prior.radix.receipts)

abbrev native (ctx : ConstructedGoldClassicalStandardEntry.Context M) (r : NativeGoldPbsRadixLoop.Receipt M) := r.call.context (runtime ctx) r.before
abbrev template (ctx : ConstructedGoldClassicalStandardEntry.Context M) (r : NativeGoldPbsRadixLoop.Receipt M) := lookupContext (native ctx r) r.reached

include computed member in
theorem execution :
    let c := template ctx r
    let child := NativeGoldLookupVerification.program c ctx.single ctx.batch r.reached.linear.memory
    (run child world).run.1.phase = .batches r.completed.prepared r.completed.sources (.verification (.done r.completed.batches)) ∧
    (run child world).run.2.Sublist (run (program ctx memory) world).run.2 ∧ NativeTranscriptFraming.Framed c.parent ∧
    c.helper = parameters ctx.bundle .helper ∧ NativeLookupCheckedMessageBounds.Small c.requests ∧
    r.call.input.config.repetitions = ctx.repetitions := by
  intro c child
  let orig := original ctx
  let radix := orig.monomial.accumulator.radix
  have key := ConstructedGoldClassicalKeySwitchEntry.program_origin orig memory world prior _ computed
  have mono := ConstructedGoldClassicalMonomialEntry.program_origin orig.monomial memory world prior.prior prior.context _ key.1
  have acc := ConstructedGoldClassicalAccumulatorEntry.program_origin orig.monomial.accumulator memory world prior.prior.prior
    prior.prior.shape prior.prior.ntt prior.prior.radix prior.prior.built _ mono.1
  have ready := ConstructedGoldClassicalRadixEntry.initialized radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt prior.prior.radix acc.1
  have checked := ready.2.2.2.2 r member
  obtain ⟨_,_,_,_,_,_,_,_,_,_,call⟩ := NativeGoldPbsRadixLoop.prepare_spec (ConstructedGoldClassicalRadixEntry.loopInput radix) _ _ checked.1
  have childAt := NativeGoldRadixProgram.program_origin (native ctx r) ctx.single ctx.batch r.memory world r.reached r.lookup checked.2.1
  have bits := (ConstructedGoldPbsBlindRadixRoots.layout ctx memory world prior reached _ computed r member).2.1
  have log := (ConstructedGoldPbsBlindRadixExecution.receipt ctx memory world prior reached _ computed r member).2.2.2
  exact ⟨(congrArg NativeGoldLookupVerification.Outcome.phase childAt.2.2.2.2.2).trans
      (NativeGoldRadixProgram.completion_spec _ _ checked.2.2),
    (NativeGoldRadixFirstRead.lookup_log _ ctx.single ctx.batch r.memory world _ _ checked.2.1).trans log,
    ((ConstructedGoldClassicalRadixFullFrames.initialized_full orig memory world prior reached _ computed).2 r member).2.1,
    (ConstructedGoldClassicalRadixEntry.initialized_sources radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt
      prior.prior.radix acc.1 r member).2.2.1,
    NativeGoldRadixFullExtension.requests_small_bounded r.call.input.config r.reached.requests childAt.2.2.2.2.1
      (by rw [bits]; decide),by rw [call]; rfl⟩

include computed member in
theorem registry_size : (template ctx r).registry.val.length = 17 := by
  have spec := ((NativeGoldRadixLayout.initialized_standard ctx memory world prior reached work progress computed).1 r member).1
  have count := (ConstructedGoldPbsBlindRadixRoots.layout ctx memory world prior reached _ computed r member).2.2.2.1
  change r.reached.assembly.registry.val.length = _
  rw [spec.registryCount,count]

include computed member in
theorem domain (budget : ctx.repetitions.val ≤ 2^14) : SharedProofSerializationDomain.Domain (template ctx r).proof := by
  obtain ⟨phase,_,_,helper,small,reps⟩ := execution ctx memory world prior reached work progress computed r member
  have roles := (ConstructedGoldClassicalLookupSourceRoles.initialized_standard ctx memory world prior reached work progress computed).1 r member
  have checked := (ConstructedGoldPbsBlindRadixExecution.receipt ctx memory world prior reached _ computed r member).1
  have child := NativeGoldRadixProgram.program_origin (native ctx r) ctx.single ctx.batch r.memory world r.reached r.lookup checked
  have jobs := NativeGoldRadixChildFrames.requests_repetitions r.call.input.config r.reached.requests child.2.2.2.2.1
  rw [reps] at jobs
  apply ConstructedGoldPbsLookupProofDomain.lookup _ ctx.single ctx.batch r.reached.linear.memory world _ _ _ phase small
    (by change repetitions r.reached.requests ≤ 2^20; omega)
    (by rw [registry_size ctx memory world prior reached work progress computed r member]; decide)
  · rw [helper]
    exact ⟨ClassicalGoldParameterBounds.stage_width ctx.bundle .helper,ClassicalGoldParameterBounds.stage_arity ctx.bundle .helper⟩
  · intro slot
    change (r.reached.assembly.registry.val.get slot).parameters.width.val ≤ 4 ∧ _
    have same := roles _ (List.get_mem r.reached.assembly.registry.val slot)
    change (r.reached.assembly.registry.val.get slot).parameters.width.val ≤ 4 ∧ (r.reached.assembly.registry.val.get slot).parameters.numVariables.val ≤ 21
    rw [same]
    exact ⟨ClassicalGoldParameterBounds.entry_width ctx.bundle 0,ClassicalGoldParameterBounds.entry_arity ctx.bundle 0⟩

include computed member in
theorem rebuilt {A : Type} (ambient : Program A) (observed : (run (program ctx memory) world).run.2.Sublist (run ambient world).run.2)
    (proofDomain : SharedProofSerializationDomain.Domain (template ctx r).proof) (dummy : Digest)
    (failed : Lookup ctx world dummy (run ambient world).run.2 r) :
    ∃ (roots : Vector Digest) (caller : RebuiltCaller M ctx.bundle .coefficients roots (template ctx r) ambient world)
      (index : Fin caller.toCaller.origin.ready.jobs.length), CanonicalLookupMembership.Nonmember (caller.toCaller.data index) dummy := by
  let c := template ctx r
  obtain ⟨phase,log,frame,helper,small,_⟩ := execution ctx memory world prior reached work progress computed r member
  obtain ⟨data,_,bad⟩ := failed
  let roots : Vector Digest := ⟨c.registry.val.map (·.root),by rw [List.length_map]; exact c.registry.property⟩
  have registry : ConstructedGoldNativeLookupContext.registry ctx.bundle .coefficients roots = c.registry := by
    apply Subtype.ext
    change (c.registry.val.map (·.root)).map (fun root => (⟨parameters ctx.bundle .coefficients,root⟩ :
      NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)) = c.registry.val
    rw [List.map_map]
    conv_rhs => rw [←List.map_id c.registry.val]
    apply List.map_congr_left
    intro oracle present
    have same := data.roles oracle present
    cases oracle
    cases same
    rfl
  have same : ConstructedGoldNativeLookupContext.context ctx.bundle .coefficients roots c = c := by
    unfold ConstructedGoldNativeLookupContext.context
    rw [registry,show parameters ctx.bundle (ConstructedGoldNativeLookupContext.helperStage .coefficients) = c.helper from helper.symm]
  have fits (sources : Vector NativeCanonicalLookupWire.Source)
      (found : (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row c.registry.val) world).run.1 = some sources.val) :
      (NativeCanonicalLookupWire.sourcesCodec.encode sources).length < TranscriptFrame.lengthLimit := by
    have length := NativeCanonicalMessageBounds.contexts_length _ _ world sources.val found
    have n := registry_size ctx memory world prior reached work progress computed r member
    have header := NativeUsizeMessage.encode_length (⟨sources.val.length,sources.property⟩ : NativeUsizeMessage.Usize)
    have body := CheckedPcsMetadataSize.flatMap_length_le
      (fun pair : NativeCanonicalLookupWire.Source => List.ofFn pair.1 ++ List.ofFn pair.2) sources.val 128 (by
        intro pair _; simp only [List.length_append,List.length_ofFn]; exact le_rfl)
    rw [NativeCanonicalLookupWire.sources_encode,List.length_append]
    change c.registry.val.length = 17 at n
    rw [length,n] at body
    exact lt_of_le_of_lt (show _ ≤ 9+128*17 by omega) (by decide +kernel : 9+128*17 < TranscriptFrame.lengthLimit)
  have checked := (ConstructedGoldPbsBlindRadixExecution.receipt ctx memory world prior reached _ computed r member).1
  have child := NativeGoldRadixProgram.program_origin (native ctx r) ctx.single ctx.batch r.memory world r.reached r.lookup checked
  have requests := ConstructedGoldPbsLookupRunFacts.requests_rebuilt r.call.input.config r.reached.requests child.2.2.2.2.1
  obtain ⟨index,outside⟩ := ConstructedGoldPbsLookupCaller.nonmember ctx.bundle .coefficients roots c same ctx.single ctx.batch
    r.reached.linear.memory world r.completed.prepared r.completed.sources r.completed.batches phase (Or.inl rfl) ambient (log.trans observed)
    frame (NativeLookupCheckedMessageBounds.domain _ _ small) fits proofDomain .retain r.reached.requests requests (helperStage := .helper) (Or.inl rfl) dummy
    (fun other => by
      obtain ⟨origin,roles,sameHelper,index,job⟩ := data
      cases LookupScalarTrace.origin_unique origin other
      exact ⟨roles,sameHelper,index,job,bad⟩)
  exact ⟨roots,_,index,outside⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLookupCaller
