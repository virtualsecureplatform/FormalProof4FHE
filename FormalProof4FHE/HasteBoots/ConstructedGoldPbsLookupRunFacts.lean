module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixLookup
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork
public import FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead
@[expose] public section

/-! Facts about the final radix lookup context
`L = NativeGoldRadixProgram.lookupContext reached.context reached.radix` of an
accepted standard-entry run, in the form of the fields of
`ConstructedGoldNativeIdentityWork.Caller` and
`ConstructedGoldNativeLookupChallengeWork.RebuiltCaller`.

Claimed, from the accepted run only: the completed lookup phase (`executed`),
inclusion of the lookup log in the run log (`observed`), framing of the lookup
parent (`framed`), the parent and registry size domains (`parentDomain`,
`registryFits`), a request-rebuild preimage of the radix requests (`rebuilt`,
policy `retain`), and equality of `L` with the constructed lookup context of
its own registry roots (`context_eq`). No repetition budget is used.

Not claimed: `SharedProofSerializationDomain.Domain L.proof`; the caller
record itself; any probability bound. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupRunFacts
open ConstructedGoldClassicalStandardEntry (original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix nativeContext)
open ClassicalGoldRoleBundle (parameters)
open NativeGoldRadixProgram (lookupContext)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- The `retain` policy leaves a request unchanged. -/
theorem normalize_retain (request : NativeLookupRequestWire.Request) :
    NativeLookupRequestWire.normalizeRequest .retain request = request := by
  have word : NativeTupleLookupConfig.normalizeWord .retain = id := by
    funext value
    rfl
  have row (value : NativeLookupRequestWire.Row) : NativeLookupRequestWire.normalizeRow .retain value = value := by
    apply Subtype.ext
    change value.val.map (NativeTupleLookupConfig.normalizeWord .retain) = value.val
    rw [word,List.map_id]
  have table : request.config.table.val.map (NativeLookupRequestWire.normalizeRow .retain) = request.config.table.val := by
    rw [funext row]
    exact List.map_id' _
  cases request with
  | mk config slots =>
      cases config with
      | mk logical values repetitions =>
          unfold NativeLookupRequestWire.normalizeRequest NativeLookupRequestWire.normalizeConfig
          congr 2
          exact Subtype.ext table

/-- Radix requests pass the rebuild check. -/
theorem request_checked (config : NativeGoldRadixBinding.Config) (digits limb : ℕ) (out : NativeLookupRequestWire.Request)
    (computed : NativeGoldRadixConstruction.request config digits limb = some out) :
    LookupRequestRebuild.check out = true := by
  unfold NativeGoldRadixConstruction.request at computed
  obtain ⟨table,_,rest⟩ := Option.bind_eq_some_iff.mp computed
  split at rest
  · rename_i valid
    obtain ⟨digit,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨incoming,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨outgoing,_,same⟩ := Option.map_eq_some_iff.mp rest
    cases same
    exact valid
  · cases rest

/-- Radix requests are their own rebuild under the `retain` policy. -/
theorem requests_rebuilt (config : NativeGoldRadixBinding.Config) (out : Vector NativeLookupRequestWire.Request)
    (computed : NativeGoldRadixConstruction.requests config = some out) :
    LookupRequestRebuild.rebuild .retain out = some out := by
  obtain ⟨digits,_,_,related⟩ := NativeGoldRadixConstruction.requests_spec config out computed
  have checked : ∀ {limbs : List ℕ} {entries : List NativeLookupRequestWire.Request},
      List.Forall₂ (fun limb raw => NativeGoldRadixConstruction.request config digits.val limb = some raw) limbs entries →
      entries.all LookupRequestRebuild.check = true := by
    intro limbs entries paired
    induction paired with
    | nil => rfl
    | @cons limb raw limbs entries built _ ih =>
        rw [List.all_cons,request_checked config digits.val limb raw built,ih]
        rfl
  unfold LookupRequestRebuild.rebuild
  rw [ite_eq_left (checked related)]
  congr 1
  apply Subtype.ext
  change out.val.map (NativeLookupRequestWire.normalizeRequest .retain) = out.val
  rw [funext normalize_retain]
  exact List.map_id' _

variable {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : NativeGoldKeySwitchProgram.Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))

include computed

/-- The final radix program of the run reached its lookup. -/
theorem radix_run :
    (run (NativeGoldRadixProgram.program reached.context ctx.single ctx.batch reached.product.progress.memory) world).run.1 =
      .lookup reached.radix reached.lookup := by
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  exact (NativeGoldKeySwitchProgram.program_origin (nativeContext (original ctx) prior) ctx.single ctx.batch
    prior.progress.memory world reached _ keySwitch.2).radix

/-- The lookup verifier of the final radix stage completed its batches. -/
theorem executed :
    (run (NativeGoldLookupVerification.program (lookupContext reached.context reached.radix) ctx.single ctx.batch
      reached.radix.linear.memory) world).run.1.phase =
      .batches reached.completed.prepared reached.completed.sources (.verification (.done reached.completed.batches)) := by
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext (original ctx) prior) ctx.single ctx.batch
    prior.progress.memory world reached _ keySwitch.2
  have radix := NativeGoldRadixProgram.program_origin reached.context ctx.single ctx.batch reached.product.progress.memory world
    reached.radix reached.lookup native.radix
  rw [radix.2.2.2.2.2]
  exact NativeGoldRadixProgram.completion_spec reached.lookup reached.completed native.completed

/-- The lookup log is a sublist of the log of the accepted run. -/
theorem observed :
    (run (NativeGoldLookupVerification.program (lookupContext reached.context reached.radix) ctx.single ctx.batch
      reached.radix.linear.memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2 := by
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext (original ctx) prior) ctx.single ctx.batch
    prior.progress.memory world reached _ keySwitch.2
  have lookup := NativeGoldRadixFirstRead.lookup_log reached.context ctx.single ctx.batch reached.product.progress.memory world
    reached.radix reached.lookup native.radix
  have observations := NativeGoldKeySwitchProgram.program_observations (nativeContext (original ctx) prior) ctx.single ctx.batch
    prior.progress.memory world reached _ keySwitch.2
  have radix : (run (NativeGoldRadixProgram.program reached.context ctx.single ctx.batch reached.product.progress.memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchProgram.program (nativeContext (original ctx) prior) ctx.single ctx.batch
        prior.progress.memory) world).run.2 := by
    rw [observations]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have key : (run (NativeGoldKeySwitchProgram.program (nativeContext (original ctx) prior) ctx.single ctx.batch
      prior.progress.memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalKeySwitchEntry.program (original ctx) memory) world).run.2 := by
    simp only [ConstructedGoldClassicalKeySwitchEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind,keySwitch.1,
      Prefix.outcome,ConstructedGoldClassicalKeySwitchEntry.afterMonomial,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact List.sublist_append_right _ _
  exact lookup.trans (radix.trans key)

/-- The parent transcript of the final radix lookup is framed. -/
theorem framed : NativeTranscriptFraming.Framed (lookupContext reached.context reached.radix).parent := by
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext (original ctx) prior) ctx.single ctx.batch
    prior.progress.memory world reached _ keySwitch.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext (original ctx) prior) reached.product reached.context native.context
  have parent : NativeTranscriptFraming.Framed reached.context.parent := by
    rw [context.2.2.2.2.2.2.1]
    exact ConstructedGoldClassicalKeySwitchFrames.initialized_product (original ctx) memory world prior reached work progress computed
  have source : reached.context.input.source.parameters.width.val ≤ 4 ∧ reached.context.input.source.parameters.numVariables.val ≤ 21 := by
    rw [context.2.1]
    exact ⟨ClassicalGoldParameterBounds.stage_width (original ctx).monomial.accumulator.radix.ntt.bundle (NativeGoldPbsParameters.stages 14),
      ClassicalGoldParameterBounds.stage_arity (original ctx).monomial.accumulator.radix.ntt.bundle (NativeGoldPbsParameters.stages 14)⟩
  exact NativeTranscriptFraming.of_extension parent
    (NativeGoldRadixPrefixExtension.linear reached.context ctx.single ctx.batch reached.product.progress.memory world
      reached.radix reached.lookup native.radix source)

/-- The request and call frames of the final radix lookup fit. -/
theorem parentDomain :
    NativeLookupParentFraming.Domain (lookupContext reached.context reached.radix).registry.val
      (lookupContext reached.context reached.radix).requests := by
  have radixRun := radix_run ctx memory world prior reached work progress computed
  have radix := NativeGoldRadixProgram.program_origin reached.context ctx.single ctx.batch reached.product.progress.memory world
    reached.radix reached.lookup radixRun
  have bits := (ConstructedGoldClassicalLinearStoppingBound.canonical ctx memory world prior reached work progress computed).2
  have small : reached.context.input.config.bits.val ≤ 20 := by
    rw [bits]
    decide +kernel
  exact NativeLookupCheckedMessageBounds.domain _ _
    (NativeGoldRadixFullExtension.requests_small_bounded reached.context.input.config reached.radix.requests radix.2.2.2.2.1 small)

/-- The registry source list of the final radix lookup fits one frame. -/
theorem registryFits : ∀ sources : Vector NativeCanonicalLookupWire.Source,
    (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row
      (lookupContext reached.context reached.radix).registry.val) world).run.1 = some sources.val →
      (NativeCanonicalLookupWire.sourcesCodec.encode sources).length < TranscriptFrame.lengthLimit := by
  intro sources found
  have spec := (NativeGoldRadixLayout.initialized_standard ctx memory world prior reached work progress computed).2.1
  have digits := ConstructedGoldPbsRadixLookup.digits ctx memory world prior reached work progress computed
  have count := NativeCanonicalMessageBounds.contexts_length _ _ world sources.val found
  have registry : (lookupContext reached.context reached.radix).registry.val.length = 27 := by
    change reached.radix.assembly.registry.val.length = 27
    rw [spec.registryCount,digits]
  have header := NativeUsizeMessage.encode_length (⟨sources.val.length,sources.property⟩ : NativeUsizeMessage.Usize)
  have body := CheckedPcsMetadataSize.flatMap_length_le
    (fun pair : NativeCanonicalLookupWire.Source => List.ofFn pair.1 ++ List.ofFn pair.2) sources.val 128 (by
      intro pair _
      simp only [List.length_append,List.length_ofFn]
      exact le_rfl)
  rw [NativeCanonicalLookupWire.sources_encode,List.length_append]
  rw [count,registry] at body
  exact lt_of_le_of_lt (show _ ≤ 9+128*27 by omega) (by decide +kernel : 9+128*27 < TranscriptFrame.lengthLimit)

/-- The radix requests are a request rebuild, under the `retain` policy. -/
theorem rebuilt : ∃ (policy : NativeSharedLookupValues.Policy) (requests : Vector NativeLookupRequestWire.Request),
    LookupRequestRebuild.rebuild policy requests = some (lookupContext reached.context reached.radix).requests := by
  have radixRun := radix_run ctx memory world prior reached work progress computed
  have radix := NativeGoldRadixProgram.program_origin reached.context ctx.single ctx.batch reached.product.progress.memory world
    reached.radix reached.lookup radixRun
  exact ⟨.retain,reached.radix.requests,requests_rebuilt reached.context.input.config reached.radix.requests radix.2.2.2.2.1⟩

/-- The final radix lookup context is the constructed lookup context of its
own registry roots for the final-coefficient stage. -/
theorem context_eq : ∃ roots : Vector Digest,
    ConstructedGoldNativeLookupContext.context ctx.bundle .finalCoefficients roots
      (lookupContext reached.context reached.radix) = lookupContext reached.context reached.radix := by
  have roles := (ConstructedGoldClassicalLookupSourceRoles.initialized_standard ctx memory world prior reached work progress computed).2
  have sameHelper := ConstructedGoldPbsRadixLookup.same_helper ctx memory world prior reached work progress computed
  let roots : Vector Digest := ⟨reached.radix.assembly.registry.val.map (fun oracle => oracle.root),by
    rw [List.length_map]
    exact reached.radix.assembly.registry.property⟩
  have registry : ConstructedGoldNativeLookupContext.registry ctx.bundle .finalCoefficients roots =
      (lookupContext reached.context reached.radix).registry := by
    apply Subtype.ext
    change (reached.radix.assembly.registry.val.map (fun oracle => oracle.root)).map
      (fun root => (⟨parameters ctx.bundle .finalCoefficients,root⟩ : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)) =
        reached.radix.assembly.registry.val
    rw [List.map_map]
    conv_rhs => rw [← List.map_id reached.radix.assembly.registry.val]
    apply List.map_congr_left
    intro oracle member
    have same := roles oracle member
    cases oracle
    cases same
    rfl
  have helper : parameters ctx.bundle (ConstructedGoldNativeLookupContext.helperStage .finalCoefficients) =
      (lookupContext reached.context reached.radix).helper := sameHelper.symm
  refine ⟨roots,?_⟩
  unfold ConstructedGoldNativeLookupContext.context
  rw [registry,helper]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupRunFacts
