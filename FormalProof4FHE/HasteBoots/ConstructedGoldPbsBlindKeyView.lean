module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductFrames
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalInitialFrames
@[expose] public section

/-! Source views of the bootstrapping-key openings of the first (Hadamard)
relation of the calibrated native Goldilocks PBS verifier. The relation opens
33 sources by single-PCS calls; source `2*slot+1` is root number `slot` of
the bootstrapping key.

Claimed: in an accepted standard-entry run, the Hadamard relation's log is
part of the run's log (`relation_observed`), and the opening of key source
`slot` has a rectangular source view in every truthful history containing the
run's observations, unless that history is root-family `Bad` (`key_view`).
Framing of the opening is proved, not assumed.

Not claimed: any probability bound; views of the 17 evaluation sources; any
statement about rejected runs or about the contents of the opened tables. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindKeyView
open ConstructedGoldClassicalStandardEntry (original program)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPbsParameters (retained)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- The log of the Hadamard relation of an accepted key-switch entry run is
part of the log of the whole run. -/
theorem relation_observed {Memory : Type} (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (result : NativeGoldKeySwitchProgram.Outcome Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 = .verification prior result) :
    (run (NativeGoldRelationVerification.program prior.prior.prior.built.context ctx.monomial.accumulator.radix.ntt.single memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.2 := by
  let first := ctx.monomial.accumulator.radix.ntt
  let before := prior.prior.prior
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin ctx.monomial memory world prior.prior prior.context _ actual.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin ctx.monomial.accumulator memory world before prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have radix := ConstructedGoldClassicalRadixEntry.program_origin ctx.monomial.accumulator.radix memory world before prior.prior.shape
    prior.prior.ntt (.done prior.prior.radix) accumulator.1
  have ntt := ConstructedGoldClassicalNttEntry.program_origin first memory world before prior.prior.shape (.done prior.prior.ntt) radix.1
  have construction := ConstructedGoldClassicalPbsEntry.program_origin first.bundle first.id first.lutStep first.repetitions first.binary first.switching
    first.statement first.proof first.runtime first.single memory world before.profile _ ntt.1
  have outer := NativeGoldClassicalPbsEntry.program_origin before.profile (retained first.bundle)
    (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching)
    first.statement first.proof first.runtime first.single memory world before.parent before.inputs _ construction.2
  have inner := NativeGoldPbsHadamardEntry.program_origin (retained first.bundle) _ first.statement first.proof.payload
    (NativeGoldClassicalPbsEntry.execution first.runtime before.parent) first.single memory world before.binding before.keys before.built _ outer.2.2.2.2.2.2.2
  obtain ⟨length,digits,decomposed,nttCount,radixCount,constructed⟩ := inner.2.1
  have native : (run (NativeGoldRelationVerification.program before.built.context first.single memory) world).run.2.Sublist
      (run (NativeGoldClassicalPbsEntry.program before.profile (retained first.bundle)
        (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching)
        first.statement first.proof first.runtime first.single memory) world).run.2 := by
    have trace : (run (NativeGoldClassicalPbsEntry.program before.profile (retained first.bundle)
        (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching)
        first.statement first.proof first.runtime first.single memory) world).run.2 =
        (run (NativeGoldProfileParent.identifier before.profile) world).run.2 ++
        ((run (NativeGoldProfileParent.start before.profile) world).run.2 ++
        ((run (NativeGoldPbsValidation.validate (retained first.bundle)
          (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching).inner) world).run.2 ++
        ((run (NativeGoldPbsInnerBinding.start (retained first.bundle)
          (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching).inner
          first.statement first.proof.payload.sources before.parent) world).run.2 ++
        ((run (NativeGoldPbsParameters.publicKey (retained first.bundle 2)
          (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching).inner.br.context
          (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching).inner.br.roots) world).run.2 ++
          (run (NativeGoldRelationVerification.program before.built.context first.single memory) world).run.2)))) := by
      have idAt := congrArg Prod.fst (NativeGoldProfileParent.identifier_exact before.profile world)
      have bindAt := inner.1
      dsimp only [NativeGoldClassicalPbsEntry.execution] at bindAt
      have constructedAt := constructed
      dsimp only [NativeGoldPbsHadamardEntry.input,NativeGoldPbsHadamardEntry.runtime,NativeGoldClassicalPbsEntry.execution] at constructedAt
      simp only [NativeGoldClassicalPbsEntry.program,outer.1,Bool.not_true,Bool.false_eq_true,ite_false,
        OracleProgram.run_bind,ObservationReplay.run_bind,idAt,outer.2.1,outer.2.2.1,ne_eq,not_true_eq_false,or_self,
        outer.2.2.2.1,NativeGoldClassicalPbsEntry.afterParent,outer.2.2.2.2.1,outer.2.2.2.2.2.1,
        decomposed,outer.2.2.2.2.2.2.1,NativeGoldPbsHadamardEntry.program,bindAt,
        NativeGoldPbsHadamardEntry.afterBinding,nttCount,radixCount,inner.2.2.1,constructedAt,
        NativeGoldClassicalPbsEntry.execution,NativeGoldPbsHadamardEntry.input,NativeGoldPbsHadamardEntry.runtime,
        OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    rw [trace]
    exact ((((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
  have constructedIn : (run (NativeGoldClassicalPbsEntry.program before.profile (retained first.bundle)
        (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching)
        first.statement first.proof first.runtime first.single memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalNttEntry.prefixProgram first memory) world).run.2 := by
    simp only [ConstructedGoldClassicalNttEntry.prefixProgram,ConstructedGoldClassicalPbsEntry.program,construction.1,
      OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  have nttIn : (run (ConstructedGoldClassicalNttEntry.prefixProgram first memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalNttEntry.program first memory) world).run.2 := by
    simp only [ConstructedGoldClassicalNttEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  have radixIn : (run (ConstructedGoldClassicalNttEntry.program first memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalRadixEntry.program ctx.monomial.accumulator.radix memory) world).run.2 := by
    simp only [ConstructedGoldClassicalRadixEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  have accumulatorIn : (run (ConstructedGoldClassicalRadixEntry.program ctx.monomial.accumulator.radix memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalAccumulatorEntry.program ctx.monomial.accumulator memory) world).run.2 := by
    simp only [ConstructedGoldClassicalAccumulatorEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  have monomialIn : (run (ConstructedGoldClassicalAccumulatorEntry.program ctx.monomial.accumulator memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalMonomialEntry.program ctx.monomial memory) world).run.2 := by
    simp only [ConstructedGoldClassicalMonomialEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  have switchIn : (run (ConstructedGoldClassicalMonomialEntry.program ctx.monomial memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.2 := by
    simp only [ConstructedGoldClassicalKeySwitchEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  exact native.trans (constructedIn.trans (nttIn.trans (radixIn.trans (accumulatorIn.trans (monomialIn.trans switchIn)))))

/-- The accepted opening of bootstrapping-key source `slot` of the Hadamard
relation has a rectangular source view in every truthful history containing
the verifier's observations, unless that history is root-family `Bad`. -/
theorem key_view {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (program ctx memory) world).run.2.Sublist history) (slot : Fin 16) :
    (∃ (single : NativeGoldPcsExecution.Context) (prepared : NativeGoldPcsWorkers.Prepared)
        (origin : CacheBackedSingleOpening.Origin single),
        single.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
        ctx.binary.roots.val[slot.val]? = some single.root ∧
        Nonempty (SingleOpeningRectangularAcceptance.View dummy single world prepared history origin)) ∨
      NativeRootFamilyLifetime.Bad dummy history := by
  let first := (original ctx).monomial.accumulator.radix.ntt
  let before := prior.prior.prior
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin (original ctx).monomial memory world prior.prior prior.context _ actual.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin (original ctx).monomial.accumulator memory world before prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have radix := ConstructedGoldClassicalRadixEntry.program_origin (original ctx).monomial.accumulator.radix memory world before prior.prior.shape
    prior.prior.ntt (.done prior.prior.radix) accumulator.1
  have ntt := ConstructedGoldClassicalNttEntry.program_origin first memory world before prior.prior.shape (.done prior.prior.ntt) radix.1
  have construction := ConstructedGoldClassicalPbsEntry.program_origin first.bundle first.id first.lutStep first.repetitions first.binary first.switching
    first.statement first.proof first.runtime first.single memory world before.profile _ ntt.1
  have outer := NativeGoldClassicalPbsEntry.program_origin before.profile (retained first.bundle)
    (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching)
    first.statement first.proof first.runtime first.single memory world before.parent before.inputs _ construction.2
  have inner := NativeGoldPbsHadamardEntry.program_origin (retained first.bundle) _ first.statement first.proof.payload
    (NativeGoldClassicalPbsEntry.execution first.runtime before.parent) first.single memory world before.binding before.keys before.built _ outer.2.2.2.2.2.2.2
  obtain ⟨length,digits,decomposed,_,_,constructed⟩ := inner.2.1
  have matched : NativeGoldPbsHadamardEntry.input (retained first.bundle)
      (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching).inner
      first.proof.payload.sources length = ConstructedGoldPbsHadamardContext.input first.bundle 8 first.repetitions
        first.proof.payload.sources.evaluations first.binary.roots :=
    ConstructedGoldPbsHadamardEntry.original_input first.bundle first.lutStep first.repetitions first.binary first.switching
      first.proof.payload.sources length digits decomposed
  rw [matched] at constructed
  have retainedSources := ConstructedGoldPbsHadamardContext.retained_sources first.bundle 8 first.repetitions
    first.proof.payload.sources.evaluations first.binary.roots _ before.built constructed
  have facts := ConstructedGoldClassicalPbsEntry.initialized first.bundle first.id first.lutStep first.repetitions first.binary first.switching
    first.statement first.proof first.runtime first.single memory world before.profile before.parent before.inputs before.binding before.keys before.built
    before.prepared before.machine before.claim before.query before.terminal before.progress ntt.1
  have shape := facts.2.2.2.2.1
  have small : NativeGoldSingleZeroFrameBounds.Small before.built.context.shape := by
    rw [shape]
    unfold NativeGoldSingleZeroFrameBounds.Small
    decide +kernel
  have factors : before.built.context.shape.numFactors.val ≤ 2^21 := by
    rw [shape]
    decide +kernel
  have sources : ∀ source ∈ before.built.context.sources.val,
      source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    intro source member
    rw [retainedSources source member]
    exact ⟨ClassicalGoldParameterBounds.entry_width first.bundle 0,ClassicalGoldParameterBounds.entry_arity first.bundle 0⟩
  have parent : before.built.context.parent = before.binding.parent :=
    (NativeGoldPbsHadamardContext.construct_spec _ _ before.built constructed).2.2.2.2.2.1
  have bound : NativeTranscriptFraming.Framed before.binding.parent :=
    (ConstructedGoldClassicalInitialFrames.initialized (original ctx) memory world prior reached _ computed).2.1
  have digitCount := ConstructedGoldPbsHadamardContext.digits_eight first.bundle first.repetitions
    first.proof.payload.sources.evaluations first.binary.roots _ before.built constructed
  have pairCount := (NativeGoldPbsHadamardContext.construct_spec _ _ before.built constructed).2.1
  obtain ⟨source,found,keyParameters,rootAt⟩ := NativeGoldPbsHadamardContext.original_key _ _ before.built constructed
    ⟨slot.val,by have := slot.isLt; omega⟩
  obtain ⟨receipt,member,_,sourceAt,_,_,checked,log⟩ := NativeGoldRelationAccepted.opening_at_source before.built.context first.single
    memory world before.prepared before.machine before.claim before.query before.terminal before.progress inner.2.2.2
    (2*slot.val+1) source found
  obtain ⟨extension,_,width,arity⟩ := ConstructedGoldPbsProductFrames.relation_frames before.built.context first.single memory world
    before.prepared before.machine before.claim before.query before.terminal before.progress inner.2.2.2 small factors sources receipt member
  rw [parent] at extension
  have framed := ConstructedGoldPbsProductFrames.receipt_framed before.built.context.tables before.built.context.fieldFuel first.single
    before.built.context.workerFuel world receipt checked width arity (NativeTranscriptFraming.of_extension bound extension)
  have inHistory := (log.trans (relation_observed (original ctx) memory world prior _ computed)).trans observed
  have same : receipt.call.source.parameters = (ClassicalGoldRoleBundle.entry ctx.bundle 0).initialized.parameters := by
    rw [sourceAt]
    exact retainedSources source (List.mem_of_getElem? found)
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy
      (receipt.call.context before.built.context.tables before.built.context.fieldFuel receipt.before) world receipt.work
      (AllocatedSingleOpeningOrigin.ofEntry (ClassicalGoldRoleBundle.entry ctx.bundle 0)
        (ClassicalGoldRoleBundle.entry_good ctx.bundle 0) _ same) history first.single before.built.context.workerFuel receipt.memory
      ⟨framed,receipt.completion,receipt.after,checked.1,checked.2,inHistory⟩ truthful with view | bad
  · refine Or.inl ⟨_,_,_,same,?_,view⟩
    change ctx.binary.roots.val[slot.val]? = some receipt.call.source.root
    rw [sourceAt]
    exact rootAt
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindKeyView
