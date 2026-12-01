module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperTerminals
public import FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames
public import FormalProof4FHE.HasteBoots.HelperOpeningLifetimeWitness
public import FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst
@[expose] public section

/-! Successful actual lookup execution supplies helper acceptance, sampling,
parsing and framing. Each original checked sum equals the original decoder
MLE or has real single-opening PCS event coverage on its unchanged runtime. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues
open ClassicalGoldRoleBundle (Bundle Stage parameters roleIndex)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

def Covered {A : Type} (bundle : Bundle) (stage : Stage) (program : Program A) (world : World) (dummy : Digest)
    (runtime : NativeGoldPcsExecution.Context) : Prop :=
  ∃ same : runtime.parameters = parameters bundle stage,
    AcceptedSingleProgramCoverage.Covered program world dummy runtime (ConstructedGoldNativeHelperOpening.actualOrigin bundle stage runtime same)
      (ConstructedGoldArithmeticCalibration.radius stage)

def Outcome {A Memory : Type} (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (ctx : NativeGoldHelperVerification.Context (Vector Opening)) (world : World) (program : Program A) (dummy : Digest)
    (checked : NativeSharedLookupGuard.Checked) (receipt : NativeGoldHelperVerification.Receipt Memory)
    (terminal : ConstructedGoldNativeHelperOpening.Terminal bundle stage
      (NativeGoldHelperVerification.context ctx.tables ctx.helper ctx.fieldFuel receipt.before receipt.call)) : Prop :=
  NativeFieldWire.goldExtensionValue checked.sumClaim.expected = ExtensionQuery.evaluate _ terminal.pointValue
      (ConstructedGoldNativeHelperOpening.scalar bundle stage helper dummy
        (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) receipt.call.root (run program world).run.2) ∨
    Covered bundle stage program world dummy (NativeGoldHelperVerification.context ctx.tables ctx.helper ctx.fieldFuel receipt.before receipt.call)

def Verified {A Memory : Type} (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (ctx : NativeGoldHelperVerification.Context (Vector Opening)) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (program : Program A) (dummy : Digest) (checked : NativeSharedLookupGuard.Checked) : Prop :=
  ∃ receipt : NativeGoldHelperVerification.Receipt Memory,
    lookup.helpers.receipts[checked.ordinal]? = some receipt ∧ receipt ∈ lookup.helpers.receipts ∧
    ctx.proof.roots.val[checked.ordinal]? = some receipt.call.root ∧
    ctx.proof.helperOpenings.val[checked.ordinal]? = some receipt.call.opening ∧
    ∃ terminal : ConstructedGoldNativeHelperOpening.Terminal bundle stage
        (NativeGoldHelperVerification.context ctx.tables ctx.helper ctx.fieldFuel receipt.before receipt.call),
      List.ofFn terminal.point = lookup.body.terminal.point ∧ terminal.value = checked.helper ∧
      NativeFieldWire.goldExtensionValue checked.sumClaim.expected = NativeFieldWire.goldExtensionValue terminal.value ∧
      Outcome bundle stage helper ctx world program dummy checked receipt terminal

def Values {A Memory : Type} (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (ctx : NativeGoldHelperVerification.Context (Vector Opening)) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (program : Program A) (dummy : Digest) : Prop :=
  ctx.helper = parameters bundle stage ∧ ∀ checked ∈ lookup.body.terminal.checked,
    Verified bundle stage helper ctx world lookup program dummy checked

theorem checked_value {A Memory : Type} (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (program : Program A) (dummy : Digest) (ctx : NativeGoldHelperVerification.Context (Vector Opening))
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (sources : NativeSharedSourceClaims.Progress) (after : NativeDeferredBatchVerification.Progress Memory)
    (computed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.1.phase =
      .batches lookup sources (.verification (.done after)))
    (same : ctx.helper = parameters bundle stage)
    (observed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (frames : NativeGoldHelperReceiptFrames.Valid ctx.tables ctx.helper ctx.fieldFuel lookup.helpers)
    (checked : NativeSharedLookupGuard.Checked) (member : checked ∈ lookup.body.terminal.checked) :
    Verified bundle stage helper ctx world lookup program dummy checked := by
  obtain ⟨receipt,atReceipt,receiptMember,root,opening,terminal,pointList,value,matched⟩ :=
    OriginalGoldLookupHelperTerminals.checked_terminal bundle stage ctx single batch memory world lookup sources after computed same checked member
  have helpers := OpeningReceiptProofSource.helper_execution ctx single batch memory world lookup sources after computed
  have nativeChecked := (NativeGoldHelperVerification.helpers_receipts ctx single memory world lookup.body lookup.plan (.done lookup.helpers)
    helpers receipt receiptMember).1
  let runtime := NativeGoldHelperVerification.context ctx.tables ctx.helper ctx.fieldFuel receipt.before receipt.call
  have preparation := (NativeGoldPcsProgram.completed_origin runtime single ctx.workerFuel receipt.memory world receipt.work receipt.completion nativeChecked.1).prepared
  have framed := (frames.2 receipt receiptMember).1
  have fits := (frames.2 receipt receiptMember).2
  have accepted := HelperOpeningLifetimeWitness.accepted ctx single memory world lookup.body lookup.plan (.done lookup.helpers)
    helpers receipt receiptMember framed (run program world).run.2
    ((NativeGoldLookupVerification.program_helpers ctx single batch memory world).trans observed)
  obtain ⟨sample,⟨sampler⟩⟩ := SingleOpeningSamplingReceipt.ofPreparation runtime world receipt.work preparation
  obtain ⟨before,parent,valid,metadataFits⟩ := framed
  obtain ⟨contextDigest,_,parsed,_,_⟩ := SingleOpeningPreparedChallenge.prepared_link sampler preparation before parent valid metadataFits fits
  have outcome := ConstructedGoldNativeHelperOpening.terminal_truth_or_covered bundle stage helper runtime same program dummy world
    receipt.work preparation terminal sampler single ctx.workerFuel receipt.memory _ parsed fits accepted
  refine ⟨receipt,atReceipt,receiptMember,root,opening,terminal,pointList,value,matched,?_⟩
  rcases outcome with correct | covered
  · exact Or.inl (matched.trans correct)
  · exact Or.inr ⟨same,covered⟩

theorem all_values {A Memory : Type} (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (program : Program A) (dummy : Digest) (ctx : NativeGoldHelperVerification.Context (Vector Opening))
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (sources : NativeSharedSourceClaims.Progress) (after : NativeDeferredBatchVerification.Progress Memory)
    (computed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.1.phase =
      .batches lookup sources (.verification (.done after)))
    (same : ctx.helper = parameters bundle stage)
    (observed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (small : NativeLookupCheckedMessageBounds.Small ctx.requests)
    (count : ctx.registry.val.length ≤ 2^21) : Values bundle stage helper ctx world lookup program dummy := by
  have bounds : ctx.helper.width.val ≤ 4 ∧ ctx.helper.numVariables.val ≤ 21 := by
    rw [same]
    exact ⟨ClassicalGoldParameterBounds.stage_width bundle stage,ClassicalGoldParameterBounds.stage_arity bundle stage⟩
  have frames := NativeGoldHelperReceiptFrames.completed ctx single batch memory world lookup sources after computed framed small count bounds.1 bounds.2
  exact ⟨same,fun checked member => checked_value bundle stage helper program dummy ctx single batch memory world lookup sources after computed
    same observed frames checked member⟩

theorem radix {A Memory : Type} (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (dummy : Digest) (program : Program A)
    (ctx : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldRadixProgram.Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory) (after : NativeGoldRadixProgram.Completed Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (finished : NativeGoldRadixProgram.completion result = some after)
    (observed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (same : ctx.input.helper = parameters bundle stage)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (bits : ctx.input.config.bits.val ≤ 20)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21) :
    Values bundle stage helper (NativeGoldRadixProgram.lookupContext ctx reached) world after.prepared program dummy := by
  have original := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  have bound := NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world reached.bound original.1
  have geometry := NativeGoldRadixBinding.geometry_spec ctx.input reached.bound.geometry bound.1
  have digits := (NativeGoldPbsDigits.count_spec _ _ _ _ geometry.1).choose_spec.2.2
  have assembled := NativeGoldRadixConstruction.assemble_spec ctx.input reached.bound ctx.proof.borrowRoots reached.assembly original.2.1
  have count : reached.assembly.registry.val.length ≤ 2^21 := by
    rw [assembled.2.2.2.1,List.length_append,geometry.2.1,assembled.2.1]
    simp only [NativeGoldPbsParameters.publicSources,List.length_map]
    omega
  have small := NativeGoldRadixFullExtension.requests_small_bounded ctx.input.config reached.requests original.2.2.2.2.1 bits
  have parent := NativeTranscriptFraming.of_extension framed
    (NativeGoldRadixPrefixExtension.linear ctx single batch memory world reached result computed source)
  have phase := (congrArg NativeGoldLookupVerification.Outcome.phase original.2.2.2.2.2).trans
    (NativeGoldRadixProgram.completion_spec result after finished)
  exact all_values bundle stage helper program dummy (NativeGoldRadixProgram.lookupContext ctx reached) single batch reached.linear.memory world
    after.prepared after.sources after.batches phase same
    ((NativeGoldRadixFirstRead.lookup_log ctx single batch memory world reached result computed).trans observed) parent small count

def OutcomeAtCut {A Memory : Type} (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (ctx : NativeGoldHelperVerification.Context (Vector Opening)) (world : World) (program : Program A) (dummy : Digest)
    {input : InputIndexedOracle.Input} (first : ProgramFirstStreamRead.First program world input)
    (checked : NativeSharedLookupGuard.Checked) (receipt : NativeGoldHelperVerification.Receipt Memory)
    (terminal : ConstructedGoldNativeHelperOpening.Terminal bundle stage
      (NativeGoldHelperVerification.context ctx.tables ctx.helper ctx.fieldFuel receipt.before receipt.call)) : Prop :=
  NativeFieldWire.goldExtensionValue checked.sumClaim.expected = ExtensionQuery.evaluate _ terminal.pointValue
      (ConstructedGoldNativeHelperOpening.scalar bundle stage helper dummy
        (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) receipt.call.root
        (OracleProgram.runPrefix first.position program world).run.2) ∨
    Covered bundle stage program world dummy (NativeGoldHelperVerification.context ctx.tables ctx.helper ctx.fieldFuel receipt.before receipt.call)

def VerifiedAtFirst {A Memory : Type} (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (ctx : NativeGoldHelperVerification.Context (Vector Opening)) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (program : Program A) (dummy : Digest) (checked : NativeSharedLookupGuard.Checked) : Prop :=
  ∃ receipt : NativeGoldHelperVerification.Receipt Memory,
    lookup.helpers.receipts[checked.ordinal]? = some receipt ∧ receipt ∈ lookup.helpers.receipts ∧
    ctx.proof.roots.val[checked.ordinal]? = some receipt.call.root ∧
    ctx.proof.helperOpenings.val[checked.ordinal]? = some receipt.call.opening ∧
    ∃ terminal : ConstructedGoldNativeHelperOpening.Terminal bundle stage
        (NativeGoldHelperVerification.context ctx.tables ctx.helper ctx.fieldFuel receipt.before receipt.call),
      List.ofFn terminal.point = lookup.body.terminal.point ∧ terminal.value = checked.helper ∧
      NativeFieldWire.goldExtensionValue checked.sumClaim.expected = NativeFieldWire.goldExtensionValue terminal.value ∧
      Outcome bundle stage helper ctx world program dummy checked receipt terminal ∧
      ∀ entry ∈ lookup.body.machine.completed,
        ∀ first : ProgramFirstStreamRead.First program world entry.coefficients.phase.pending.input,
          OutcomeAtCut bundle stage helper ctx world program dummy first checked receipt terminal

theorem verified_upgrade {A Memory : Type} (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (ctx : NativeGoldHelperVerification.Context (Vector Opening)) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (program : Program A) (dummy : Digest)
    (cuts : ConstructedGoldClassicalHelperAtFirst.DecoderCuts program world ctx.helper ctx.proof.roots.val lookup.body bundle stage)
    (checked : NativeSharedLookupGuard.Checked) (verified : Verified bundle stage helper ctx world lookup program dummy checked) :
    VerifiedAtFirst bundle stage helper ctx world lookup program dummy checked := by
  obtain ⟨same,digest,computed,_,entries⟩ := cuts
  obtain ⟨receipt,atReceipt,member,root,opening,terminal,pointList,value,matched,outcome⟩ := verified
  refine ⟨receipt,atReceipt,member,root,opening,terminal,pointList,value,matched,outcome,?_⟩
  intro entry present first
  have selected := (entries entry present first receipt.call.root (List.mem_of_getElem? root)).1
  rw [same] at computed selected
  rw [GoldContextCollision.context_run] at computed
  have context : digest = InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage)) := (Option.some.inj computed).symm
  rw [context] at selected
  rcases outcome with correct | covered
  · left
    exact correct.trans (congrArg (ExtensionQuery.evaluate _ terminal.pointValue)
      (ConstructedGoldNativeHelperOpening.scalar_at_cut first bundle stage helper _ selected dummy))
  · exact Or.inr covered

def ValuesAtFirst {A Memory : Type} (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (ctx : NativeGoldHelperVerification.Context (Vector Opening)) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (program : Program A) (dummy : Digest) : Prop :=
  ConstructedGoldClassicalHelperAtFirst.DecoderCuts program world ctx.helper ctx.proof.roots.val lookup.body bundle stage ∧
    ctx.helper = parameters bundle stage ∧ ∀ checked ∈ lookup.body.terminal.checked,
      VerifiedAtFirst bundle stage helper ctx world lookup program dummy checked

theorem upgrade {A Memory : Type} (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (ctx : NativeGoldHelperVerification.Context (Vector Opening)) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (program : Program A) (dummy : Digest)
    (cuts : ConstructedGoldClassicalHelperAtFirst.DecoderCuts program world ctx.helper ctx.proof.roots.val lookup.body bundle stage)
    (values : Values bundle stage helper ctx world lookup program dummy) :
    ValuesAtFirst bundle stage helper ctx world lookup program dummy :=
  ⟨cuts,values.1,fun checked member => verified_upgrade bundle stage helper ctx world lookup program dummy cuts checked (values.2 checked member)⟩

end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues
