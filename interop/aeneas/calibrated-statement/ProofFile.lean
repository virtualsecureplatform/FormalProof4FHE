namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open Aeneas Aeneas.Std Result statement
open ConstructedGoldPbsExternalPacketCodec

/-- The calibrated accumulator reads four accumulator commitments, the
last coefficient commitment and both decomposition inputs in native order. -/
theorem accumulator_source_slots (pp : NativeGoldPbsParameters.Roles)
    (sources : NativeGoldPbsSetupWire.Sources)
    (a0 : 0 < sources.accumulators.val.length) (a1 : 1 < sources.accumulators.val.length)
    (a2 : 2 < sources.accumulators.val.length) (a3 : 3 < sources.accumulators.val.length)
    (last : 16 < sources.coefficients.val.length) (b0 : 0 < sources.inputs.val.length)
    (b1 : 1 < sources.inputs.val.length) :
    (do let ac ← (List.finRange 4).mapM (ConstructedGoldClassicalAccumulatorEntry.accumulatorFrom pp sources)
        let co ← sources.coefficients.val[16]?
        let left ← sources.inputs.val[0]?
        let right ← sources.inputs.val[1]?
        pure (ac ++ [⟨pp 0,co⟩,⟨pp 3,left⟩,⟨pp 3,right⟩])) =
      some [⟨pp 6,sources.accumulators.val[0]⟩,⟨pp 7,sources.accumulators.val[1]⟩,
        ⟨pp 8,sources.accumulators.val[2]⟩,⟨pp 9,sources.accumulators.val[3]⟩,
        ⟨pp 0,sources.coefficients.val[16]⟩,⟨pp 3,sources.inputs.val[0]⟩,⟨pp 3,sources.inputs.val[1]⟩] := by
  rw [show List.finRange 4 = [0,1,2,3] by decide]
  simp [List.mapM,List.mapM.loop,ConstructedGoldClassicalAccumulatorEntry.accumulatorFrom,
    getElem?_pos,a0,a1,a2,a3,last,b0,b1]

/-- The accumulator builder passes the same ordered source list, initial
words, and final words as the pinned native accumulator call. -/
theorem accumulator_build_source_slots (pp : NativeGoldPbsParameters.Roles)
    (sources : NativeGoldPbsSetupWire.Sources) (n lwe : NativeUsizeMessage.Usize)
    (input : NativeGoldPbsPublicInputs.Output) (built : ConstructedGoldClassicalAccumulatorEntry.Built)
    (computed : ConstructedGoldClassicalAccumulatorEntry.buildFrom pp sources n lwe 8 input = some built)
    (a0 : 0 < sources.accumulators.val.length) (a1 : 1 < sources.accumulators.val.length)
    (a2 : 2 < sources.accumulators.val.length) (a3 : 3 < sources.accumulators.val.length)
    (last : 16 < sources.coefficients.val.length) (b0 : 0 < sources.inputs.val.length)
    (b1 : 1 < sources.inputs.val.length) :
    built.sources.val =
      [⟨pp 6,sources.accumulators.val[0]⟩,⟨pp 7,sources.accumulators.val[1]⟩,
        ⟨pp 8,sources.accumulators.val[2]⟩,⟨pp 9,sources.accumulators.val[3]⟩,
        ⟨pp 0,sources.coefficients.val[16]⟩,⟨pp 3,sources.inputs.val[0]⟩,⟨pp 3,sources.inputs.val[1]⟩] ∧
    built.initial.val = input.initial ∧ built.final = sources.finalAccumulator := by
  have spec := ConstructedGoldClassicalAccumulatorEntry.buildFrom_spec pp sources n lwe 8 input built computed
  obtain ⟨ac,acAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨co,coAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨left,leftAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨right,rightAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ordered,orderedAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨shape,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨initial,_,same⟩ := Option.map_eq_some_iff.mp rest
  have orderedSlots := accumulator_source_slots pp sources a0 a1 a2 a3 last b0 b1
  have coAt' : sources.coefficients.val[16]? = some co := coAt
  rw [acAt,coAt',leftAt,rightAt] at orderedSlots
  have actual := NativeGoldNttRelationData.vector_spec _ _ orderedAt
  have orderedEq := Option.some.inj (show some (ac ++ [⟨pp 0,co⟩,⟨pp 3,left⟩,⟨pp 3,right⟩]) = _ from orderedSlots)
  exact ⟨(congrArg (fun x : ConstructedGoldClassicalAccumulatorEntry.Built => x.sources.val) same).symm.trans
    (actual.trans orderedEq),spec.2.2.2⟩

/-- The accumulator call uses the completed radix transcript and memory,
with the ordered source list and the original public and proof operands. -/
theorem accumulator_handoff_inputs {M : Type}
    (ctx : ConstructedGoldClassicalAccumulatorEntry.Context M)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress M)
    (radix : NativeGoldPbsRadixLoop.Progress M)
    (built : ConstructedGoldClassicalAccumulatorEntry.Built)
    (computed : ConstructedGoldClassicalAccumulatorEntry.build ctx prior = some built) :
    let call := ConstructedGoldClassicalAccumulatorEntry.nativeContext ctx built radix
    ConstructedGoldClassicalAccumulatorEntry.afterRadix ctx (.verification prior shape ntt (.done radix)) =
      OracleProgram.bind (NativeGoldAccumulatorProgram.program call ctx.radix.ntt.batch radix.memory)
        (fun result => .pure (.verification prior shape ntt radix built result)) ∧
    call.parent = radix.parent ∧
    NativeGoldAccumulatorWire.construct
      (ConstructedGoldClassicalAccumulatorEntry.setup ctx).config.n
      (ConstructedGoldClassicalAccumulatorEntry.setup ctx).config.lwe = some call.shape ∧
    call.initial.val = prior.inputs.initial ∧
    call.final = ctx.radix.ntt.proof.payload.sources.finalAccumulator ∧
    call.proof = ctx.proof ∧
    call.sources.val.map NativeSharedLookupParent.Oracle.parameters =
      [ConstructedGoldClassicalAccumulatorEntry.parameters ctx 6,
        ConstructedGoldClassicalAccumulatorEntry.parameters ctx 7,
        ConstructedGoldClassicalAccumulatorEntry.parameters ctx 8,
        ConstructedGoldClassicalAccumulatorEntry.parameters ctx 9,
        ConstructedGoldClassicalAccumulatorEntry.parameters ctx 0,
        ConstructedGoldClassicalAccumulatorEntry.parameters ctx 3,
        ConstructedGoldClassicalAccumulatorEntry.parameters ctx 3] := by
  have objects := ConstructedGoldClassicalAccumulatorEntry.build_spec ctx prior built computed
  refine ⟨?_, rfl, objects.2.2.1, objects.2.2.2.1, objects.2.2.2.2, rfl,
    ConstructedGoldClassicalAccumulatorEntry.build_parameters ctx prior built computed⟩
  simp only [ConstructedGoldClassicalAccumulatorEntry.afterRadix, computed]

/-- The accumulator starts after both radix children in native order.
The verifier passes their ending transcript and memory to the accumulator
and appends only the accumulator's observations at the handoff. -/
theorem accumulator_starts_after_two_radix_children {M : Type}
    (ctx : ConstructedGoldClassicalAccumulatorEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress M) (radix : NativeGoldPbsRadixLoop.Progress M)
    (built : ConstructedGoldClassicalAccumulatorEntry.Built)
    (verified : (OracleProgram.run (ConstructedGoldClassicalRadixEntry.program ctx.radix memory) world).run.1 =
      .verification prior shape ntt (.done radix))
    (constructed : ConstructedGoldClassicalAccumulatorEntry.build ctx prior = some built) :
    let child := (OracleProgram.run (NativeGoldAccumulatorProgram.program
      (ConstructedGoldClassicalAccumulatorEntry.nativeContext ctx built radix) ctx.radix.ntt.batch radix.memory) world).run
    radix.receipts.map (fun receipt => receipt.call.half) = [0, 1] ∧
    (OracleProgram.run (ConstructedGoldClassicalAccumulatorEntry.program ctx memory) world).run =
      (.verification prior shape ntt radix built child.1,
        (OracleProgram.run (ConstructedGoldClassicalRadixEntry.program ctx.radix memory) world).run.2 ++ child.2) := by
  have receipts := ConstructedGoldClassicalRadixEntry.initialized ctx.radix memory world prior shape ntt radix verified
  refine ⟨receipts.2.1, ?_⟩
  simp only [ConstructedGoldClassicalAccumulatorEntry.program, OracleProgram.run_bind, ObservationReplay.run_bind,
    verified, ConstructedGoldClassicalAccumulatorEntry.afterRadix, constructed, OracleProgram.run,
    CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- The monomial call continues from the accumulator's ending state and
appends its observations to those of the accumulator and its predecessors. -/
theorem monomial_starts_after_accumulator {M : Type}
    (ctx : ConstructedGoldClassicalMonomialEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalMonomialEntry.Prefix M)
    (call : NativeGoldMonomialPreparation.Context)
    (verified : (OracleProgram.run
      (ConstructedGoldClassicalAccumulatorEntry.program ctx.accumulator memory) world).run.1 = prior.outcome)
    (constructed : ConstructedGoldClassicalMonomialEntry.nativeContext ctx prior = some call) :
    let child := (OracleProgram.run (NativeGoldMonomialProgram.program call ctx.accumulator.radix.ntt.batch
      ctx.accumulator.radix.ntt.single prior.progress.memory) world).run
    call.parent = prior.progress.parent ∧
    (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program ctx memory) world).run =
      (.verification prior call child.1,
        (OracleProgram.run (ConstructedGoldClassicalAccumulatorEntry.program ctx.accumulator memory) world).run.2 ++
          child.2) := by
  have operands := ConstructedGoldClassicalMonomialEntry.nativeContext_spec ctx prior call constructed
  refine ⟨operands.2.1, ?_⟩
  cases prior
  simp only [ConstructedGoldClassicalMonomialEntry.program, OracleProgram.run_bind, ObservationReplay.run_bind,
    verified, ConstructedGoldClassicalMonomialEntry.Prefix.outcome,
    ConstructedGoldClassicalMonomialEntry.afterAccumulator, constructed, OracleProgram.run,
    CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- Key-switch verification starts with the transcript and memory left
by the monomial verification and appends its observations to that prefix. -/
theorem key_switch_starts_after_monomial {M : Type}
    (ctx : ConstructedGoldClassicalKeySwitchEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (verified : (OracleProgram.run
      (ConstructedGoldClassicalMonomialEntry.program ctx.monomial memory) world).run.1 = prior.outcome) :
    let call := ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior
    let previous := ctx.monomial.accumulator.radix.ntt
    let child := (OracleProgram.run
      (NativeGoldKeySwitchProgram.program call previous.single previous.batch prior.progress.memory) world).run
    call.front.parent = prior.progress.parent ∧
    (OracleProgram.run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run =
      (.verification prior child.1,
        (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program ctx.monomial memory) world).run.2 ++ child.2) := by
  refine ⟨rfl, ?_⟩
  cases prior
  simp only [ConstructedGoldClassicalKeySwitchEntry.program, OracleProgram.run_bind, ObservationReplay.run_bind,
    verified, ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome,
    ConstructedGoldClassicalKeySwitchEntry.afterMonomial, OracleProgram.run,
    CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- Once monomial verification succeeds, the modeled accepting verdict
is exactly completion of the key-switch extraction on its ending state. -/
theorem standard_acceptance_after_monomial {M : Type}
    (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (verified : (OracleProgram.run
      (ConstructedGoldClassicalMonomialEntry.program
        (ConstructedGoldClassicalStandardEntry.original ctx).monomial memory) world).run.1 = prior.outcome) :
    let original := ConstructedGoldClassicalStandardEntry.original ctx
    let inputs := original.monomial.accumulator.radix.ntt
    ConstructedGoldPbsExperiment.Accepted ctx memory world ↔
      ∃ reached work progress,
        (OracleProgram.run (NativeGoldKeySwitchProgram.program
          (ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior) inputs.single inputs.batch
          prior.progress.memory) world).run.1 =
            .verification reached (.verification work (.done progress)) := by
  have handoff := key_switch_starts_after_monomial (ConstructedGoldClassicalStandardEntry.original ctx)
    memory world prior verified
  have result := congrArg Prod.fst handoff.2
  simp only [ConstructedGoldPbsExperiment.Accepted, ConstructedGoldClassicalStandardEntry.program, result]
  constructor
  · rintro ⟨_,reached,work,progress,accepted⟩
    injection accepted with _ terminal
    exact ⟨reached,work,progress,terminal⟩
  · rintro ⟨reached,work,progress,accepted⟩
    exact ⟨prior,reached,work,progress,by rw [accepted]⟩

/-- A completed key-switch radix lookup passes its ending transcript and
memory into the final extraction. Its observations follow the product and
radix observations even when the extraction rejects. -/
theorem key_switch_extraction_handoff {M : Type}
    (ctx : NativeGoldKeySwitchProgram.Context) (single : NativeGoldPcsProgram.Scheduler M)
    (batch : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (reached : NativeGoldKeySwitchProgram.Reached M)
    (product : (OracleProgram.run (NativeGoldKeySwitchPrefix.program ctx.front single batch memory) world).run.1 =
      reached.product.outcome)
    (constructed : NativeGoldKeySwitchProgram.radixContext ctx reached.product = some reached.context)
    (radix : (OracleProgram.run (NativeGoldRadixProgram.program
      reached.context single batch reached.product.progress.memory) world).run.1 = .lookup reached.radix reached.lookup)
    (completed : NativeGoldRadixProgram.completion reached.lookup = some reached.completed) :
    let extraction := NativeGoldKeySwitchProgram.extractionContext ctx reached
    let final := (OracleProgram.run
      (NativeGoldKeySwitchExtraction.program extraction single reached.completed.batches.memory) world).run
    extraction.parent = reached.completed.batches.parent ∧
    (OracleProgram.run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run =
      (.verification reached final.1,
        (OracleProgram.run (NativeGoldKeySwitchPrefix.program ctx.front single batch memory) world).run.2 ++
        ((OracleProgram.run (NativeGoldRadixProgram.program
          reached.context single batch reached.product.progress.memory) world).run.2 ++ final.2)) := by
  refine ⟨rfl, ?_⟩
  simp only [NativeGoldKeySwitchProgram.program, OracleProgram.run_bind, ObservationReplay.run_bind,
    product, NativeGoldKeySwitchProgram.Product.outcome, NativeGoldKeySwitchProgram.afterPrefix,
    constructed, radix, NativeGoldKeySwitchProgram.afterRadix_run ctx single world reached completed]

/-- Once the key-switch inputs and radix handoff are established, the
standard verifier returns the final extraction outcome. -/
theorem standard_key_switch_extraction_outcome {M : Type}
    (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M)
    (verified : (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program
      (ConstructedGoldClassicalStandardEntry.original ctx).monomial memory) world).run.1 = prior.outcome) :
    let keySwitch := ConstructedGoldClassicalKeySwitchEntry.nativeContext
      (ConstructedGoldClassicalStandardEntry.original ctx) prior
    (OracleProgram.run (NativeGoldKeySwitchPrefix.program keySwitch.front ctx.single ctx.batch
      prior.progress.memory) world).run.1 = reached.product.outcome →
    NativeGoldKeySwitchProgram.radixContext keySwitch reached.product = some reached.context →
    (OracleProgram.run (NativeGoldRadixProgram.program reached.context ctx.single ctx.batch
      reached.product.progress.memory) world).run.1 = .lookup reached.radix reached.lookup →
    NativeGoldRadixProgram.completion reached.lookup = some reached.completed →
    ∀ outcome : NativeGoldKeySwitchExtraction.Outcome M,
      (OracleProgram.run (NativeGoldKeySwitchExtraction.program
        (NativeGoldKeySwitchProgram.extractionContext keySwitch reached) ctx.single
        reached.completed.batches.memory) world).run.1 = outcome →
      (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
        .verification prior (.verification reached outcome) := by
  intro keySwitch product constructed radix completed outcome extraction
  have final := key_switch_extraction_handoff keySwitch ctx.single ctx.batch prior.progress.memory world
    reached product constructed radix completed
  have keyOutcome := congrArg Prod.fst final.2
  simp only [extraction] at keyOutcome
  have standard := key_switch_starts_after_monomial
    (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior verified
  have standardOutcome := congrArg Prod.fst standard.2
  change (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
    .verification prior (OracleProgram.run (NativeGoldKeySwitchProgram.program
      keySwitch ctx.single ctx.batch prior.progress.memory) world).run.1 at standardOutcome
  exact standardOutcome.trans (congrArg (ConstructedGoldClassicalKeySwitchEntry.Outcome.verification prior) keyOutcome)

/-- An accepting verifier execution reaches the sole final key-switch
opening on the original extraction value and proof. -/
theorem standard_final_opening_receipt {M : Type}
    (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (work : NativeGoldKeySwitchExtraction.Work)
    (progress : NativeGoldRelationOpenings.Progress M)
    (accepted : (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    let original := ConstructedGoldClassicalStandardEntry.original ctx
    let keySwitch := ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior
    let extraction := NativeGoldKeySwitchProgram.extractionContext keySwitch reached
    ∃ receipt : NativeGoldRelationOpenings.Receipt M,
      progress.receipts = [receipt] ∧
      receipt.call = ⟨0, work.terminal.source, work.terminal.query,
        ctx.keySwitchProof.extraction.value, ctx.keySwitchProof.extraction.opening⟩ ∧
      ctx.keySwitchProof.coefficients.val[13]? = some receipt.call.source.root ∧
      receipt.call.source.parameters = ConstructedGoldClassicalAccumulatorEntry.parameters
        original.monomial.accumulator 11 ∧
      receipt.call.query.models = work.claim.query ∧
      NativeGoldRelationOpenings.Checked extraction.tables extraction.fieldFuel ctx.single
        extraction.workerFuel world receipt ∧
      (OracleProgram.run (NativeGoldPcsProgram.program
        (receipt.call.context extraction.tables extraction.fieldFuel receipt.before) ctx.single
        extraction.workerFuel receipt.memory) world).run.2.Sublist
          (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2 := by
  have stages := ConstructedGoldClassicalKeySwitchEntry.program_origin
    (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior _ accepted
  have keySwitch := NativeGoldKeySwitchProgram.program_origin
    (ConstructedGoldClassicalKeySwitchEntry.nativeContext (ConstructedGoldClassicalStandardEntry.original ctx) prior)
    ctx.single ctx.batch prior.progress.memory world reached _ stages.2
  obtain ⟨receipt,receipts,call,checked,observed⟩ :=
    NativeGoldKeySwitchExtraction.initialized_opening_receipt _ ctx.single _ world work progress keySwitch.extraction
  have origin := NativeGoldKeySwitchExtraction.program_origin
    _ ctx.single _ world work (.done progress) keySwitch.extraction
  have terminal := NativeGoldKeySwitchExtraction.prepare_spec _ _ _ _ origin.terminal
  refine ⟨receipt,receipts,call,?_,?_,?_,checked,?_⟩
  · have digits := ConstructedGoldPbsIncrementSplit.standard_digits
      ctx memory world prior reached work progress accepted
    rw [call, ← digits]
    exact terminal.2.2.2.2.2
  · rw [call]
    exact terminal.2.2.2.2.1
  · rw [call]
    exact terminal.2.2.2.1
  · have handoff := key_switch_starts_after_monomial (ConstructedGoldClassicalStandardEntry.original ctx)
      memory world prior stages.1
    have observedKeySwitch := NativeGoldKeySwitchProgram.program_observations
      (ConstructedGoldClassicalKeySwitchEntry.nativeContext (ConstructedGoldClassicalStandardEntry.original ctx) prior)
      (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix.ntt.single
      (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix.ntt.batch
      prior.progress.memory world reached _ stages.2
    have observedStandard := congrArg Prod.snd handoff.2
    dsimp only at observedStandard ⊢
    rw [ConstructedGoldClassicalStandardEntry.program, observedStandard, observedKeySwitch]
    exact ((observed.trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)

/-- The extracted guard admits exactly fourteen coefficient and
evaluation commitments for the calibrated thirteen digits. -/
theorem native_key_switch_source_counts {Root : Type} (co ev : Slice Root) :
    statement.wrong_key_switch_counts co ev 13#usize = ok false ↔
      co.val.length = 14 ∧ ev.val.length = 14 := by
  obtain ⟨n, add, value⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := 13#usize) (y := 1#usize) (by scalar_tac))
  have count : n.val = 14 := value
  have lengthEq (s : Slice Root) : Slice.len s = n ↔ s.val.length = 14 := by
    constructor
    · intro equal
      simpa only [Slice.len_val, count] using congrArg UScalar.val equal
    · intro equal
      apply UScalar.eq_of_val_eq
      simpa only [Slice.len_val, count] using equal
  by_cases coefficientCount : co.val.length = 14 <;>
    by_cases evaluationCount : ev.val.length = 14 <;>
    simp [statement.wrong_key_switch_counts, *]

/-- The Rust private-source guard and the verifier model agree on the
same typed coefficient and evaluation vectors. -/
theorem native_key_switch_binding_counts_match (input : NativeGoldKeySwitchWire.Input)
    {Root : Type} (co ev : Slice Root)
    (coefficients : co.val.length = input.proof.coefficients.val.length)
    (evaluations : ev.val.length = input.proof.evaluations.val.length) :
    statement.wrong_key_switch_counts co ev 13#usize = ok false ↔
      NativeGoldKeySwitchWire.privateCounts input 13 = true := by
  rw [native_key_switch_source_counts, coefficients, evaluations]
  simp [NativeGoldKeySwitchWire.privateCounts]

/-- A failed Rust private-source guard stops key-switch verification after
preflight, before collecting the binding contexts or opening a commitment. -/
theorem native_key_switch_binding_count_rejection {Root M : Type}
    (ctx : NativeGoldKeySwitchProgram.Context) (co ev : Slice Root)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World)
    (coefficients : co.val.length = ctx.front.input.proof.coefficients.val.length)
    (evaluations : ev.val.length = ctx.front.input.proof.evaluations.val.length)
    (ready : (OracleProgram.run (NativeGoldKeySwitchBinding.preflight ctx.front.input) world).run.1 = some 13)
    (digits : NativeGoldKeySwitchWire.digits ctx.front.input.key.config = some 13)
    (rejected : statement.wrong_key_switch_counts co ev 13#usize ≠ ok false) :
    (OracleProgram.run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run =
      (.front .bindingRejected,
        (OracleProgram.run (NativeGoldKeySwitchBinding.preflight ctx.front.input) world).run.2) := by
  have wrong : NativeGoldKeySwitchWire.privateCounts ctx.front.input 13 = false :=
    Bool.eq_false_of_not_eq_true fun h => rejected
      ((native_key_switch_binding_counts_match ctx.front.input co ev coefficients evaluations).mpr h)
  have bound : (OracleProgram.run (NativeGoldKeySwitchBinding.binding ctx.front.parent ctx.front.input) world).run =
      (none, (OracleProgram.run (NativeGoldKeySwitchBinding.preflight ctx.front.input) world).run.2) := by
    simp only [NativeGoldKeySwitchBinding.binding, OracleProgram.run_bind, ObservationReplay.run_bind,
      ready, digits, wrong, Bool.false_eq_true, ite_false, OracleProgram.run,
      CanonicalTranscriptSampler.run_pure, List.append_nil]
  simp only [NativeGoldKeySwitchProgram.program, NativeGoldKeySwitchPrefix.program, OracleProgram.run_bind,
    ObservationReplay.run_bind, bound, NativeGoldKeySwitchProgram.afterPrefix, OracleProgram.run,
    CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- If the standard verifier reaches key switch and the native count guard
rejects, the result records that failure and ends at the preflight log. -/
theorem standard_key_switch_binding_count_rejection {Root M : Type}
    (ctx : ConstructedGoldClassicalStandardEntry.Context M) (co ev : Slice Root)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (verified : (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program
      (ConstructedGoldClassicalStandardEntry.original ctx).monomial memory) world).run.1 = prior.outcome) :
    let original := ConstructedGoldClassicalStandardEntry.original ctx
    let keySwitch := ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior
    let preflight := (OracleProgram.run (NativeGoldKeySwitchBinding.preflight keySwitch.front.input) world).run
    co.val.length = keySwitch.front.input.proof.coefficients.val.length →
    ev.val.length = keySwitch.front.input.proof.evaluations.val.length →
    preflight.1 = some 13 →
    NativeGoldKeySwitchWire.digits keySwitch.front.input.key.config = some 13 →
    statement.wrong_key_switch_counts co ev 13#usize ≠ ok false →
    (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run =
      (.verification prior (.front .bindingRejected),
        (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program original.monomial memory) world).run.2 ++
          preflight.2) := by
  intro original keySwitch preflight coefficients evaluations ready digits rejected
  have result := native_key_switch_binding_count_rejection keySwitch co ev
    original.monomial.accumulator.radix.ntt.single original.monomial.accumulator.radix.ntt.batch
    prior.progress.memory world coefficients evaluations ready digits rejected
  have handoff := key_switch_starts_after_monomial original memory world prior verified
  change (OracleProgram.run (ConstructedGoldClassicalKeySwitchEntry.program original memory) world).run = _
  exact handoff.2.trans (by rw [result])

/-- The pinned verifier requires fourteen key-switch NTT children. -/
theorem native_key_switch_ntt_count {T : Type} (ntt : Aeneas.Std.alloc.vec.Vec T) :
    statement.wrong_key_switch_ntt_count ntt 13#usize = ok false ↔ ntt.val.length = 14 := by
  obtain ⟨n, add, value⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := 13#usize) (y := 1#usize) (by scalar_tac))
  have fourteen : n.val = 14 := value
  have lengthEq : Aeneas.Std.alloc.vec.Vec.len ntt = n ↔ ntt.val.length = 14 := by
    constructor
    · intro equal
      exact (congrArg UScalar.val equal).trans fourteen
    · intro equal
      exact UScalar.eq_of_val_eq (equal.trans fourteen.symm)
  simp only [statement.wrong_key_switch_ntt_count, add, bind_tc_ok, Result.ok.injEq,
    bne_eq_false_iff_eq, lengthEq]

/-- The pinned verifier's NTT count check agrees with the model before
key-switch public-input verification begins. -/
theorem native_key_switch_ntt_count_match {T : Type} (input : NativeGoldKeySwitchWire.Input)
    (ntt : Aeneas.Std.alloc.vec.Vec T) (count : ntt.val.length = input.proof.ntt.val.length) :
    statement.wrong_key_switch_ntt_count ntt 13#usize = ok false ↔
      NativeGoldKeySwitchWire.nttCounts input 13 = true := by
  rw [native_key_switch_ntt_count, count]
  have expected : (13 : NativeUsizeMessage.Usize).val + 1 = 14 := by decide
  simp only [NativeGoldKeySwitchWire.nttCounts, expected, decide_eq_true_eq]

/-- The pinned NTT count guard rejects after binding and preserves all
binding observations before the public-input opening can run. -/
theorem native_key_switch_ntt_count_rejection {T M : Type}
    (ctx : NativeGoldKeySwitchProgram.Context) (ntt : Aeneas.Std.alloc.vec.Vec T)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (bound : NativeGoldKeySwitchBinding.Bound)
    (count : ntt.val.length = ctx.front.input.proof.ntt.val.length)
    (boundAt : (OracleProgram.run (NativeGoldKeySwitchBinding.binding ctx.front.parent ctx.front.input)
      world).run.1 = some bound)
    (digits : NativeGoldKeySwitchWire.digits ctx.front.input.key.config = some 13)
    (rejected : statement.wrong_key_switch_ntt_count ntt 13#usize ≠ ok false) :
    (OracleProgram.run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run =
      (.front (.countsRejected bound),
        (OracleProgram.run (NativeGoldKeySwitchBinding.binding ctx.front.parent ctx.front.input) world).run.2) := by
  have origin := NativeGoldKeySwitchBinding.binding_origin ctx.front.parent ctx.front.input world bound boundAt
  have same : bound.digits = 13 := Option.some.inj (origin.2.1.symm.trans digits)
  have wrong : NativeGoldKeySwitchWire.nttCounts ctx.front.input 13 = false :=
    Bool.eq_false_of_not_eq_true fun h => rejected ((native_key_switch_ntt_count_match ctx.front.input ntt count).mpr h)
  simp only [NativeGoldKeySwitchProgram.program, NativeGoldKeySwitchPrefix.program, OracleProgram.run_bind,
    ObservationReplay.run_bind, boundAt, NativeGoldKeySwitchPrefix.afterBinding, same, wrong, Bool.false_eq_true,
    ite_false, NativeGoldKeySwitchProgram.afterPrefix, OracleProgram.run, CanonicalTranscriptSampler.run_pure,
    List.append_nil]

/-- At every in-range key-switch NTT slot, the extracted Rust call
uses the same three operands as the ordered zip in the model. -/
theorem native_key_switch_ntt_operands_exact {C E P : Type}
    (co : Aeneas.Std.alloc.vec.Vec C) (ev : Aeneas.Std.alloc.vec.Vec E)
    (proofs : Aeneas.Std.alloc.vec.Vec P) (i : Std.Usize)
    (inside : i.val < ((co.val.zip ev.val).zip proofs.val).length) :
    statement.key_switch_ntt_operands co ev proofs i =
      ok (((co.val.zip ev.val).zip proofs.val)[i.val]'inside) := by
  have bounds : i.val < co.val.length ∧ i.val < ev.val.length ∧ i.val < proofs.val.length := by
    simpa only [List.length_zip, Nat.lt_min, and_assoc] using inside
  obtain ⟨c,readC,rfl⟩ := WP.spec_imp_exists (Aeneas.Std.alloc.vec.Vec.index_usize_spec co i bounds.1)
  obtain ⟨e,readE,rfl⟩ := WP.spec_imp_exists (Aeneas.Std.alloc.vec.Vec.index_usize_spec ev i bounds.2.1)
  obtain ⟨p,readP,rfl⟩ := WP.spec_imp_exists (Aeneas.Std.alloc.vec.Vec.index_usize_spec proofs i bounds.2.2)
  simp only [statement.key_switch_ntt_operands, Aeneas.Std.alloc.vec.Vec.index_slice_index,
    readC, readE, readP, bind_tc_ok, List.getElem_zip]

/-- When both extracted count guards pass, all fourteen calls in the
inclusive Rust loop have defined operands in the modeled order. -/
theorem native_key_switch_ntt_operands_after_counts {C P : Type}
    (co ev : Aeneas.Std.alloc.vec.Vec C) (proofs : Aeneas.Std.alloc.vec.Vec P)
    (sources : statement.wrong_key_switch_counts ⟨co.val, co.property⟩ ⟨ev.val, ev.property⟩ 13#usize = ok false)
    (children : statement.wrong_key_switch_ntt_count proofs 13#usize = ok false)
    (i : Std.Usize) (inLoop : i.val ≤ 13) :
    let items := (co.val.zip ev.val).zip proofs.val
    items.length = 14 ∧
      ∃ fits : i.val < items.length, statement.key_switch_ntt_operands co ev proofs i = ok items[i.val] := by
  have counts := (native_key_switch_source_counts (⟨co.val, co.property⟩ : Slice C)
    ⟨ev.val, ev.property⟩).mp sources
  have coCount : co.val.length = 14 := counts.1
  have evCount : ev.val.length = 14 := counts.2
  have proofCount := (native_key_switch_ntt_count proofs).mp children
  have length : ((co.val.zip ev.val).zip proofs.val).length = 14 := by
    simp only [List.length_zip, coCount, evCount, proofCount, min_self]
  have fits : i.val < ((co.val.zip ev.val).zip proofs.val).length := by omega
  exact ⟨length, fits, native_key_switch_ntt_operands_exact co ev proofs i fits⟩

/-- The extracted Rust range-to read returns exactly the modeled prefix
whenever the digit count fits the coefficient vector. -/
theorem native_key_switch_radix_digits_exact {Root : Type}
    (co : Aeneas.Std.alloc.vec.Vec Root) (d : Std.Usize) (fits : d.val ≤ co.val.length) :
    ∃ digits, statement.key_switch_radix_digits co d = ok digits ∧ digits.val = co.val.take d.val := by
  obtain ⟨view, read, values, _⟩ :=
    WP.spec_imp_exists (Aeneas.Std.alloc.vec.Vec.index_RangeTo_spec co ⟨d⟩ fits)
  exact ⟨view, read, by simpa only [List.slice_zero_j] using values⟩

/-- The pinned key-switch radix call reads the thirteen digit
commitments from the coefficient vector checked by the binding guard. -/
theorem native_key_switch_radix_digits_after_counts {Root : Type}
    (co : Aeneas.Std.alloc.vec.Vec Root) (ev : Slice Root)
    (passed : statement.wrong_key_switch_counts ⟨co.val, co.property⟩ ev 13#usize = ok false) :
    ∃ digits, statement.key_switch_radix_digits co 13#usize = ok digits ∧
      digits.val = co.val.take 13 := by
  have counts := (native_key_switch_source_counts (⟨co.val, co.property⟩ : Slice Root) ev).mp passed
  have length : co.val.length = 14 := counts.1
  have digit : (13#usize : Std.Usize).val = 13 := by decide
  have fits : (13#usize : Std.Usize).val ≤ co.val.length := by rw [digit, length]; decide
  simpa only [digit] using native_key_switch_radix_digits_exact co 13#usize fits

def nativeKeySwitchOutputLookup {Root : Type}
    (coefficients : Aeneas.Std.alloc.vec.Vec Root) (d : Std.Usize) : Option Root :=
  match statement.key_switch_output_root coefficients d with
  | ok root => some root
  | _ => none

/-- The extracted final commitment read agrees with list indexing,
including the out-of-bounds result. -/
theorem native_key_switch_output_lookup {Root : Type}
    (coefficients : Aeneas.Std.alloc.vec.Vec Root) (d : Std.Usize) :
    nativeKeySwitchOutputLookup coefficients d = coefficients.val[d.val]? := by
  simp only [nativeKeySwitchOutputLookup, statement.key_switch_output_root,
    Aeneas.Std.alloc.vec.Vec.index_slice_index, Aeneas.Std.alloc.vec.Vec.index_usize,
    Aeneas.Std.alloc.vec.Vec.getElem?_Nat_eq]
  cases coefficients.val[d.val]? <;> rfl

theorem native_key_switch_output_read {Root : Type}
    (coefficients : Aeneas.Std.alloc.vec.Vec Root) (d : Std.Usize)
    (root : Root) (selected : coefficients.val[d.val]? = some root) :
    statement.key_switch_output_root coefficients d = ok root := by
  simp only [statement.key_switch_output_root, Aeneas.Std.alloc.vec.Vec.index_slice_index,
    Aeneas.Std.alloc.vec.Vec.index_usize, Aeneas.Std.alloc.vec.Vec.getElem?_Nat_eq, selected]

/-- The native vector index used by the output opening returns the root
named by the calibrated receipt, on any vector with the same stored roots. -/
theorem native_key_switch_output_slot {Root : Type} (coefficients : Aeneas.Std.alloc.vec.Vec Root)
    (root : Root) (selected : coefficients.val[13]? = some root) :
    statement.key_switch_output_root coefficients 13#usize = ok root := by
  have digit : (13#usize : Std.Usize).val = 13 := by decide
  apply native_key_switch_output_read
  rwa [digit]

/-- A passing count guard makes the final Rust commitment read total
on the same coefficient vector. -/
theorem native_key_switch_output_slot_after_counts {Root : Type}
    (coefficients : Aeneas.Std.alloc.vec.Vec Root) (evaluations : Slice Root)
    (passed : statement.wrong_key_switch_counts
      ⟨coefficients.val, coefficients.property⟩ evaluations 13#usize = ok false) :
    ∃ root, coefficients.val[13]? = some root ∧
      statement.key_switch_output_root coefficients 13#usize = ok root := by
  have counts := (native_key_switch_source_counts
    (⟨coefficients.val, coefficients.property⟩ : Slice Root) evaluations).mp passed
  have length : coefficients.val.length = 14 := counts.1
  have fit : 13 < coefficients.val.length := by rw [length]; decide
  have selected := List.getElem?_eq_getElem fit
  exact ⟨_,selected,native_key_switch_output_slot coefficients _ selected⟩

/-- The Rust iterator zip takes the source, query, values, and opening
from the same position for every planned call. -/
theorem accumulator_opening_at (ctx : NativeGoldAccumulatorProgram.Context)
    (work : NativeGoldAccumulatorProgram.Queries) (i : Nat)
    (fit : i < (NativeGoldAccumulatorProgram.calls ctx work).length) :
    let call := (NativeGoldAccumulatorProgram.calls ctx work)[i]
    call.index = i ∧ ctx.sources.val[i]? = some call.source ∧
      work.packed.val[i]? = some call.query ∧ ctx.proof.values.val[i]? = some call.value ∧
      ctx.proof.openings.val[i]? = some call.opening := by
  have sizes := fit
  simp only [NativeGoldAccumulatorProgram.calls,List.length_map,List.length_zipIdx,
    List.length_zip,lt_min_iff] at sizes
  simp only [NativeGoldAccumulatorProgram.calls,List.getElem_map,List.getElem_zipIdx,
    List.getElem_zip,Nat.zero_add]
  exact ⟨True.intro,List.getElem?_eq_getElem sizes.1.1.1,
    List.getElem?_eq_getElem sizes.1.1.2,List.getElem?_eq_getElem sizes.1.2,
    List.getElem?_eq_getElem sizes.2⟩

def batchOpeningDimensionsInvalid (geometry : NativeBrakedownParameters.Geometry)
    (queries : NativeUsizeMessage.Usize) (representatives : Nat) (opening : NativeGoldBatchOpening.Opening) : Prop :=
  opening.test.val.length ≠ geometry.responseWords ∨
  opening.evaluations.val.length ≠ representatives ∨
  (∃ row ∈ opening.evaluations.val, row.val.length ≠ geometry.responseWords) ∨
  opening.columns.val = [] ∨
  min queries.val geometry.blocks < opening.columns.val.length ∨
  (∃ column ∈ opening.columns.val,
    column.values.val.length ≠ geometry.columnWords ∨ column.path.val.length ≠ geometry.height + 1)

/-- The six disjuncts of the pinned Rust dimensions guard, expressed
in terms of the response, column, and path sizes computed before the guard. -/
theorem batch_opening_dimension_guard (geometry : NativeBrakedownParameters.Geometry)
    (queries : NativeUsizeMessage.Usize) (representatives : Nat) (opening : NativeGoldBatchOpening.Opening) :
    NativeGoldBatchOpening.check geometry queries representatives opening ≠ true ↔
      batchOpeningDimensionsInvalid geometry queries representatives opening := by
  classical
  rw [ne_eq, NativeGoldBatchOpening.check_iff, batchOpeningDimensionsInvalid]
  constructor
  · intro invalid
    by_contra passes
    apply invalid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Classical.byContradiction (fun bad => passes (.inl bad))
    · exact Classical.byContradiction (fun bad => passes (.inr (.inl bad)))
    · intro row member
      exact Classical.byContradiction (fun bad => passes (.inr (.inr (.inl ⟨row, member, bad⟩))))
    · intro empty
      exact passes (.inr (.inr (.inr (.inl empty))))
    · exact Nat.le_of_not_gt (fun large => passes (.inr (.inr (.inr (.inr (.inl large))))))
    · intro column member
      constructor
      · exact Classical.byContradiction (fun bad =>
          passes (.inr (.inr (.inr (.inr (.inr ⟨column, member, .inl bad⟩))))))
      · exact Classical.byContradiction (fun bad =>
          passes (.inr (.inr (.inr (.inr (.inr ⟨column, member, .inr bad⟩))))))
  · intro invalid passes
    rcases invalid with bad | bad | ⟨row, member, bad⟩ | empty | large | ⟨column, member, bad⟩
    · exact bad passes.test
    · exact bad passes.groups
    · exact bad (passes.evaluations row member)
    · exact passes.nonempty empty
    · exact (Nat.not_lt_of_ge passes.count) large
    · exact bad.elim (fun h => h (passes.columns column member).1)
        (fun h => h (passes.columns column member).2)

/-- Once the batch statement is bound, an invalid opening shape returns
with precisely the binding observations and no random-test draws. -/
theorem batch_program_rejects_opening_shape {M : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (fuel : Nat) (memory : M) (world : InputIndexedOracle.World)
    (geometry : NativeBrakedownParameters.Geometry) (bound : NativeGoldBatchBinding.Bound)
    (constructed : NativeBrakedownParameters.build NativeGoldBlockCode.description
      ctx.parameters = some geometry)
    (binding : (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 = some bound)
    (invalid : batchOpeningDimensionsInvalid geometry ctx.parameters.queries
      (NativeGoldQueryGroups.groupCount ctx.parameters.leftVariables.val bound.queries) ctx.opening) :
    (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run =
      (.prior (.prior (.rejected (.prelude .proofShape) bound.parent)),
        (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
          ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.2) := by
  have prelude := NativeGoldBatchPrelude.proofShape_rejected NativeGoldBlockCode.description
    ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel world
    geometry bound constructed binding ((batch_opening_dimension_guard _ _ _ _).mpr invalid)
  rw [NativeGoldBatchPcsProgram.program, OracleProgram.run_bind, ObservationReplay.run_bind,
    NativeGoldBatchPcsProgram.run_prepareProgram, NativeGoldBatchColumns.run_protocol, prelude]
  simp only [NativeGoldBatchColumns.continuePrelude, NativeGoldBatchPcsProgram.advance,
    OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- The branch condition extracted from the native batch verifier compares
the sampled and supplied counts as unsigned word lengths. -/
theorem batch_column_count_mismatch_exact (indices columns : Std.Usize) :
    statement.batch_column_count_mismatch indices columns =
      ok (decide (indices.val ≠ columns.val)) := by
  have same : indices = columns ↔ indices.val = columns.val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  by_cases equal : indices = columns
  · simp [statement.batch_column_count_mismatch, equal]
  · simp [statement.batch_column_count_mismatch, equal, mt same.mpr equal]

private theorem batch_sample_count_fits (parent : NativeTranscript.Transcript)
    (blocks count : NativeUsizeMessage.Usize) (world : InputIndexedOracle.World)
    (sample : NativeIndexRequest.Result)
    (drawn : (OracleProgram.run (NativeIndexRequest.request parent NativeGoldBatchColumns.label
      blocks count) world).run.1 = some sample) :
    sample.indices.length < 2^64 := by
  have shape := NativeIndexRequest.accepted_shape parent NativeGoldBatchColumns.label blocks count world sample drawn
  rw [shape.2.1]
  have bound : (NativeIndexRequest.distinct sample.draws).length ≤ sample.draws.length := by
    unfold NativeIndexRequest.distinct
    exact (List.dedup_sublist _).length_le.trans_eq (List.length_insertionSort _ _)
  exact (bound.trans_eq shape.1).trans_lt count.isLt

/-- Evaluate the extracted guard on the lengths produced by the actual
draw and the decoded opening. Both lengths fit into the target usize. -/
def batchNativeColumnCountMismatch (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (next : NativeTranscript.Transcript)
    (world : InputIndexedOracle.World) (sample : NativeIndexRequest.Result)
    (drawn : (OracleProgram.run (NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses next ctx.opening)
      NativeGoldBatchColumns.label (NativeGoldBlockCode.description.row.blocks ctx.parameters.code)
      ctx.parameters.queries) world).run.1 = some sample) : Result Bool :=
  statement.batch_column_count_mismatch
    (Usize.ofNatCore sample.indices.length (by
      simpa only [UScalarTy.Usize_numBits_eq, target] using batch_sample_count_fits _ _ _ _ _ drawn))
    (Usize.ofNatCore ctx.opening.columns.val.length (by
      simpa only [UScalarTy.Usize_numBits_eq, target] using ctx.opening.columns.property))

/-- The distinct-column count guard runs after the response-bound draw.
On failure, the batch program keeps that draw's observations and stops
before response encoding or column authentication. -/
theorem batch_program_rejects_distinct_count {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (fuel : Nat) (memory : M) (world : InputIndexedOracle.World)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (weights : List (List NativeFieldRepresentation.GoldWord)) (sample : NativeIndexRequest.Result)
    (prelude : (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
      .sampling geometry binding (.finished state next))
    (structured : NativeGoldBatchColumns.structured ctx.parameters binding.queries = some weights)
    (drawn : (OracleProgram.run (NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses next ctx.opening)
      NativeGoldBatchColumns.label (NativeGoldBlockCode.description.row.blocks ctx.parameters.code)
      ctx.parameters.queries) world).run.1 = some sample)
    (rejected : batchNativeColumnCountMismatch target ctx next world sample drawn = ok true) :
    (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run =
      (.prior (.prior (.rejected .distinctCount sample.transcript)),
        (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description
          ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.2 ++
        (OracleProgram.run (NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses next ctx.opening)
          NativeGoldBatchColumns.label (NativeGoldBlockCode.description.row.blocks ctx.parameters.code)
          ctx.parameters.queries) world).run.2) := by
  simp only [batchNativeColumnCountMismatch, batch_column_count_mismatch_exact, Usize.ofNatCore_val_eq] at rejected
  have mismatch : ctx.opening.columns.val.length ≠ sample.indices.length :=
    Ne.symm (of_decide_eq_true (Result.ok.inj rejected))
  rw [NativeGoldBatchPcsProgram.program, OracleProgram.run_bind, ObservationReplay.run_bind,
    NativeGoldBatchPcsProgram.run_prepareProgram, NativeGoldBatchColumns.run_protocol]
  simp only [prelude, NativeGoldBatchColumns.continuePrelude, NativeGoldBatchColumns.run_afterField,
    structured, drawn, ite_eq_right mismatch, NativeGoldBatchPcsProgram.advance,
    OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- A prepared batch passed the extracted count comparison and its
worker inputs are the native zip of proof columns with sampled indices. -/
theorem batch_prepared_column_dispatch (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work) :
    (∃ (next : NativeTranscript.Transcript) (drawn : (OracleProgram.run (NativeIndexRequest.request
        (NativeGoldBatchOpening.bindResponses next ctx.opening) NativeGoldBatchColumns.label
        (NativeGoldBlockCode.description.row.blocks ctx.parameters.code) ctx.parameters.queries) world).run.1 =
        some work.sample),
      batchNativeColumnCountMismatch target ctx next world work.sample drawn = ok false) ∧
      work.jobs = (ctx.opening.columns.val.zip work.sample.indices).map
        (fun pair => (⟨pair.2, pair.1⟩ : NativeGoldColumnWorker.Job)) := by
  obtain ⟨geometry, binding, state, weights, sample, planRoot, test, evaluations, jobs, prior,
    _, _, _, attached, rfl⟩ := NativeGoldBatchPcsProgram.prepared_origin ctx world work prepared
  obtain ⟨next, _, _, drawn, count⟩ := NativeGoldBatchColumns.columns_origin
    NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values
    ctx.opening ctx.fieldFuel world geometry binding state weights sample prior
  constructor
  · refine ⟨next, drawn, ?_⟩
    simp [batchNativeColumnCountMismatch, batch_column_count_mismatch_exact,
      Usize.ofNatCore_val_eq, count]
  · rw [single_opening_worker_pairs, ite_eq_left count] at attached
    exact (Option.some.inj attached).symm

open OracleComp in
/-- For every pair in the pinned Rust parallel zip, an accepted modeled
batch authenticates that column at the sampled index and checks its rows. -/
theorem batch_accepted_native_column {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (fuel : Nat) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (completion : NativeGoldBatchPcsProgram.Completion M work.jobs.length)
    (executed : (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run.1 =
      .completed work completion)
    (parent : NativeTranscript.Transcript) (accepted : completion.status = .accepted parent)
    (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run.2.Sublist history)
    (column : NativeGoldColumnAuthentication.Column) (index : Nat)
    (paired : (column, index) ∈ ctx.opening.columns.val.zip work.sample.indices) :
    ∃ leaf siblings,
      NativeGoldColumnAuthentication.decodePath work.geometry.height column.path.val = some (leaf, siblings) ∧
      column.path.val = leaf :: siblings.toList ∧
      simulateQ (JointHashCache.project history).cache.toPartialImpl
        (@NativeMerkleVerifier.verifyPayload _ _ _ NativeGoldColumnAuthentication.digestDecidableEq
          NativeGoldColumnAuthentication.encoding work.geometry.height
          index column.values leaf work.root siblings) = some true ∧
      NativeGoldBatchColumnWorker.check work.geometry work.width work.random work.test
        column.values.val work.groups index = true ∧
      ∀ response ∈ work.groups, NativeGoldColumnChecks.check work.geometry work.width work.random
        response.1 work.test response.2 column.values.val index = true := by
  have origin := NativeGoldBatchPcsProgram.completed_origin ctx choose fuel memory world work completion executed
  have dispatch := (batch_prepared_column_dispatch target ctx world work origin.prepared).2
  have member : (⟨index, column⟩ : NativeGoldColumnWorker.Job) ∈ work.jobs := by
    rw [dispatch]
    exact List.mem_map.mpr ⟨(column, index), paired, rfl⟩
  exact NativeGoldBatchPcsProgram.accepted_workers ctx choose fuel memory world work completion executed
    parent accepted history truthful observed _ member

/-- The extracted Rust return gate forwards the original verifier error
without evaluating either section-length subtraction. -/
theorem native_request_finish_rejected {E : Type} (error : E) (relation ntt radix : Std.Usize) :
    statement.finish_request (.Err error) relation ntt radix = ok (.Err error) := by
  rfl

/-- After successful verification the gate computes the same section
lengths as the extracted successful-return expression. -/
theorem native_request_finish_accepted {E : Type} (relation ntt radix : Std.Usize) :
    statement.finish_request (.Ok () : core.result.Result Unit E) relation ntt radix =
      (do let lengths ← statement.section_lengths relation ntt radix; ok (.Ok lengths)) := by
  simp only [statement.finish_request, core.result.Result.Insts.CoreOpsTry.branch,
    statement.section_lengths, bind_tc_ok, bind_assoc_eq]

/-- A rejected accumulator opening returns through the two downstream
continuations with the same observation log. -/
theorem standard_accumulator_rejection {M : Type}
    (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress M) (radix : NativeGoldPbsRadixLoop.Progress M)
    (built : ConstructedGoldClassicalAccumulatorEntry.Built) (work : NativeGoldAccumulatorProgram.Prepared)
    (progress : NativeGoldNttRelationOpenings.Progress M) (call : NativeGoldNttRelationOpenings.Call)
    (failed : NativeGoldBatchPcsProgram.Outcome M)
    (rejected : (OracleProgram.run
      (ConstructedGoldClassicalAccumulatorEntry.program
        (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator memory) world).run.1 =
      .verification prior shape ntt radix built (.verification work (.stopped progress call failed))) :
    (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run =
      (.prior (.prior (.verification prior shape ntt radix built (.verification work (.stopped progress call failed)))),
        (OracleProgram.run (ConstructedGoldClassicalAccumulatorEntry.program
          (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator memory) world).run.2) := by
  simp only [ConstructedGoldClassicalStandardEntry.program, ConstructedGoldClassicalKeySwitchEntry.program,
    ConstructedGoldClassicalMonomialEntry.program, OracleProgram.run_bind, ObservationReplay.run_bind,
    rejected, ConstructedGoldClassicalMonomialEntry.afterAccumulator,
    ConstructedGoldClassicalKeySwitchEntry.afterMonomial, OracleProgram.run,
    CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- A failed NTT opening stops the composed verifier before radix,
accumulator, monomial, or key-switch verification. -/
theorem standard_ntt_rejection {M : Type}
    (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : NativeGoldNttRelationWire.Shape)
    (progress : NativeGoldPbsNttLoop.Progress M) (call : NativeGoldPbsNttLoop.Call)
    (failed : NativeGoldNttRelationProgram.Outcome M)
    (rejected : (OracleProgram.run
      (ConstructedGoldClassicalNttEntry.program
        (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix.ntt memory) world).run.1 =
      .verification prior shape (.stopped progress call failed)) :
    (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run =
      (.prior (.prior (.prior (.prior (.verification prior shape (.stopped progress call failed))))),
        (OracleProgram.run (ConstructedGoldClassicalNttEntry.program
          (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix.ntt memory) world).run.2) := by
  simp only [ConstructedGoldClassicalStandardEntry.program, ConstructedGoldClassicalKeySwitchEntry.program,
    ConstructedGoldClassicalMonomialEntry.program, ConstructedGoldClassicalAccumulatorEntry.program,
    ConstructedGoldClassicalRadixEntry.program, OracleProgram.run_bind, ObservationReplay.run_bind,
    rejected, ConstructedGoldClassicalRadixEntry.afterNtt, ConstructedGoldClassicalAccumulatorEntry.afterRadix,
    ConstructedGoldClassicalMonomialEntry.afterAccumulator, ConstructedGoldClassicalKeySwitchEntry.afterMonomial,
    OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- A failed radix child prevents all accumulator, monomial and key-switch
calls and preserves the observations through the failed decomposition. -/
theorem standard_radix_rejection {M : Type}
    (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress M)
    (progress : NativeGoldPbsRadixLoop.Progress M) (call : NativeGoldPbsRadixLoop.Call)
    (failed : NativeGoldRadixProgram.Outcome M)
    (rejected : (OracleProgram.run
      (ConstructedGoldClassicalRadixEntry.program
        (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix memory) world).run.1 =
      .verification prior shape ntt (.stopped progress call failed)) :
    (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run =
      (.prior (.prior (.prior (.verification prior shape ntt (.stopped progress call failed)))),
        (OracleProgram.run (ConstructedGoldClassicalRadixEntry.program
          (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix memory) world).run.2) := by
  simp only [ConstructedGoldClassicalStandardEntry.program, ConstructedGoldClassicalKeySwitchEntry.program,
    ConstructedGoldClassicalMonomialEntry.program, ConstructedGoldClassicalAccumulatorEntry.program,
    OracleProgram.run_bind, ObservationReplay.run_bind, rejected,
    ConstructedGoldClassicalAccumulatorEntry.afterRadix, ConstructedGoldClassicalMonomialEntry.afterAccumulator,
    ConstructedGoldClassicalKeySwitchEntry.afterMonomial, OracleProgram.run,
    CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- Each native decomposition call receives its input commitment, borrow
and helper roles, corresponding child proof, and its eight coefficient slots. -/
theorem radix_stage_source_slots (input : NativeGoldPbsRadixLoop.Input) (half : Nat)
    (call : NativeGoldPbsRadixLoop.Call) (length : NativeUsizeMessage.Usize)
    (configured : NativeGoldPbsValidation.decomposition input.setup.config = some (length,8))
    (prepared : NativeGoldPbsRadixLoop.prepare input half = some call) :
    call.half = half ∧
    input.sources.inputs.val[half]? = some call.input.source.root ∧
    call.input.source.parameters = input.parameters 3 ∧
    call.input.borrow = input.parameters 4 ∧ call.input.helper = input.parameters 5 ∧
    input.proofs.val[half]? = some call.proof ∧
    call.input.digits.val =
      (((NativeGoldPbsParameters.publicSources (input.parameters 0) input.sources.coefficients).val.drop (half*8)).take 8) := by
  obtain ⟨index,_,digits,root,proof,sources,found,rootAt,proofAt,slots,rfl⟩ :=
    NativeGoldPbsRadixLoop.prepare_spec input half call prepared
  rw [configured] at found
  have digitsEq := (Prod.mk.inj (Option.some.inj found)).2
  subst digits
  exact ⟨index,rootAt,rfl,rfl,rfl,proofAt,slots⟩

private theorem challenge_lane_select (width : Nat) (branch : Bool)
    (weights : List NativeFieldRepresentation.GoldWord) (size : weights.length = 2*width) :
    NativeGoldPackedChallengePair.select width branch weights =
      some (List.ofFn (fun lane : Fin width =>
        weights[2*lane.val + if branch then 1 else 0]'(by
          have bound := lane.isLt
          cases branch <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega))) := by
  let read (lane : Fin width) := weights[2*lane.val + if branch then 1 else 0]?
  let get (lane : Fin width) :=
    weights[2*lane.val + if branch then 1 else 0]'(by
      have bound := lane.isLt
      cases branch <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega)
  have readAt (lane : Fin width) (_ : lane ∈ List.ofFn (fun i : Fin width => i)) :
      (read lane).map id = some (get lane) := by
    have bound := lane.isLt
    cases branch <;> simp_all [read,get,getElem?_pos,show 2*lane.val + 1 < 2*width by omega]
  simpa [NativeGoldPackedChallengePair.select,read,get,Function.comp_def] using
    NativeGoldLagrangeWeights.mapM_project (List.ofFn (fun i : Fin width => i)) read id get readAt

/-- The native challenge constructor's two push streams select consecutive
even and odd entries from one computed weight vector. -/
theorem challenge_pair_raw_row (width : Nat) (point : NativeFieldRepresentation.GoldWord)
    (weights : List NativeFieldRepresentation.GoldWord)
    (fits : 2*width ≤ NativeFields.goldilocksModulus)
    (computed : NativeGoldLagrangeWeights.weights (2*width) point = some weights) :
    ∃ size : weights.length = 2*width,
      NativeGoldPackedChallengePair.rows width point =
        some (List.ofFn (fun lane : Fin width => weights[2*lane.val]'(by have := lane.isLt; omega)),
          List.ofFn (fun lane : Fin width => weights[2*lane.val+1]'(by have := lane.isLt; omega))) := by
  have size := NativeGoldLagrangeWeights.weights_length (2*width) fits point weights computed
  refine ⟨size,?_⟩
  rw [NativeGoldPackedChallengePair.rows,computed,Option.bind_some,
    challenge_lane_select width false weights size,Option.bind_some,
    challenge_lane_select width true weights size]
  simp

/-- After a completed, width-matched accumulator draw, the model constructs
both matrices and carries the returned transcript into the next draw. -/
theorem accumulator_finished_lane_step (before : NativeGoldNttRelationSampling.Compression)
    (request : NativeGoldNttRelationSampling.Request) (state : NativeFieldVector.State)
    (after : NativeTranscript.Transcript) (width : Nat)
    (count : (NativeGoldNttRelationSampling.Draw.values ⟨request,state,after⟩).length = width)
    (positive : width ≠ 0) (square : width*width < 2^64)
    (fits : 2*width ≤ NativeFields.goldilocksModulus) :
    ∃ pair : NativeGoldCoefficientsQuery.Pair,
      NativeGoldMatrix.validate pair.zero width = true ∧ NativeGoldMatrix.validate pair.one width = true ∧
      NativeGoldNttRelationSampling.step before request (.finished state after) =
        .next ⟨after,before.entries ++ [(⟨request,state,after⟩,pair)]⟩ := by
  let draw : NativeGoldNttRelationSampling.Draw := ⟨request,state,after⟩
  let point (lane : Fin width) := draw.values[lane.val]'(by rw [count]; exact lane.isLt)
  have words : List.ofFn point = draw.values := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using count.symm
    · intro i hi hj
      simp only [List.getElem_ofFn,point]
  obtain ⟨pair,computed,zero,one,_,_⟩ :=
    NativeGoldPackedChallengePair.challenge_complete width point positive square fits
  rw [words] at computed
  refine ⟨pair,zero,one,?_⟩
  change (match NativeGoldPackedChallengePair.challengePair draw.values with
    | none => NativeGoldNttRelationSampling.Step.invalid draw
    | some pair => NativeGoldNttRelationSampling.Step.next ⟨after,before.entries ++ [(draw,pair)]⟩) = _
  rw [computed]

private theorem accumulator_eqThen_pass (left right : Option NativeFieldRepresentation.GoldWord)
    (next : Unit → Option Bool) (same : NativeGoldAccumulatorChecks.Related left right) :
    NativeGoldAccumulatorChecks.eqThen left right next = next () := by
  obtain ⟨a,b,rfl,rfl,same⟩ := same
  have equal := (NativeFieldRepresentation.goldValue_eq_iff _ _).mp same
  simp only [NativeGoldAccumulatorChecks.eqThen,Option.bind_some,ite_eq_left equal]

/-- The lane succeeds exactly when all seven native identities hold on the
words read for that lane, including the continuity subtraction. -/
theorem accumulator_lane_identities_iff (expected : NativeGoldAccumulatorChecks.Expected)
    (values : NativePrefixCodec.Vector NativeLookupRequestWire.Table) (lane : Nat) :
    NativeGoldAccumulatorChecks.lane expected values lane = some true ↔
      NativeGoldAccumulatorChecks.LaneFacts expected values lane := by
  constructor
  · exact NativeGoldAccumulatorChecks.lane_spec expected values lane
  · intro facts
    unfold NativeGoldAccumulatorChecks.lane
    rw [accumulator_eqThen_pass _ _ _ facts.external,
      accumulator_eqThen_pass _ _ _ facts.output,
      accumulator_eqThen_pass _ _ _ facts.inputA,
      accumulator_eqThen_pass _ _ _ facts.inputB,
      accumulator_eqThen_pass _ _ _ facts.initial,
      accumulator_eqThen_pass _ _ _ facts.final,
      accumulator_eqThen_pass _ _ _ facts.continuity]

/-- No additional acceptance test occurs in the model's lane traversal.
An empty interval succeeds, and a nonempty interval succeeds exactly when
each lane satisfies the native identities. -/
theorem accumulator_check_identities_iff (expected : NativeGoldAccumulatorChecks.Expected)
    (values : NativePrefixCodec.Vector NativeLookupRequestWire.Table) :
    NativeGoldAccumulatorChecks.check expected values = some true ↔
      ∀ lane, lane < expected.width.val → NativeGoldAccumulatorChecks.LaneFacts expected values lane := by
  constructor
  · exact NativeGoldAccumulatorChecks.check_spec expected values
  · intro checked
    have all (count start : Nat) (fits : start+count ≤ expected.width.val) :
        NativeGoldAccumulatorChecks.lanes expected values count start = some true := by
      induction count generalizing start with
      | zero => rfl
      | succ count ih =>
        have head := (accumulator_lane_identities_iff expected values start).mpr (checked start (by omega))
        simp only [NativeGoldAccumulatorChecks.lanes,head,Option.bind_some,ite_true]
        exact ih (start+1) (by omega)
    exact all expected.width.val 0 (by omega)

/-- A failed local identity returns before any batch opening is invoked,
with no additional observations after the base sampler. -/
theorem accumulator_identity_rejection_run {M : Type}
    (ctx : NativeGoldAccumulatorProgram.Context) (bound : NativeGoldAccumulatorWire.Bound)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (compression : NativeGoldNttRelationSampling.Compression) (raw : List (List (List NativeGoldCoefficientsQuery.Pair)))
    (packed : NativePrefixCodec.Vector (NativePrefixCodec.Vector NativeGoldPcsWire.Query))
    (expected : NativeGoldAccumulatorChecks.Expected)
    (families : NativeGoldAccumulatorQueries.families ctx.shape bound.first.parameters.width compression.pairs = some raw)
    (encoded : NativeGoldAccumulatorQueries.packed raw = some packed)
    (counts : NativeGoldAccumulatorProgram.proofCounts ctx ⟨bound,compression,raw,packed⟩ = true)
    (prepared : NativeGoldAccumulatorChecks.prepare ctx.shape ctx.initial ctx.final compression.pairs ctx.proof.values = some expected)
    (failed : NativeGoldAccumulatorChecks.check expected ctx.proof.values = some false) :
    (OracleProgram.run (NativeGoldAccumulatorProgram.afterBase ctx bound choose memory (.done compression)) world).run =
      (.identityRejected ⟨⟨bound,compression,raw,packed⟩,expected⟩,[]) := by
  simp only [NativeGoldAccumulatorProgram.afterBase,families,encoded,counts,ite_true,prepared,failed]
  rfl

/-- The four zipped arrays never mask a missing slot when all native
opening arrays have length seven. Each call retains its original index. -/
theorem accumulator_batch_call_at (ctx : NativeGoldAccumulatorProgram.Context)
    (queries : NativeGoldAccumulatorProgram.Queries) (slot : Fin 7)
    (ns : ctx.sources.val.length = 7) (nq : queries.packed.val.length = 7)
    (nv : ctx.proof.values.val.length = 7) (no : ctx.proof.openings.val.length = 7) :
    (NativeGoldAccumulatorProgram.calls ctx queries)[slot.val]? =
      some ⟨slot.val,ctx.sources.val[slot.val]'(by simpa only [ns] using slot.isLt),
        queries.packed.val[slot.val]'(by simpa only [nq] using slot.isLt),
        ctx.proof.values.val[slot.val]'(by simpa only [nv] using slot.isLt),
        ctx.proof.openings.val[slot.val]'(by simpa only [no] using slot.isLt)⟩ := by
  let items := ((ctx.sources.val.zip queries.packed.val).zip ctx.proof.values.val).zip ctx.proof.openings.val
  have fits : slot.val < (items.zipIdx 0).length := by
    simpa only [items,List.length_zipIdx,List.length_zip,ns,nq,nv,no,Nat.min_self] using slot.isLt
  change ((items.zipIdx 0).map _)[slot.val]? = _
  rw [List.getElem?_map,List.getElem?_eq_getElem fits,Option.map_some]
  simp only [List.getElem_zipIdx,items,List.getElem_zip,Nat.zero_add]

/-- The first rejected opening records exactly the accepted prefix. Its
batch program supplies the last observations, with no later source calls. -/
theorem accumulator_batch_stopped_prefix {M : Type} {tables : NativeGoldBlockCode.Tables}
    {fieldFuel workerFuel : Nat} {choose : NativeGoldBatchPcsProgram.Scheduler M}
    {world : InputIndexedOracle.World} {calls : List NativeGoldNttRelationOpenings.Call}
    {before : NativeGoldNttRelationOpenings.Progress M} {result : NativeGoldNttRelationOpenings.Result M}
    {log : List NativeTranscript.Observation}
    (trace : NativeGoldAccumulatorOpenings.Trace tables fieldFuel choose workerFuel world calls before result log) :
    ∀ (progress : NativeGoldNttRelationOpenings.Progress M) (failed : NativeGoldNttRelationOpenings.Call)
      (outcome : NativeGoldBatchPcsProgram.Outcome M), result = .stopped progress failed outcome →
      ∃ succeeded rest priorLog failureLog,
        calls = succeeded ++ failed :: rest ∧
        progress.receipts.map NativeGoldNttRelationOpenings.Receipt.call =
          before.receipts.map NativeGoldNttRelationOpenings.Receipt.call ++ succeeded ∧
        (OracleProgram.run
          (NativeGoldBatchPcsProgram.program (failed.context tables fieldFuel progress.parent)
            choose workerFuel progress.memory) world).run = (outcome,failureLog) ∧
        log = priorLog ++ failureLog ∧
        NativeGoldNttRelationOpenings.advance progress failed outcome = none := by
  induction trace with
  | done _ => intro _ _ _ impossible; cases impossible
  | stopped call rest before outcome log executed rejected =>
    intro progress failed returned stopped
    cases stopped
    exact ⟨[],rest,[],log,rfl,by simp,executed,rfl,rejected⟩
  | passed call rest before after outcome observed later result executed advanced tail ih =>
    intro progress failed returned stopped
    obtain ⟨succeeded,suffix,priorLog,failureLog,order,receipts,failedRun,logEq,rejected⟩ :=
      ih progress failed returned stopped
    obtain ⟨work,completion,parent,outcomeAt,accepted,nextAt⟩ :=
      NativeGoldNttRelationOpenings.advance_spec before call outcome after advanced
    refine ⟨call :: succeeded,suffix,observed ++ priorLog,failureLog,?_,?_,failedRun,?_,rejected⟩
    · rw [order]; rfl
    · rw [receipts,nextAt]
      simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
    · rw [logEq,List.append_assoc]

open NativeGoldAccumulatorProgram (Context Prepared calls openings program program_origin program_log) in
open NativeGoldNttRelationOpenings (Call Receipt Progress advance) in
open OracleProgram (run) in
/-- The complete accumulator verifier keeps the binding and sampling observations
and ends its opening observations at the first rejected batch. -/
theorem accumulator_program_opening_rejection {M : Type} (ctx : Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M)
    (world : InputIndexedOracle.World) (work : Prepared)
    (final : Progress M) (failedCall : Call) (outcome : NativeGoldBatchPcsProgram.Outcome M)
    (computed : (run (program ctx choose memory) world).run.1 =
      .verification work (.stopped final failedCall outcome)) :
    ∃ succeeded rest earlier observed,
      calls ctx work.queries = succeeded ++ failedCall :: rest ∧
      final.receipts.map Receipt.call = succeeded ∧
      (run (program ctx choose memory) world).run.2 =
        (run (NativeGoldAccumulatorWire.binding ctx.parent ctx.shape ctx.initial ctx.final ctx.sources) world).run.2 ++
          ((run (NativeGoldAccumulatorProgram.queryProgram ctx work.queries.bound) world).run.2 ++
            (earlier ++ observed)) ∧
      (run (NativeGoldBatchPcsProgram.program (failedCall.context ctx.tables ctx.fieldFuel final.parent)
        choose ctx.workerFuel final.memory) world).run = (outcome, observed) ∧
      advance final failedCall outcome = none := by
  have origin := program_origin ctx choose memory world work (.stopped final failedCall outcome) computed
  have trace := NativeGoldAccumulatorOpenings.loop_trace ctx.tables ctx.fieldFuel choose ctx.workerFuel
    (calls ctx work.queries) ⟨work.queries.compression.parent, memory, []⟩ world
  obtain ⟨succeeded, rest, earlier, observed, ordered, receipts, ran, openingLog, failed⟩ :=
    accumulator_batch_stopped_prefix trace final failedCall outcome origin.opened
  have logged : (run (openings ctx work choose memory) world).run.2 = earlier ++ observed := openingLog
  exact ⟨succeeded, rest, earlier, observed, ordered,
    by simpa only [List.map_nil, List.nil_append] using receipts,
    by rw [program_log ctx choose memory world work _ computed, logged], ran, failed⟩

/-- Native grouping stores only the original indices. Projecting those
indices to their left prefixes gives the same stable grouping as Lean. -/
private def batchIndexGroups {Index Key : Type} [DecidableEq Key] (key : Index → Key)
    (representatives : List Index) : List Index → List Index × List Nat
  | [] => (representatives,[])
  | index :: remaining =>
    let group := representatives.findIdx (fun j => decide (key j = key index))
    let next := if group < representatives.length then representatives else representatives ++ [index]
    let later := batchIndexGroups key next remaining
    (later.1,group :: later.2)

private theorem batch_findIdx_project {Index Key : Type} [DecidableEq Key] (key : Index → Key)
    (representatives : List Index) (value : Key) :
    (representatives.map key).findIdx (fun k => decide (k = value)) =
      representatives.findIdx (fun j => decide (key j = value)) := by
  induction representatives with
  | nil => rfl
  | cons head remaining ih => simp only [List.map_cons,List.findIdx_cons,ih]

theorem batch_index_grouping_exact {Index Key : Type} [DecidableEq Key] (key : Index → Key)
    (representatives indices : List Index) :
    let native := batchIndexGroups key representatives indices
    (native.1.map key,native.2) = BatchGrouping.run (representatives.map key) (indices.map key) := by
  induction indices generalizing representatives with
  | nil => rfl
  | cons index remaining ih =>
    let group := representatives.findIdx (fun j => decide (key j = key index))
    have groupAt : (representatives.map key).findIdx (fun k => decide (k = key index)) = group :=
      batch_findIdx_project key representatives (key index)
    by_cases found : group < representatives.length
    · simp only [batchIndexGroups,List.map_cons,BatchGrouping.run,BatchGrouping.step,groupAt,List.length_map,
        show representatives.findIdx (fun j => decide (key j = key index)) = group from rfl,
        ite_eq_left found]
      exact congrArg (fun p : List Key × List Nat => (p.1,group :: p.2)) (ih representatives)
    · have endAt : group = representatives.length :=
        Nat.le_antisymm (List.findIdx_le_length) (Nat.le_of_not_gt found)
      simp only [batchIndexGroups,List.map_cons,BatchGrouping.run,BatchGrouping.step,groupAt,List.length_map,
        show representatives.findIdx (fun j => decide (key j = key index)) = group from rfl,
        ite_eq_right found]
      rw [← endAt]
      simpa only [List.map_append,List.map_cons,List.map_nil] using
        congrArg (fun p : List Key × List Nat => (p.1,group :: p.2)) (ih (representatives ++ [index]))

/-- The native representative-index loop visits the original queries in
order and assigns the modeled group numbers to their canonical left keys. -/
theorem batch_query_grouping_exact (left : Nat)
    (queries : NativePrefixCodec.Vector NativeGoldPcsWire.Query) :
    let key := fun i : Fin queries.val.length => NativeGoldQueryGroups.key left (queries.val.get i)
    let native := batchIndexGroups key [] (List.finRange queries.val.length)
    (native.1.map key,native.2) = BatchGrouping.compute (NativeGoldQueryGroups.keys left queries) := by
  let key := fun i : Fin queries.val.length => NativeGoldQueryGroups.key left (queries.val.get i)
  have order : (List.finRange queries.val.length).map key = NativeGoldQueryGroups.keys left queries := by
    apply List.ext_getElem
    · simp [NativeGoldQueryGroups.keys]
    · intro i _ _
      simp [key,NativeGoldQueryGroups.keys]
  have matched := batch_index_grouping_exact key [] (List.finRange queries.val.length)
  simpa only [order,List.map_nil,BatchGrouping.compute] using matched

open FormalProof4FHE.HasteBoots in
/-- A native group insertion appends the selected group and preserves the
first representative of each canonical left key. -/
theorem batch_group_update_exact {Key : Type} [DecidableEq Key]
    (key : Std.Usize → Key) (representatives groups : alloc.vec.Vec Std.Usize)
    (index : Std.Usize) (group : Option Std.Usize)
    (room : groups.val.length < Usize.max) (representativeRoom : representatives.val.length < Usize.max)
    (chosen : group.map UScalar.val =
      let keys := representatives.val.map key
      let found := keys.findIdx (fun entry => decide (entry = key index))
      if found < keys.length then some found else none) :
    ∃ representatives' groups',
      statement.batch_group_update representatives groups index group = ok (representatives', groups') ∧
      let step := BatchGrouping.step (representatives.val.map key) (key index)
      representatives'.val.map key = step.1 ∧
      groups'.val.map UScalar.val = groups.val.map UScalar.val ++ [step.2] := by
  let keys := representatives.val.map key
  let found := keys.findIdx (fun entry => decide (entry = key index))
  change group.map UScalar.val = (if found < keys.length then some found else none) at chosen
  cases group with
  | none =>
    have missing : ¬ found < keys.length := by
      intro hit
      simp [hit] at chosen
    obtain ⟨groups', pushed, groupsAt⟩ := WP.spec_imp_exists
      (alloc.vec.Vec.push_spec groups (alloc.vec.Vec.len representatives) room)
    obtain ⟨representatives', stored, representativesAt⟩ := WP.spec_imp_exists
      (alloc.vec.Vec.push_spec representatives index representativeRoom)
    refine ⟨representatives', groups', ?_, ?_⟩
    · simp only [statement.batch_group_update, pushed, stored, bind_tc_ok]
    · change representatives'.val.map key = (BatchGrouping.step keys (key index)).1 ∧ _
      have step : BatchGrouping.step keys (key index) = (keys ++ [key index], keys.length) := by
        change (if found < keys.length then (keys, found) else (keys ++ [key index], keys.length)) = _
        rw [ite_eq_right missing]
      simp only [step, representativesAt, groupsAt, List.map_append, List.map_cons, List.map_nil,
        alloc.vec.Vec.len_val, keys, List.length_map, and_self]
  | some nativeGroup =>
    have present : found < keys.length := by
      by_contra missing
      simp [missing] at chosen
    have groupAt : nativeGroup.val = found := by simpa [present] using chosen
    obtain ⟨groups', pushed, groupsAt⟩ := WP.spec_imp_exists
      (alloc.vec.Vec.push_spec groups nativeGroup room)
    refine ⟨representatives, groups', ?_, ?_⟩
    · simp only [statement.batch_group_update, pushed, bind_tc_ok]
    · have step : BatchGrouping.step keys (key index) = (keys, found) := by
        change (if found < keys.length then (keys, found) else (keys ++ [key index], keys.length)) = _
        rw [ite_eq_left present]
      change keys = (BatchGrouping.step keys (key index)).1 ∧
        groups'.val.map UScalar.val = groups.val.map UScalar.val ++ [(BatchGrouping.step keys (key index)).2]
      simp [step, groupsAt, groupAt]

open FormalProof4FHE.HasteBoots in
/-- Trace of in-order native group updates, with the result of each
representative search checked against the canonical left keys. -/
inductive BatchGroupUpdateTrace {Key : Type} [DecidableEq Key] (key : Std.Usize → Key) :
    List Std.Usize → alloc.vec.Vec Std.Usize → alloc.vec.Vec Std.Usize →
      alloc.vec.Vec Std.Usize → alloc.vec.Vec Std.Usize → Prop
  | done representatives groups :
      BatchGroupUpdateTrace key [] representatives groups representatives groups
  | step index rest representatives groups nextRepresentatives nextGroups finalRepresentatives finalGroups
      (group : Option Std.Usize)
      (room : groups.val.length < Usize.max) (representativeRoom : representatives.val.length < Usize.max)
      (chosen : group.map UScalar.val =
        let keys := representatives.val.map key
        let found := keys.findIdx (fun entry => decide (entry = key index))
        if found < keys.length then some found else none)
      (updated : statement.batch_group_update representatives groups index group =
        ok (nextRepresentatives, nextGroups))
      (tail : BatchGroupUpdateTrace key rest nextRepresentatives nextGroups finalRepresentatives finalGroups) :
      BatchGroupUpdateTrace key (index :: rest) representatives groups finalRepresentatives finalGroups

open FormalProof4FHE.HasteBoots in
/-- Project the final native arrays onto the canonical representatives and
the complete group list used by the batch claim callback. -/
theorem batch_group_update_trace_exact {Key : Type} [DecidableEq Key] (key : Std.Usize → Key)
    {indices : List Std.Usize} {representatives groups finalRepresentatives finalGroups : alloc.vec.Vec Std.Usize}
    (trace : BatchGroupUpdateTrace key indices representatives groups finalRepresentatives finalGroups) :
    let expected := BatchGrouping.run (representatives.val.map key) (indices.map key)
    finalRepresentatives.val.map key = expected.1 ∧
      finalGroups.val.map UScalar.val = groups.val.map UScalar.val ++ expected.2 := by
  induction trace with
  | done representatives groups => simp [BatchGrouping.run]
  | step index rest representatives groups nextRepresentatives nextGroups finalRepresentatives finalGroups
      group room representativeRoom chosen updated tail ih =>
    obtain ⟨actualRepresentatives, actualGroups, executed, representativesAt, groupsAt⟩ :=
      batch_group_update_exact key representatives groups index group room representativeRoom chosen
    have same := Result.ok.inj (executed.symm.trans updated)
    obtain ⟨sameRepresentatives, sameGroups⟩ := Prod.mk.inj same
    subst nextRepresentatives
    subst nextGroups
    simp only [representativesAt, groupsAt, List.append_assoc, List.singleton_append] at ih
    simpa only [List.map_cons, BatchGrouping.run] using ih

open FormalProof4FHE.HasteBoots in
/-- A trace starting from empty vectors supplies the group-array hypothesis
of the live batch finish proof. -/
theorem prepared_batch_group_array_exact
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (key : Std.Usize → NativeGoldQueryGroups.Key) (indices : List Std.Usize)
    (initialRepresentatives initialGroups representatives groups : alloc.vec.Vec Std.Usize)
    (emptyRepresentatives : initialRepresentatives.val = []) (emptyGroups : initialGroups.val = [])
    (queryOrder : indices.map key = NativeGoldQueryGroups.keys ctx.parameters.leftVariables.val work.binding.queries)
    (trace : BatchGroupUpdateTrace key indices initialRepresentatives initialGroups representatives groups) :
    groups.val.map UScalar.val = (BatchGrouping.compute
      (NativeGoldQueryGroups.keys ctx.parameters.leftVariables.val work.binding.queries)).2 := by
  have exactGroups := (batch_group_update_trace_exact key trace).2
  simpa only [emptyRepresentatives, emptyGroups, List.map_nil, List.nil_append, queryOrder, BatchGrouping.compute]
    using exactGroups

private theorem batch_group_find_loop_unfold {F : Type}
    (call : core.ops.function.FnMut F Std.Usize Bool) (representatives : Slice Std.Usize)
    (state : F) (group : Std.Usize) :
    statement.batch_group_find_loop call representatives state group =
      match statement.batch_group_find_loop.body call representatives state group with
      | ok (.cont (updated, next)) => statement.batch_group_find_loop call representatives updated next
      | ok (.done found) => ok found
      | fail error => fail error
      | div => div := by
  unfold statement.batch_group_find_loop
  rw [loop]
  dsimp only
  cases statement.batch_group_find_loop.body call representatives state group with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The production first-match search returns the index of the first
representative with a matching key, or none if every comparison fails. -/
theorem batch_group_find_exact_of_state {F : Type}
    (call : core.ops.function.FnMut F Std.Usize Bool) (representatives : Slice Std.Usize)
    (predicate : Std.Usize → Bool) (valid : F → Prop)
    (compared : ∀ state index, valid state → index ∈ representatives.val →
      ∃ updated, call.call_mut state index = ok (predicate index, updated) ∧ valid updated)
    (state : F) (initial : valid state) :
    ∃ group, statement.batch_group_find call representatives state = ok group ∧
      group.map UScalar.val =
        let found := representatives.val.findIdx predicate
        if found < representatives.val.length then some found else none := by
  have search : ∀ entries : List Std.Usize, ∀ (start : Std.Usize) (native : F),
      valid native → representatives.val.drop start.val = entries →
      ∃ group, statement.batch_group_find_loop call representatives native start = ok group ∧
        group.map UScalar.val =
          let found := entries.findIdx predicate
          if found < entries.length then some (start.val + found) else none := by
    intro entries
    induction entries with
    | nil =>
      intro start native _ remaining
      have past : representatives.val.length ≤ start.val := List.drop_eq_nil_iff.mp remaining
      have guard : ¬ start < Slice.len representatives := by
        change ¬ start.val < (Slice.len representatives).val
        rw [Slice.len_val]
        exact Nat.not_lt.mpr past
      refine ⟨none, ?_, by simp⟩
      rw [batch_group_find_loop_unfold]
      simp [statement.batch_group_find_loop.body, guard]
    | cons first rest ih =>
      intro start native nativeAt remaining
      have size := congrArg List.length remaining
      simp only [List.length_drop, List.length_cons] at size
      have inside : start.val < representatives.val.length := by omega
      have guard : start < Slice.len representatives := by
        change start.val < (Slice.len representatives).val
        rwa [Slice.len_val]
      obtain ⟨representative, read, representativeAt⟩ :=
        WP.spec_imp_exists (Slice.index_usize_spec representatives start inside)
      rw [List.drop_eq_getElem_cons inside] at remaining
      obtain ⟨firstAt, restAt⟩ := List.cons.inj remaining
      have loaded : representative = first := representativeAt.trans firstAt
      have member : first ∈ representatives.val := firstAt ▸ List.getElem_mem inside
      obtain ⟨updated, called, updatedAt⟩ := compared native first nativeAt member
      cases matched : predicate first with
      | true =>
        refine ⟨some start, ?_, ?_⟩
        · rw [batch_group_find_loop_unfold]
          simp [statement.batch_group_find_loop.body, guard, read, loaded, called, matched, bind_tc_ok]
        · simp [List.findIdx_cons, matched]
      | false =>
        have fits : start.val + (1#usize : Std.Usize).val ≤ Usize.max := by
          have capacity := representatives.property
          change start.val + 1 ≤ Usize.max
          omega
        obtain ⟨next, advanced, nextAt⟩ :=
          WP.spec_imp_exists (Usize.add_spec (x := start) (y := 1#usize) fits)
        change next.val = start.val + 1 at nextAt
        have suffix : representatives.val.drop next.val = rest := by
          simpa only [nextAt] using restAt
        obtain ⟨group, found, indexAt⟩ := ih next updated updatedAt suffix
        refine ⟨group, ?_, ?_⟩
        · rw [batch_group_find_loop_unfold]
          simp [statement.batch_group_find_loop.body, guard, read, loaded, called, matched, advanced, bind_tc_ok, found]
        · rw [indexAt]
          simp only [List.findIdx_cons, matched, Bool.false_eq_true, ite_false, List.length_cons]
          by_cases valid : rest.findIdx predicate < rest.length <;>
            simp [valid, nextAt, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  obtain ⟨group, ran, found⟩ := search representatives.val 0#usize state initial (by simp)
  exact ⟨group, ran, by simpa using found⟩

theorem batch_group_find_exact {F : Type}
    (call : core.ops.function.FnMut F Std.Usize Bool) (representatives : Slice Std.Usize)
    (predicate : Std.Usize → Bool)
    (compared : ∀ state index, index ∈ representatives.val →
      ∃ updated, call.call_mut state index = ok (predicate index, updated))
    (state : F) :
    ∃ group, statement.batch_group_find call representatives state = ok group ∧
      group.map UScalar.val =
        let found := representatives.val.findIdx predicate
        if found < representatives.val.length then some found else none := by
  apply batch_group_find_exact_of_state call representatives predicate (fun _ => True) _ state trivial
  intro current index _ member
  obtain ⟨updated, returned⟩ := compared current index member
  exact ⟨updated, returned, trivial⟩

open FormalProof4FHE.HasteBoots in
/-- A native representative search followed by its update implements one
canonical grouping step when the callback compares canonical left prefixes. -/
theorem batch_group_find_and_update_exact {F Key : Type} [DecidableEq Key]
    (call : core.ops.function.FnMut F Std.Usize Bool) (key : Std.Usize → Key)
    (representatives groups : alloc.vec.Vec Std.Usize) (index : Std.Usize) (state : F)
    (compared : ∀ current representative, representative ∈ representatives.val →
      ∃ updated, call.call_mut current representative = ok (decide (key representative = key index), updated))
    (room : groups.val.length < Usize.max) (representativeRoom : representatives.val.length < Usize.max) :
    ∃ group representatives' groups',
      statement.batch_group_find call (alloc.vec.Vec.deref representatives) state = ok group ∧
      statement.batch_group_update representatives groups index group = ok (representatives', groups') ∧
      let step := BatchGrouping.step (representatives.val.map key) (key index)
      representatives'.val.map key = step.1 ∧
      groups'.val.map UScalar.val = groups.val.map UScalar.val ++ [step.2] := by
  obtain ⟨group, found, indexAt⟩ :=
    batch_group_find_exact call (alloc.vec.Vec.deref representatives)
      (fun j => decide (key j = key index)) compared state
  have chosen : group.map UScalar.val =
      let keys := representatives.val.map key
      let found := keys.findIdx (fun entry => decide (entry = key index))
      if found < keys.length then some found else none := by
    let position := representatives.val.findIdx (fun j => decide (key j = key index))
    change group.map UScalar.val =
      (if position < representatives.val.length then some position else none) at indexAt
    dsimp only [position] at indexAt
    simpa only [batch_findIdx_project, List.length_map] using indexAt
  obtain ⟨representatives', groups', updated, exactStep⟩ :=
    batch_group_update_exact key representatives groups index group room representativeRoom chosen
  exact ⟨group, representatives', groups', found, updated, exactStep⟩

/-- Every original query in a prepared batch selects a response in range,
and its checked right suffix produces a result. Only the claimed field
values can then cause the terminal comparison to reject. -/
theorem prepared_batch_claim_finish (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (index : Fin work.binding.queries.val.length) :
    let group := NativeGoldQueryGroups.group ctx.parameters.leftVariables.val work.binding.queries index
    let query := work.binding.queries.val.get index
    ∃ response claimed result,
      ctx.opening.evaluations.val[group.val]? = some response ∧
      work.binding.values.val[index.val]? = some claimed ∧
      NativeGoldPcsArithmetic.finish ctx.parameters.numVariables.val ctx.parameters.width.val
        ctx.parameters.leftVariables.val query.models response.val = some result ∧
      NativeGoldBatchPcsProgram.claim ctx.parameters work.binding ctx.opening index =
        if NativeGoldPcsClaim.equal result claimed.val then .ok () else .error (.claim .claim) := by
  have counts := NativeGoldBatchPcsProgram.prepared_counts ctx world work prepared
  let group := NativeGoldQueryGroups.group ctx.parameters.leftVariables.val work.binding.queries index
  let query := work.binding.queries.val.get index
  have groupBound : group.val < ctx.opening.evaluations.val.length := by
    rw [counts.2.2.1,counts.1]
    exact group.isLt
  have claimBound : index.val < work.binding.values.val.length := by
    rw [counts.2.2.2]
    exact index.isLt
  let response := ctx.opening.evaluations.val[group.val]
  let claimed := work.binding.values.val[index.val]
  have responseAt : ctx.opening.evaluations.val[group.val]? = some response :=
    List.getElem?_eq_getElem groupBound
  have claimAt : work.binding.values.val[index.val]? = some claimed :=
    List.getElem?_eq_getElem claimBound
  obtain ⟨geometry,binding,state,weights,sample,planRoot,test,evaluations,jobs,prior,_,_,_,_,rfl⟩ :=
    NativeGoldBatchPcsProgram.prepared_origin ctx world work prepared
  obtain ⟨next,prelude,_,_,_⟩ :=
    NativeGoldBatchColumns.columns_origin NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root
      ctx.queries ctx.values ctx.opening ctx.fieldFuel world geometry binding state weights sample prior
  obtain ⟨parametersRead,bound,shape,_⟩ :=
    NativeGoldBatchPrelude.sampling_origin NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root
      ctx.queries ctx.values ctx.opening ctx.fieldFuel world geometry binding (.finished state next) prelude
  have geometrySpec := NativeBrakedownParameters.build_spec NativeGoldBlockCode.description ctx.parameters geometry parametersRead
  have sizes := NativeBrakedownParameters.computed_sizes NativeGoldBlockCode.description ctx.parameters geometry parametersRead
  have openingSpec := (NativeGoldBatchOpening.check_iff _ _ _ _).mp shape
  have responseSize := openingSpec.evaluations response (List.getElem_mem groupBound)
  rw [sizes.2.2.2.2.2.2.1,sizes.1] at responseSize
  obtain ⟨valid,_,_,boundEq,_⟩ :=
    NativeGoldBatchBinding.bound_origin NativeGoldBlockCode.description.row ctx.parameters ctx.parent ctx.root
      ctx.queries ctx.values world binding bound
  have queryChecks := (NativeGoldBatchBinding.check_iff _ _ _).mp valid
  have checked : NativeGoldPcsBinding.check ctx.parameters query claimed = true := by
    subst binding
    exact queryChecks.2.2.get index.isLt claimBound
  have models := NativeGoldPcsColumnsShape.binding_models ctx.parameters query claimed checked
  have smaller : 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val) ≤ 2^ctx.parameters.numVariables.val :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have fits := lt_of_le_of_lt (Nat.mul_le_mul_right ctx.parameters.width.val smaller) geometrySpec.allocations.1
  obtain ⟨result,finished⟩ := NativeGoldPcsFinishComplete.finish_complete _ _ _ _ _
    geometrySpec.basic.2.2.1 geometrySpec.basic.2.1 geometrySpec.basic.1 fits models.1 responseSize models.2
  refine ⟨response,claimed,result,responseAt,claimAt,finished,?_⟩
  unfold NativeGoldBatchPcsProgram.claim
  change (match ctx.opening.evaluations.val[group.val]?,binding.values.val[index.val]? with
    | some r,some v => (NativeGoldPcsClaim.verify ctx.parameters query r.val v).mapError NativeGoldBatchPcsProgram.ClaimError.claim
    | _,_ => .error .indexingUnavailable) = _
  rw [responseAt,claimAt]
  simp only [NativeGoldPcsClaim.verify,finished]
  split <;> rfl

/-- The extracted callback reads the original query and claim, and uses the
group number only to select the response. -/
theorem batch_claim_operands_exact {Q R V : Type} (queries : Slice Q) (responses : Slice R)
    (values : Slice V) (groups : Slice Std.Usize) (index group : Std.Usize)
    (query : Q) (response : R) (value : V)
    (queryAt : queries.val[index.val]? = some query)
    (groupAt : groups.val[index.val]? = some group)
    (responseAt : responses.val[group.val]? = some response)
    (valueAt : values.val[index.val]? = some value) :
    statement.batch_claim_operands queries responses values groups index = ok (query, response, value) := by
  simp [statement.batch_claim_operands, Slice.index_usize, Slice.getElem?_Usize_eq,
    queryAt, groupAt, responseAt, valueAt, bind_tc_ok]

open FormalProof4FHE.HasteBoots in
/-- The native group array produced by grouping the original queries supplies
exactly the operands of the prepared batch claim at the live loop index. -/
theorem prepared_batch_claim_operands_exact {Q R V : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (queries : Slice Q) (responses : Slice R) (values : Slice V)
    (queryModel : Q → NativeGoldPcsWire.Query) (responseModel : R → NativeLookupRequestWire.Row)
    (valueModel : V → NativeLookupRequestWire.Row)
    (groups : Slice Std.Usize) (index : Std.Usize) (slot : Fin work.binding.queries.val.length)
    (indexAt : index.val = slot.val)
    (queriesAt : queries.val.map queryModel = work.binding.queries.val)
    (responsesAt : responses.val.map responseModel = ctx.opening.evaluations.val)
    (valuesAt : values.val.map valueModel = work.binding.values.val)
    (groupsAt : groups.val.map UScalar.val = (BatchGrouping.compute
      (NativeGoldQueryGroups.keys ctx.parameters.leftVariables.val work.binding.queries)).2) :
    let group := NativeGoldQueryGroups.group ctx.parameters.leftVariables.val work.binding.queries slot
    ∃ query response value,
      query ∈ queries.val ∧
      queryModel query = work.binding.queries.val.get slot ∧
      ctx.opening.evaluations.val[group.val]? = some (responseModel response) ∧
      work.binding.values.val[slot.val]? = some (valueModel value) ∧
      statement.batch_claim_operands queries responses values groups index = ok (query, response, value) := by
  obtain ⟨response, value, _, responseAt, valueAt, _, _⟩ :=
    prepared_batch_claim_finish ctx world work prepared slot
  let keys := NativeGoldQueryGroups.keys ctx.parameters.leftVariables.val work.binding.queries
  let position := NativeGoldQueryGroups.position ctx.parameters.leftVariables.val work.binding.queries slot
  let group := NativeGoldQueryGroups.group ctx.parameters.leftVariables.val work.binding.queries slot
  have groupAt : (groups.val.map UScalar.val)[index.val]? = some group.val := by
    rw [groupsAt, indexAt]
    exact List.getElem?_eq_getElem (by rw [BatchGrouping.groups_length]; exact position.isLt)
  have queryAt : (queries.val.map queryModel)[index.val]? = some (work.binding.queries.val.get slot) := by
    rw [queriesAt, indexAt]
    exact List.getElem?_eq_getElem slot.isLt
  have claimAt : (values.val.map valueModel)[index.val]? = some value := by
    simpa only [valuesAt, indexAt] using valueAt
  rw [List.getElem?_map] at groupAt queryAt claimAt
  obtain ⟨nativeGroup, groupRead, groupModel⟩ := Option.map_eq_some_iff.mp groupAt
  obtain ⟨query, queryRead, queryAt⟩ := Option.map_eq_some_iff.mp queryAt
  obtain ⟨nativeValue, valueRead, valueEq⟩ := Option.map_eq_some_iff.mp claimAt
  have loaded : (responses.val.map responseModel)[nativeGroup.val]? = some response := by
    simpa only [responsesAt, groupModel] using responseAt
  rw [List.getElem?_map] at loaded
  obtain ⟨nativeResponse, responseRead, responseEq⟩ := Option.map_eq_some_iff.mp loaded
  obtain ⟨queryBound, queryLookup⟩ := List.getElem?_eq_some_iff.mp queryRead
  have queryMember : query ∈ queries.val := queryLookup ▸ List.getElem_mem queryBound
  exact ⟨query, nativeResponse, nativeValue, queryMember, queryAt,
    responseEq.symm ▸ responseAt, valueEq.symm ▸ valueAt,
    batch_claim_operands_exact queries responses values groups index nativeGroup
      query nativeResponse nativeValue queryRead groupRead responseRead valueRead⟩

private theorem batch_related_left {A B : Type} {relation : A → B → Prop}
    {left : List A} {right : List B} (paired : List.Forall₂ relation left right) {value : B}
    (member : value ∈ right) : ∃ source ∈ left, relation source value := by
  induction paired with
  | nil => cases member
  | @cons a b as bs head tail ih =>
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨a,List.mem_cons_self,head⟩
    · obtain ⟨source,inTail,related⟩ := ih rest
      exact ⟨source,List.mem_cons_of_mem a inTail,related⟩

/-- Prepared batches have the exact array sizes and in-range columns used
by the native worker. The retained encoder constructor fixes the stride. -/
theorem prepared_batch_worker_shape (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (job : NativeGoldColumnWorker.Job) (member : job ∈ work.jobs) :
    work.geometry.stride = work.geometry.blocks*work.geometry.blockWidth ∧
      job.index < work.geometry.blocks ∧ work.random.length = work.width*work.geometry.rows ∧
      work.test.length = work.width*work.geometry.stride ∧
      job.column.values.val.length = work.geometry.rows*work.geometry.blockWidth ∧
      ∀ response ∈ work.groups,
        response.1.length = work.width*work.geometry.rows ∧ response.2.length = work.width*work.geometry.stride := by
  obtain ⟨geometry,binding,state,weights,sample,planRoot,test,evaluations,jobs,prior,_,testAt,evalAt,attached,rfl⟩ :=
    NativeGoldBatchPcsProgram.prepared_origin ctx world work prepared
  obtain ⟨next,prelude,structuredAt,drawn,_⟩ :=
    NativeGoldBatchColumns.columns_origin NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root
      ctx.queries ctx.values ctx.opening ctx.fieldFuel world geometry binding state weights sample prior
  obtain ⟨built,_,openingShape,_⟩ :=
    NativeGoldBatchPrelude.sampling_origin NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root
      ctx.queries ctx.values ctx.opening ctx.fieldFuel world geometry binding (.finished state next) prelude
  have sizes := NativeBrakedownParameters.computed_sizes NativeGoldBlockCode.description ctx.parameters geometry built
  have spec := NativeBrakedownParameters.build_spec NativeGoldBlockCode.description ctx.parameters geometry built
  have openingSpec := (NativeGoldBatchOpening.check_iff _ _ _ _).mp openingShape
  have sampled := NativeIndexRequest.accepted_shape _ _ _ _ world sample drawn
  have paired := NativeGoldPcsWorkers.attach_spec sample.indices ctx.opening.columns.val jobs attached
  have indexMem : job.index ∈ sample.indices := by
    rw [← paired.1]
    exact List.mem_map.mpr ⟨job,member,rfl⟩
  have indexBound : job.index < geometry.blocks := by
    rw [sizes.2.1]
    exact sampled.2.2.2.2.1 job.index (sampled.2.2.2.2.2 job.index indexMem)
  have columnMem : job.column ∈ ctx.opening.columns.val := by
    rw [← paired.2]
    exact List.mem_map.mpr ⟨job,member,rfl⟩
  have columnSize := (openingSpec.columns job.column columnMem).1.trans sizes.2.2.2.2.2.1
  have randomSize := (NativeGoldBatchPrelude.finished_values NativeGoldBlockCode.description ctx.parameters
    ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel world geometry binding state next prelude).1
  have strideEq : (2^NativeGoldBlockCode.logSize ctx.parameters.code)*ctx.parameters.code.blockWidth.val =
      geometry.stride := by
    rw [sizes.2.2.2.2.1,sizes.2.1,sizes.2.2.1]
    exact congrArg (fun n => n*ctx.parameters.code.blockWidth.val)
      (NativeGoldBlockCodeMeaning.constructor_log tables message block blowup ctx.parameters.code constructed).2.symm
  have encodedSize (input output : List NativeFieldRepresentation.GoldWord)
      (encoded : NativeGoldRowEncoding.encodeResponses (NativeGoldBlockCode.encoding ctx.parameters.code planRoot)
        ctx.parameters.width.val input = some output) : output.length = ctx.parameters.width.val*geometry.stride := by
    have length := (NativeGoldRowEncoding.encodeResponses_shape _ _ _ _ encoded).2.1
    exact length.trans (congrArg (fun n => ctx.parameters.width.val*n) strideEq)
  refine ⟨sizes.2.2.2.2.1,indexBound,?_,encodedSize _ _ testAt,columnSize,?_⟩
  · simpa only [NativeGoldBatchPcsProgram.Prepared.random,List.length_map,Nat.mul_comm] using randomSize
  · intro response included
    have weightMem := (List.of_mem_zip included).1
    have evalMem := (List.of_mem_zip included).2
    have structured := (NativeGoldBatchColumns.structured_spec _ _ _ structuredAt).2
    have encoded := NativeGoldBatchPcsProgram.encodeAll_spec _ _ _ _ evalAt
    obtain ⟨query,queryMem,computed⟩ := batch_related_left structured weightMem
    obtain ⟨row,_,rowAt⟩ := batch_related_left encoded evalMem
    change query ∈ List.ofFn _ at queryMem
    obtain ⟨group,rfl⟩ := List.mem_ofFn.mp queryMem
    let index := NativeGoldQueryGroups.representative ctx.parameters.leftVariables.val binding.queries group
    have valid := NativeGoldBatchPcsProgram.prepared_query_valid ctx world _ prepared index
    have arity := NativeGoldBatchFinishingMeaning.prepared_query_length ctx world _ prepared index
    have square : ctx.parameters.width.val*ctx.parameters.width.val < 2^64 := by
      have one : 1 ≤ 2^ctx.parameters.leftVariables.val := Nat.succ_le_of_lt (by positivity)
      calc
        _ = 1*(ctx.parameters.width.val*ctx.parameters.width.val) := by simp
        _ ≤ 2^ctx.parameters.leftVariables.val*(ctx.parameters.width.val*ctx.parameters.width.val) :=
          Nat.mul_le_mul_right _ one
        _ < 2^64 := by simpa only [Nat.mul_assoc] using spec.allocations.2.2.2.2.1
    have prefixBound : ctx.parameters.leftVariables.val ≤ (binding.queries.val.get index).models.length := by
      rw [arity]
      exact spec.basic.2.1
    obtain ⟨out,read,length⟩ := NativeGoldPcsArithmetic.structured_complete _ _ _ spec.basic.1 square prefixBound valid
    change NativeGoldPcsArithmetic.structured _ _ (binding.queries.val.get index).models = some response.1 at computed
    have same := Option.some.inj (computed.symm.trans read)
    exact ⟨by rw [same,length,sizes.2.2.2.1],encodedSize _ _ rowAt⟩

/-- Prepared batch dimensions justify the extracted worker address and
both reads at that address in the test and grouped response buffers. -/
theorem prepared_batch_response_reads {T : Type} (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (job : NativeGoldColumnWorker.Job) (member : job ∈ work.jobs)
    (response : NativeGoldBatchColumnWorker.Response) (group : response ∈ work.groups)
    (test evaluation : Slice T) (testSize : test.length = work.test.length)
    (evalSize : evaluation.length = response.2.length)
    (lane stride index blockWidth coordinate : Std.Usize)
    (strideValue : stride.val = work.geometry.stride)
    (indexValue : index.val = job.index)
    (blockValue : blockWidth.val = work.geometry.blockWidth)
    (inLane : lane.val < work.width) (inBlock : coordinate.val < blockWidth.val) :
    ∃ address, statement.single_response_address lane stride index blockWidth coordinate = ok address ∧
      address.val = lane.val * work.geometry.stride + job.index * work.geometry.blockWidth + coordinate.val ∧
      ∃ (testBound : address.val < test.length) (evalBound : address.val < evaluation.length),
        test.index_usize address = ok (test.val[address.val]'testBound) ∧
        evaluation.index_usize address = ok (evaluation.val[address.val]'evalBound) := by
  obtain ⟨layout, inColumn, _, testWords, _, groups⟩ :=
    prepared_batch_worker_shape ctx world work prepared tables message block blowup constructed job member
  have evalWords := (groups response group).2
  obtain ⟨address, computed, value, testBound, evalBound, testRead, evalRead⟩ :=
    single_response_reads test evaluation lane stride index blockWidth coordinate work.width work.geometry.blocks
      (by rw [strideValue, blockValue, layout]) inLane (by rwa [indexValue]) inBlock
      (by rw [testSize, testWords, strideValue]) (by rw [evalSize, evalWords, testSize, testWords])
  exact ⟨address, computed, by simpa only [strideValue, indexValue, blockValue] using value,
    testBound, evalBound, testRead, evalRead⟩

/-- For a prepared batch, every lane of either the random-test weights or
a grouped response's weights and every column cell it multiplies are
readable by the extracted Rust dot-product operands. -/
theorem prepared_batch_dot_product_reads {T : Type} (copyInst : core.marker.Copy T)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (job : NativeGoldColumnWorker.Job) (member : job ∈ work.jobs)
    (weights values : Slice T) (valuesSize : values.length = job.column.values.val.length)
    (weightsSize : weights.length = work.random.length ∨
      ∃ response ∈ work.groups, weights.length = response.1.length)
    (lane rows width row blockWidth coordinate : Std.Usize)
    (rowsValue : rows.val = work.geometry.rows) (widthValue : width.val = work.width)
    (blockValue : blockWidth.val = work.geometry.blockWidth)
    (inLane : lane.val < width.val) (inRow : row.val < rows.val) (inBlock : coordinate.val < blockWidth.val) :
    (∃ part, statement.single_weight_lane weights lane rows = ok part ∧
      part.val = weights.val.slice (lane.val * rows.val) ((lane.val + 1) * rows.val) ∧
      part.length = rows.val) ∧
    (∃ fit : row.val * blockWidth.val + coordinate.val < values.length,
      statement.single_column_cell copyInst values row blockWidth coordinate =
        ok (values.val[row.val * blockWidth.val + coordinate.val]'fit)) := by
  obtain ⟨_, _, randomWords, _, columnWords, groups⟩ :=
    prepared_batch_worker_shape ctx world work prepared tables message block blowup constructed job member
  have weightWords : weights.length = work.width * work.geometry.rows := by
    rcases weightsSize with random | ⟨response, group, grouped⟩
    · exact random.trans randomWords
    · exact grouped.trans (groups response group).1
  exact ⟨single_weight_lane weights lane rows width inLane (by rw [widthValue, rowsValue, weightWords]),
    single_column_cell copyInst values row blockWidth coordinate rows.val inRow inBlock
      (by rw [valuesSize, columnWords, rowsValue, blockValue])⟩

/-- The batch worker's native Goldilocks fold computes the modeled dot
product for either the random-test weights or a grouped response. -/
theorem prepared_batch_dot_product (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (job : NativeGoldColumnWorker.Job) (member : job ∈ work.jobs)
    (weights values : List Std.U64) (models : List NativeFieldRepresentation.GoldWord)
    (weightValues : weights.map (fun w => w.bv.toFin) = models)
    (columnValues : values.map (fun w => w.bv.toFin) = job.column.values.val)
    (selected : models = work.random ∨ ∃ response ∈ work.groups, models = response.1)
    (lane coordinate : Nat) (inLane : lane < work.width) (inBlock : coordinate < work.geometry.blockWidth) :
    let pairs := List.ofFn (fun row : Fin work.geometry.rows =>
      (weights[lane * work.geometry.rows + row.val]?.getD 0#u64,
        values[row.val * work.geometry.blockWidth + coordinate]?.getD 0#u64))
    ∃ out, pairs.foldlM (fun acc pair => singleDotStep acc pair.1 pair.2) 0#u64 = ok out ∧
      out.bv.toFin = NativeGoldColumnChecks.dot work.geometry.rows work.geometry.blockWidth
        models job.column.values.val lane coordinate := by
  obtain ⟨_, _, randomWords, _, columnWords, groups⟩ :=
    prepared_batch_worker_shape ctx world work prepared tables message block blowup constructed job member
  have modelSize : models.length = work.width * work.geometry.rows := by
    rcases selected with random | ⟨response, group, grouped⟩
    · rw [random, randomWords]
    · rw [grouped, (groups response group).1]
  have weightsSize : weights.length = work.width * work.geometry.rows := by
    rw [← modelSize, ← weightValues, List.length_map]
  have valuesSize : values.length = work.geometry.rows * work.geometry.blockWidth := by
    rw [← columnWords, ← columnValues, List.length_map]
  simpa only [weightValues, columnValues] using single_dot_coordinate work.geometry.rows
    work.geometry.blockWidth lane coordinate work.width weights values inLane inBlock weightsSize valuesSize

/-- The native predicate used for every Hadamard source requires both
parameter dimensions to match the shape. -/
theorem relation_source_dimensions (v w sv sw : Std.Usize) :
    statement.wrong_relation_source v w sv sw = ok false ↔ v.val = sv.val ∧ w.val = sw.val := by
  have same (a b : Std.Usize) : a.val = b.val ↔ a = b :=
    ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
  rw [same, same]
  by_cases hv : v = sv <;> by_cases hw : w = sw <;>
    simp [statement.wrong_relation_source,hv,hw]

/-- After shape validation and the source-count checks, the modeled preflight
passes exactly when every native per-source dimension comparison passes. -/
theorem relation_source_list {C : Type} (shape : NativeGoldPackedShape.Shape)
    (sources : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle C))
    (admitted : NativeGoldPackedShape.Admitted shape)
    (count : sources.val.length = shape.numFactors.val) (present : sources.val ≠ [])
    (vars width : NativeSharedLookupParent.Oracle C → Std.Usize) (sv sw : Std.Usize)
    (readShapeVars : sv.val = shape.numVariables.val) (readShapeWidth : sw.val = shape.width.val)
    (readVars : ∀ s ∈ sources.val, (vars s).val = s.parameters.numVariables.val)
    (readWidth : ∀ s ∈ sources.val, (width s).val = s.parameters.width.val) :
    NativeGoldRelationPreflight.sourceCheck shape sources = true ↔
      ∀ s ∈ sources.val, statement.wrong_relation_source (vars s) (width s) sv sw = ok false := by
  rw [NativeGoldRelationPreflight.sourceCheck_iff]
  rw [and_iff_right admitted,and_iff_right count,and_iff_right present]
  apply forall_congr'
  intro s
  apply forall_congr'
  intro member
  rw [relation_source_dimensions,readVars s member,readWidth s member,readShapeVars,readShapeWidth]
  simp only [Fin.val_inj]

/-- A failing native source comparison rejects before any source context is queried. -/
theorem relation_source_rejection {M : Type} (ctx : NativeGoldRelationVerification.Context)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M)
    (source : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) (member : source ∈ ctx.sources.val) (v w sv sw : Std.Usize)
    (rv : v.val = source.parameters.numVariables.val) (rw' : w.val = source.parameters.width.val)
    (rsv : sv.val = ctx.shape.numVariables.val) (rsw : sw.val = ctx.shape.width.val)
    (failed : statement.wrong_relation_source v w sv sw ≠ ok false) :
    NativeGoldRelationVerification.program ctx choose memory = .pure (.preflight ctx.parent) := by
  have reject : NativeGoldRelationPreflight.sourceCheck ctx.shape ctx.sources ≠ true := by
    intro passed
    obtain ⟨hv,hw⟩ := (NativeGoldRelationPreflight.sourceCheck_iff _ _).mp passed |>.2.2.2 source member
    exact failed ((relation_source_dimensions _ _ _ _).mpr
      ⟨rv.trans ((congrArg Fin.val hv).trans rsv.symm),
       rw'.trans ((congrArg Fin.val hw).trans rsw.symm)⟩)
  unfold NativeGoldRelationVerification.program NativeGoldRelationPreflight.begin
  rw [ite_eq_right reject]
  split <;> rfl

/-- The pinned parent binding checks every source length before appending
its transcript message. This includes the full final accumulator. -/
theorem parent_source_counts {C F : Type} (co ev inputs acc : Slice C) (finalAcc : Slice F) :
    statement.wrong_source_counts co ev inputs acc finalAcc 17#usize 1024#usize = ok false ↔
      co.val.length = 17 ∧ ev.val.length = 17 ∧ inputs.val.length = 2 ∧
      acc.val.length = 4 ∧ finalAcc.val.length = 2048 := by
  obtain ⟨m,mul,mv⟩ := WP.spec_imp_exists (Usize.mul_spec (x := 2#usize) (y := 1024#usize) (by scalar_tac))
  have count {T : Type} (v : Slice T) (n : Std.Usize) : v.len = n ↔ v.val.length = n.val := by
    constructor
    · intro eq
      exact congrArg UScalar.val eq
    · intro eq
      apply UScalar.eq_of_val_eq
      exact eq
  have size : m.val = 2048 := mv
  have finalSize := count finalAcc m
  rw [size] at finalSize
  change _ ↔ co.val.length = (17#usize).val ∧ ev.val.length = (17#usize).val ∧
    inputs.val.length = (2#usize).val ∧ acc.val.length = (4#usize).val ∧ finalAcc.val.length = 2048
  rw [← count, ← count, ← count, ← count, ← finalSize]
  simp only [statement.wrong_source_counts,mul,bind_tc_ok]
  by_cases c : co.len = 17#usize <;> by_cases e : ev.len = 17#usize <;>
    by_cases i : inputs.len = 2#usize <;> by_cases a : acc.len = 4#usize <;>
    by_cases f : finalAcc.len = m <;> simp [c,e,i,a,f]

private theorem digit_step (x : Std.U128) (c : Std.Usize) :
    statement.digit_count_loop 256#usize x c =
      match statement.digit_count_loop.body 256#usize x c with
      | ok (.cont (y,i)) => statement.digit_count_loop 256#usize y i
      | ok (.done n) => ok n
      | fail e => fail e
      | div => div := by
  unfold statement.digit_count_loop
  rw [loop]
  dsimp only
  cases step : statement.digit_count_loop.body 256#usize x c with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

private theorem digit_next (x y : Std.U128) (c n : Std.Usize) (nz : x ≠ 0#u128)
    (divided : x / 256#u128 = ok y) (inc : c.val + 1 = n.val) :
    statement.digit_count_loop 256#usize x c = statement.digit_count_loop 256#usize y n := by
  have cast : UScalar.cast .U128 256#usize = 256#u128 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    rfl
  obtain ⟨k,add,kv⟩ := WP.spec_imp_exists (Usize.add_spec (x := c) (y := 1#usize) (by scalar_tac))
  have eq : k = n := UScalar.eq_of_val_eq (kv.trans inc)
  subst k
  rw [digit_step]
  simp [statement.digit_count_loop.body,nz,cast,lift,divided,add]

theorem gold_digit_count : statement.digit_count 18446744069414584321#u128 nativeRadix = ok 8#usize := by
  change statement.digit_count_loop 256#usize 18446744069414584320#u128 0#usize = _
  calc
    _ = statement.digit_count_loop 256#usize 72057594021150720#u128 1#usize := digit_next _ _ _ _ (by decide) (by rfl') rfl
    _ = statement.digit_count_loop 256#usize 281474976645120#u128 2#usize := digit_next _ _ _ _ (by decide) (by rfl') rfl
    _ = statement.digit_count_loop 256#usize 1099511627520#u128 3#usize := digit_next _ _ _ _ (by decide) (by rfl') rfl
    _ = statement.digit_count_loop 256#usize 4294967295#u128 4#usize := digit_next _ _ _ _ (by decide) (by rfl') rfl
    _ = statement.digit_count_loop 256#usize 16777215#u128 5#usize := digit_next _ _ _ _ (by decide) (by rfl') rfl
    _ = statement.digit_count_loop 256#usize 65535#u128 6#usize := digit_next _ _ _ _ (by decide) (by rfl') rfl
    _ = statement.digit_count_loop 256#usize 255#u128 7#usize := digit_next _ _ _ _ (by decide) (by rfl') rfl
    _ = statement.digit_count_loop 256#usize 0#u128 8#usize := digit_next _ _ _ _ (by decide) (by rfl') rfl
    _ = _ := by rw [digit_step]; rfl'
/-- For the calibrated digit count the extracted guard always returns a
Boolean, including for proof arrays of the wrong lengths. -/
theorem parent_child_counts_value {N R : Type} (proof : statement.ChildCounts N R) :
    statement.wrong_child_counts proof 8#usize =
      ok (decide (proof.ntt.val.length ≠ 17 ∨ proof.decomposition.val.length ≠ 2)) := by
  obtain ⟨m,mul,mv⟩ := WP.spec_imp_exists (Usize.mul_spec (x := 2#usize) (y := 8#usize) (by scalar_tac))
  have sixteen : m.val = 16 := mv
  obtain ⟨a,add,av⟩ := WP.spec_imp_exists (Usize.add_spec (x := m) (y := 1#usize) (by scalar_tac))
  have seventeen : a.val = 17 := by scalar_tac
  have count {T : Type} (v : alloc.vec.Vec T) (n : Std.Usize) :
      alloc.vec.Vec.len v = n ↔ v.val.length = n.val := by
    constructor
    · intro h
      exact congrArg UScalar.val h
    · intro h
      apply UScalar.eq_of_val_eq
      exact h
  have left := count proof.ntt a
  rw [seventeen] at left
  have right : alloc.vec.Vec.len proof.decomposition = 2#usize ↔ proof.decomposition.val.length = 2 :=
    count _ _
  simp only [ne_eq, ← left, ← right]
  simp only [statement.wrong_child_counts,mul,add,bind_tc_ok]
  by_cases nt : alloc.vec.Vec.len proof.ntt = a <;>
    by_cases rd : alloc.vec.Vec.len proof.decomposition = 2#usize <;> simp [nt,rd]

/-- The classical backend expects seventeen NTT children and two decomposition children. -/
theorem parent_child_counts {N R : Type} (proof : statement.ChildCounts N R) :
    statement.wrong_child_counts proof 8#usize = ok false ↔
      proof.ntt.val.length = 17 ∧ proof.decomposition.val.length = 2 := by
  rw [parent_child_counts_value]
  simp

/-- After parent binding, a native count rejection for the same child
lengths exits the calibrated modeled verifier before any further query. -/
theorem parent_count_rejection {N R A B M : Type} (native : statement.ChildCounts N R)
    (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup)
    (proof : NativeGoldPbsHadamardEntry.Proof A B) (execution : NativeGoldPbsHadamardEntry.Execution)
    (before : NativeGoldPbsInnerBinding.Output) (choose : NativeGoldPcsProgram.Scheduler M) (memory : M)
    (cfg : setup.config = ⟨1024,728,8,5,1,1⟩)
    (ntt : native.ntt.val.length = proof.ntt.val.length)
    (radix : native.decomposition.val.length = proof.decomposition.val.length)
    (rejected : statement.wrong_child_counts native 8#usize = ok true) :
    NativeGoldPbsHadamardEntry.afterBinding pp setup proof execution before choose memory =
      .pure (.childrenRejected before) := by
  have geometry : NativeGoldPbsValidation.decomposition setup.config = some (2097152,8) := by
    rw [cfg]
    decide +kernel
  have bad : proof.ntt.val.length ≠ 17 ∨ proof.decomposition.val.length ≠ 2 := by
    by_contra! good
    have passed := (parent_child_counts native).2 ⟨ntt.trans good.1,radix.trans good.2⟩
    rw [rejected] at passed
    cases Result.ok.inj passed
  unfold NativeGoldPbsHadamardEntry.afterBinding
  rw [geometry]
  exact ite_eq_left bad

/-- Passing the extracted count guard selects the modeled public-key and
Hadamard continuation with the calibrated logical length and caller memory. -/
theorem parent_count_pass {N R A B M : Type} (native : statement.ChildCounts N R)
    (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup)
    (proof : NativeGoldPbsHadamardEntry.Proof A B) (execution : NativeGoldPbsHadamardEntry.Execution)
    (before : NativeGoldPbsInnerBinding.Output) (choose : NativeGoldPcsProgram.Scheduler M) (memory : M)
    (cfg : setup.config = ⟨1024,728,8,5,1,1⟩)
    (ntt : native.ntt.val.length = proof.ntt.val.length)
    (radix : native.decomposition.val.length = proof.decomposition.val.length)
    (passed : statement.wrong_child_counts native 8#usize = ok false) :
    NativeGoldPbsHadamardEntry.afterBinding pp setup proof execution before choose memory =
      OracleProgram.bind (NativeGoldPbsParameters.publicKey (pp 2) setup.br.context setup.br.roots)
        (fun keys => match keys with
          | none => .pure (.keyRejected before)
          | some keys => match NativeGoldPbsHadamardContext.construct
              (NativeGoldPbsHadamardEntry.input pp setup proof.sources 2097152)
              (NativeGoldPbsHadamardEntry.runtime execution before proof) with
            | none => .pure (.constructionRejected before)
            | some built => OracleProgram.bind (NativeGoldRelationVerification.program built.context choose memory)
                (fun result => .pure (.entered before keys built result))) := by
  have geometry : NativeGoldPbsValidation.decomposition setup.config = some (2097152,8) := by
    rw [cfg]
    decide +kernel
  obtain ⟨n,r⟩ := (parent_child_counts native).1 passed
  have good : ¬ (proof.ntt.val.length ≠ 17 ∨ proof.decomposition.val.length ≠ 2) := by
    simp [ntt.symm.trans n,radix.symm.trans r]
  unfold NativeGoldPbsHadamardEntry.afterBinding
  rw [geometry]
  exact ite_eq_right good

/-- Exact bytes passed to the hash by the calibrated source-role parameters.
The root is the word from the pinned Rust root finder. -/
theorem calibrated_key_context_bytes :
    NativeGoldPbsParameters.contextInput
      ⟨19,4,9,544,⟨1024,4,256,512,NativeBrakedownContext.modulus,⟨rootWord9,by decide⟩⟩⟩ =
      nativeKeyContextBytes := by decide +kernel

/-- Serialized hash inputs in native profile allocation order, including
the distinct final roles that share the same small transform domain. -/
theorem calibrated_role_context_bytes :
    List.map NativeGoldPbsParameters.contextInput
      [⟨19,4,9,544,⟨1024,4,256,512,NativeBrakedownContext.modulus,⟨rootWord9,by decide⟩⟩⟩,
       ⟨21,3,10,544,⟨2048,4,512,1024,NativeBrakedownContext.modulus,⟨rootWord10,by decide⟩⟩⟩,
       ⟨9,4,4,544,⟨32,4,8,32,NativeBrakedownContext.modulus,⟨rootWord5,by decide⟩⟩⟩,
       ⟨11,3,5,544,⟨64,4,16,32,NativeBrakedownContext.modulus,⟨rootWord5,by decide⟩⟩⟩] =
      nativeRoleInputs := by decide +kernel

private def parentCollect (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) :
    List (Fin 4) → OracleProgram.Program (Option (List NativeRootMessage.Digest))
  | [] => .pure (some [])
  | i :: rest => OracleProgram.bind (singleContextProgram singleCodeDescription.row (role i)) (fun digest =>
    match digest with
    | none => .pure none
    | some digest => OracleProgram.bind (parentCollect role rest) (fun tail => .pure (tail.map (digest :: ·))))

private theorem parent_collect_exact (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (indices : List (Fin 4)) : parentCollect role indices = NativeGoldPbsParameters.collect (indices.map role) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    simp only [parentCollect,List.map_cons,NativeGoldPbsParameters.collect,single_code_description_exact,
      single_context_program_exact,ih]
    rfl

def parentRoleContexts (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) :
    OracleProgram.Program (Option (NativePrefixCodec.Vector NativeRootMessage.Digest)) :=
  OracleProgram.bind (parentCollect role nativeParentRoles) (fun result => match result with
    | none => .pure none
    | some digests => if fits : digests.length < 2^64 then .pure (some ⟨digests,fits⟩) else .pure none)

def parentRoles (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) : NativeGoldPbsParameters.Roles :=
  fun i => role (ClassicalGoldRoleBundle.roleIndex (NativeGoldPbsParameters.stages i))

theorem parent_role_contexts_exact (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) :
    parentRoleContexts role = NativeGoldPbsParameters.contexts (parentRoles role) := by
  have order : List.ofFn (fun i => ClassicalGoldRoleBundle.roleIndex (NativeGoldPbsParameters.stages i)) =
      nativeParentRoles := parent_context_role_order
  simp only [parentRoleContexts,parent_collect_exact,← order,List.map_ofFn,NativeGoldPbsParameters.contexts]
  rfl

private def parentWireSlice {T : Type} (target : System.Platform.numBits = 64) (v : NativePrefixCodec.Vector T) : Slice T :=
  ⟨v.val,by have cap := Usize.max_succ_eq_pow; rw [target] at cap; have := v.property; omega⟩

private def parentSourceGate (target : System.Platform.numBits = 64) (setup : NativeGoldPbsSetupWire.Setup)
    (sources : NativeGoldPbsSetupWire.Sources) : Result Bool := do
  let digits ← statement.digit_count 18446744069414584321#u128 nativeRadix
  let twice ← 2#usize * digits
  let count ← twice + 1#usize
  statement.wrong_source_counts (parentWireSlice target sources.coefficients) (parentWireSlice target sources.evaluations)
    (parentWireSlice target sources.inputs) (parentWireSlice target sources.accumulators) (parentWireSlice target sources.finalAccumulator)
    count ⟨BitVec.ofNat _ setup.config.n.val⟩

private theorem parent_source_gate_exact (target : System.Platform.numBits = 64) (setup : NativeGoldPbsSetupWire.Setup)
    (sources : NativeGoldPbsSetupWire.Sources) (cfg : setup.config = ⟨1024,728,8,5,1,1⟩) :
    parentSourceGate target setup sources = ok false ↔ NativeGoldPbsInnerBinding.counts setup sources 8 = true := by
  obtain ⟨twice,mul,val⟩ := WP.spec_imp_exists (Usize.mul_spec (x := 2#usize) (y := 8#usize) (by scalar_tac))
  obtain ⟨count,add,sum⟩ := WP.spec_imp_exists (Usize.add_spec (x := twice) (y := 1#usize) (by scalar_tac))
  have size : count = 17#usize := UScalar.eq_of_val_eq (by scalar_tac)
  have n : (⟨BitVec.ofNat _ setup.config.n.val⟩ : Std.Usize) = 1024#usize := by
    apply UScalar.eq_of_val_eq
    have value : setup.config.n.val = 1024 := by rw [cfg]; decide
    change setup.config.n.val % 2^System.Platform.numBits = _
    rw [value,target]
    rfl
  rw [parentSourceGate,gold_digit_count,bind_tc_ok,mul,bind_tc_ok,add,bind_tc_ok,size,n]
  change statement.wrong_source_counts _ _ _ _ _ 17#usize 1024#usize = ok false ↔ _
  rw [parent_source_counts]
  simp only [parentWireSlice,NativeGoldPbsInnerBinding.counts,cfg,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  rfl

private def validationTasks : List (NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored × (Unit → Bool)) →
    OracleProgram.Program Bool
  | [] => .pure true
  | task :: rest => if task.2 () then
      OracleProgram.bind (singleContextProgram singleCodeDescription.row task.1) (fun digest =>
        match digest with | none => .pure false | some _ => validationTasks rest)
    else .pure false

private theorem validation_tasks_exact (tasks) :
    validationTasks tasks = NativeGoldPbsValidation.checkTasks tasks := by
  induction tasks with
  | nil => rfl
  | cons task rest ih =>
    simp only [validationTasks,NativeGoldPbsValidation.checkTasks,single_code_description_exact,
      single_context_program_exact,ih]
    rfl

private theorem digest_byte_zip_eq (left right : List Std.U8) (size : left.length = right.length) :
    (left.zip right).allM (fun pair => ok (decide (pair.1.val = pair.2.val))) =
      ok (decide (left = right)) := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons _ _ => cases size
  | cons head rest ih =>
    cases right with
    | nil => cases size
    | cons first tail =>
      have length : rest.length = tail.length := Nat.succ.inj size
      by_cases same : head.val = first.val
      · have word : head = first := UScalar.eq_of_val_eq same
        subst first
        simp [List.allM_cons, ih tail length]
      · have word : head ≠ first := fun eq => same (congrArg UScalar.val eq)
        simp [List.allM_cons, same, word, pure]

private theorem native_digest_equal (a b : statement.Digest512) :
    statement.Digest512.Insts.CoreCmpPartialEqDigest512.eq a b = ok (decide (a.val = b.val)) := by
  have len : a.val.length = b.val.length := a.property.trans b.property.symm
  simp [statement.Digest512.Insts.CoreCmpPartialEqDigest512.eq,
    core.array.equality.PartialEqArray.eq, Array.length, len, digest_byte_zip_eq _ _ len]

private theorem native_digest_mismatch (a b : statement.Digest512) :
    statement.Digest512.Insts.CoreCmpPartialEqDigest512.ne a b = ok (decide (a.val ≠ b.val)) := by
  simp [statement.Digest512.Insts.CoreCmpPartialEqDigest512.ne, native_digest_equal]

/-- The native profile guard compares both identifier arrays byte for byte. -/
theorem profile_mismatch_exact (id setup proof : statement.Digest512) :
    statement.profile_mismatch id setup proof = ok (decide (id.val ≠ setup.val ∨ id.val ≠ proof.val)) := by
  by_cases same : id.val = setup.val <;> simp [statement.profile_mismatch, native_digest_mismatch, same]

private def nativeProfileDigest (digest : NativeRootMessage.Digest) : statement.Digest512 :=
  Array.make 64#usize (List.ofFn (fun i => (⟨BitVec.ofFin (digest i)⟩ : Std.U8))) (by simp)

private theorem nativeProfileDigest_injective :
    Function.Injective (fun digest => (nativeProfileDigest digest).val) := by
  intro first second equal
  have bytes := congrArg (List.map wireByte) equal
  simp only [nativeProfileDigest, Array.make, List.map_ofFn, Function.comp_def, wireByte] at bytes
  exact NativeByteCodec.digest.encode_injective (by
    simpa only [NativeByteCodec.digest_encode] using bytes)

/-- Use the extracted Rust byte comparison on the canonical array for each modeled digest. -/
def nativeDigestComparison : core.cmp.PartialEq NativeRootMessage.Digest NativeRootMessage.Digest where
  eq left right := statement.Digest512.Insts.CoreCmpPartialEqDigest512.eq
    (nativeProfileDigest left) (nativeProfileDigest right)
  ne left right := statement.Digest512.Insts.CoreCmpPartialEqDigest512.ne
    (nativeProfileDigest left) (nativeProfileDigest right)

theorem native_digest_comparison_eq (left right : NativeRootMessage.Digest) :
    nativeDigestComparison.eq left right = ok (left == right) := by
  change statement.Digest512.Insts.CoreCmpPartialEqDigest512.eq
    (nativeProfileDigest left) (nativeProfileDigest right) = _
  simp only [native_digest_equal, nativeProfileDigest_injective.eq_iff]
  rfl

theorem native_digest_comparison_ne (left right : NativeRootMessage.Digest) :
    nativeDigestComparison.ne left right = ok (decide (right ≠ left)) := by
  change statement.Digest512.Insts.CoreCmpPartialEqDigest512.ne
    (nativeProfileDigest left) (nativeProfileDigest right) = _
  rw [native_digest_mismatch]
  by_cases same : left = right
  · subst right
    simp
  · have encoded : (nativeProfileDigest left).val ≠ (nativeProfileDigest right).val :=
      fun equal => same (nativeProfileDigest_injective equal)
    simp [encoded, Ne.symm same]

private def nativeBootstrapKeyContextRejected (actual expected : NativeRootMessage.Digest) : Bool :=
  match statement.bootstrap_key_context_mismatch (nativeProfileDigest actual) (nativeProfileDigest expected) with
  | ok rejected => rejected
  | _ => true

/-- The extracted native key-context guard compares the two complete digests. -/
theorem native_bootstrap_key_context_exact (actual expected : NativeRootMessage.Digest) :
    nativeBootstrapKeyContextRejected actual expected = decide (actual ≠ expected) := by
  classical
  unfold nativeBootstrapKeyContextRejected
  simp only [statement.bootstrap_key_context_mismatch, native_digest_mismatch]
  apply Bool.decide_congr
  exact not_congr nativeProfileDigest_injective.eq_iff

private def parentKeySources (key : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (expected : NativeRootMessage.Digest) (roots : NativePrefixCodec.Vector NativeRootMessage.Digest) :=
  OracleProgram.bind (singleContextProgram singleCodeDescription.row key) (fun digest =>
    match digest with
    | none => .pure none
    | some digest => .pure (if nativeBootstrapKeyContextRejected digest expected then none
        else some (NativeGoldPbsParameters.publicSources key roots)))

private theorem parent_key_sources_exact (key : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (expected : NativeRootMessage.Digest) (roots : NativePrefixCodec.Vector NativeRootMessage.Digest) :
    parentKeySources key expected roots = NativeGoldPbsParameters.publicKey key expected roots := by
  simp only [parentKeySources, single_code_description_exact, single_context_program_exact,
    NativeGoldPbsParameters.publicKey, native_bootstrap_key_context_exact, decide_eq_true_eq]
  apply congrArg (OracleProgram.bind _)
  funext digest
  cases digest with
  | none => rfl
  | some digest => by_cases same : digest = expected <;> simp [same]

/-- The key-context guard rejects using only the observations from
computing the actual key context. -/
theorem native_bootstrap_key_context_rejected
    (key : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (expected digest : NativeRootMessage.Digest) (roots : NativePrefixCodec.Vector NativeRootMessage.Digest)
    (world : InputIndexedOracle.World) (log : List NativeTranscript.Observation)
    (computed : (OracleProgram.run (singleContextProgram singleCodeDescription.row key) world).run = (some digest, log))
    (mismatch : nativeBootstrapKeyContextRejected digest expected = true) :
    (OracleProgram.run (parentKeySources key expected roots) world).run = (none, log) := by
  simp only [parentKeySources, OracleProgram.run_bind, ObservationReplay.run_bind, computed,
    mismatch, ite_true, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- A matching key context retains the computed context log and produces
one oracle per original root, in source order and with the same parameters. -/
theorem native_bootstrap_key_context_accepted
    (key : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (expected digest : NativeRootMessage.Digest) (roots : NativePrefixCodec.Vector NativeRootMessage.Digest)
    (world : InputIndexedOracle.World) (log : List NativeTranscript.Observation)
    (computed : (OracleProgram.run (singleContextProgram singleCodeDescription.row key) world).run = (some digest, log))
    (matched : nativeBootstrapKeyContextRejected digest expected = false) :
    let sources := NativeGoldPbsParameters.publicSources key roots
    (OracleProgram.run (parentKeySources key expected roots) world).run = (some sources, log) ∧
      sources.val.map NativeSharedLookupParent.Oracle.root = roots.val ∧
      sources.val.map NativeSharedLookupParent.Oracle.parameters = List.replicate roots.val.length key := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [parentKeySources, OracleProgram.run_bind, ObservationReplay.run_bind, computed,
      matched, Bool.false_eq_true, ite_false, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]
  · simp [NativeGoldPbsParameters.publicSources, List.map_map, Function.comp_def]
  · simp only [NativeGoldPbsParameters.publicSources, List.map_map, Function.comp_def, List.map_const']

open NativeGoldPbsValidation in
def calibratedCanonicalSetup (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup) : OracleProgram.Program Bool :=
  match nativeDimensions (pp 2).width with
  | none => .pure false
  | some dims =>
      let tasks := (List.ofFn (fun index : Fin 4 =>
        let parameter := (![pp 2,pp 5,pp 13,pp 16] : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) index
        (parameter,fun _ => (if index.val%2 = 0 then decide (parameter.width = (pp 2).width)
          else decide (0 < parameter.width.val ∧ parameter.width.val ≤ (pp 2).width.val)) &&
          decide (parameter.numVariables = dims index))))
      OracleProgram.bind (validationTasks tasks) (fun valid => if valid then
        OracleProgram.bind (parentKeySources (pp 2) setup.br.context setup.br.roots) (fun binary => match binary with
          | none => .pure false
          | some _ => OracleProgram.bind (parentKeySources (pp 13) setup.ks.context setup.ks.roots) (fun switching => .pure switching.isSome))
        else .pure false)

private theorem calibrated_canonical_setup_exact (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup)
    (cfg : setup.config = ⟨1024,728,8,5,1,1⟩) :
    calibratedCanonicalSetup pp setup = NativeGoldPbsValidation.canonicalSetup pp setup := by
  unfold calibratedCanonicalSetup NativeGoldPbsValidation.canonicalSetup
  simp only [native_dimensions_exact,← cfg,validation_tasks_exact,parent_key_sources_exact]
  rfl

open NativeGoldPbsValidation in
def calibratedValidate (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup) : OracleProgram.Program Bool :=
  match nativeDimensions (pp 0).width with
  | none => .pure false
  | some dims => if (pp 0).width.val < 3 then .pure false else
      OracleProgram.bind (validationTasks (sourceTasks (pp 0).width (dims 0) (NativeGoldPbsParameters.main pp))) (fun main =>
        if !main then .pure false else
        OracleProgram.bind (validationTasks [helperTask (pp 0).width (dims 1) (pp 5),helperTask (pp 0).width (dims 3) (pp 16)]) (fun helpers =>
          if !helpers then .pure false else
          match nativeDecomposition with
          | none => .pure false
          | some (_,digits) => if setup.br.roots.val.length ≠ 2*digits.val ∨ setup.br.polynomialSize ≠ setup.config.n ∨
              setup.br.rounds ≠ setup.config.lwe ∨ setup.br.basisBits ≠ setup.config.brBits then .pure false else
            OracleProgram.bind (validationTasks (sourceTasks (pp 0).width (dims 2) (NativeGoldPbsParameters.finalSources pp))) (fun finalValid =>
              if !finalValid then .pure false else
              OracleProgram.bind (calibratedCanonicalSetup pp setup) (fun setupValid => if setupValid then .pure (nativeAllowances (pp 0).width).isSome else .pure false))))

theorem calibrated_validate_exact (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup)
    (cfg : setup.config = ⟨1024,728,8,5,1,1⟩) :
    calibratedValidate pp setup = NativeGoldPbsValidation.validate pp setup := by
  unfold calibratedValidate NativeGoldPbsValidation.validate
  simp only [NativeGoldPbsValidation.budget,native_allowances_exact,native_decomposition_exact _ cfg,native_dimensions_exact,← cfg,validation_tasks_exact,calibrated_canonical_setup_exact pp setup cfg]
  rfl

/-- Parent binding for the calibrated setup. The native counts run before
the ordered context queries, including repeated references to the same role. -/
def calibratedParentBinding (target : System.Platform.numBits = 64)
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (setup : NativeGoldPbsSetupWire.Setup) (st : NativeGoldPbsSetupWire.Statement)
    (sources : NativeGoldPbsSetupWire.Sources) (parent : NativeTranscript.Transcript) :
    OracleProgram.Program (Option NativeGoldPbsInnerBinding.Output) :=
  OracleProgram.bind (calibratedValidate (parentRoles role) setup) (fun valid =>
    if valid then match parentSourceGate target setup sources with
      | ok false => OracleProgram.bind (parentRoleContexts role) (fun contexts => .pure (contexts.map (fun digests =>
          ⟨parentBindingTranscript parent setup st sources digests,digests⟩)))
      | _ => .pure none
    else .pure none)

/-- Binding succeeds when setup validation succeeds, the extracted
source count check passes, and all role contexts are available. -/
theorem calibrated_parent_binding_status_iff
    (target : System.Platform.numBits = 64)
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (setup : NativeGoldPbsSetupWire.Setup) (st : NativeGoldPbsSetupWire.Statement)
    (sources : NativeGoldPbsSetupWire.Sources) (parent : NativeTranscript.Transcript)
    (world : InputIndexedOracle.World) :
    (OracleProgram.run (calibratedParentBinding target role setup st sources parent) world).run.1.isSome = true ↔
      (OracleProgram.run (calibratedValidate (parentRoles role) setup) world).run.1 = true ∧
      parentSourceGate target setup sources = ok false ∧
      ∃ digests, (OracleProgram.run (parentRoleContexts role) world).run.1 = some digests := by
  simp only [calibratedParentBinding, OracleProgram.run_bind, ObservationReplay.run_bind]
  cases (OracleProgram.run (calibratedValidate (parentRoles role) setup) world).run.1 with
  | false => simp [OracleProgram.run]; rfl
  | true =>
    cases parentSourceGate target setup sources with
    | fail error => simp [OracleProgram.run]; rfl
    | div => simp [OracleProgram.run]; rfl
    | ok rejected =>
      cases rejected with
      | true => simp [OracleProgram.run]; rfl
      | false =>
        simp only [ite_true, OracleProgram.run_bind, ObservationReplay.run_bind,
          OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]
        cases (OracleProgram.run (parentRoleContexts role) world).run.1 <;> simp

/-- Binding reaches the append exactly when validation, source counts,
and role-context collection succeed in order. -/
theorem parent_binding_guard_acceptance {C F E G : Type}
    (guards : core.ops.function.FnMut G Std.Usize (core.result.Result Unit E))
    (co ev inputs acc : Slice C) (finalAcc : Slice F) (countError : E) (native : G) :
    statement.parent_binding_guard guards co ev inputs acc finalAcc countError native = ok (.Ok ()) ↔
      ∃ validated collected,
        guards.call_mut native 0#usize = ok (.Ok (), validated) ∧
        statement.wrong_source_counts co ev inputs acc finalAcc 17#usize 1024#usize = ok false ∧
        guards.call_mut validated 1#usize = ok (.Ok (), collected) := by
  unfold statement.parent_binding_guard
  cases validation : guards.call_mut native 0#usize with
  | fail error => simp
  | div => simp
  | ok result =>
    obtain ⟨result, validated⟩ := result
    cases result with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok success =>
      cases success
      cases counts : statement.wrong_source_counts co ev inputs acc finalAcc 17#usize 1024#usize with
      | fail error => simp [core.result.Result.Insts.CoreOpsTry.branch]
      | div => simp [core.result.Result.Insts.CoreOpsTry.branch]
      | ok rejected =>
        cases rejected with
        | true => simp [core.result.Result.Insts.CoreOpsTry.branch]
        | false =>
          cases contexts : guards.call_mut validated 1#usize with
          | fail error => simp [contexts, core.result.Result.Insts.CoreOpsTry.branch]
          | div => simp [contexts, core.result.Result.Insts.CoreOpsTry.branch]
          | ok result =>
            obtain ⟨result, collected⟩ := result
            cases result with
            | Err error =>
              simp [contexts, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            | Ok success =>
              cases success
              simp [contexts, core.result.Result.Insts.CoreOpsTry.branch]

/-- Relate the extracted guard return to the modeled binding status on
the decoded source vectors, with state threaded between the callbacks. -/
theorem parent_binding_guard_status {E G : Type}
    (target : System.Platform.numBits = 64)
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (setup : NativeGoldPbsSetupWire.Setup) (st : NativeGoldPbsSetupWire.Statement)
    (sources : NativeGoldPbsSetupWire.Sources) (parent : NativeTranscript.Transcript)
    (world : InputIndexedOracle.World)
    (guards : core.ops.function.FnMut G Std.Usize (core.result.Result Unit E))
    (countError : E) (native : G)
    (cfg : setup.config = ⟨1024, 728, 8, 5, 1, 1⟩)
    (validation : (∃ validated, guards.call_mut native 0#usize = ok (.Ok (), validated)) ↔
      (OracleProgram.run (calibratedValidate (parentRoles role) setup) world).run.1 = true)
    (contexts : ∀ validated, guards.call_mut native 0#usize = ok (.Ok (), validated) →
      ((∃ collected, guards.call_mut validated 1#usize = ok (.Ok (), collected)) ↔
        ∃ digests, (OracleProgram.run (parentRoleContexts role) world).run.1 = some digests)) :
    statement.parent_binding_guard guards
      (parentWireSlice target sources.coefficients) (parentWireSlice target sources.evaluations)
      (parentWireSlice target sources.inputs) (parentWireSlice target sources.accumulators)
      (parentWireSlice target sources.finalAccumulator) countError native = ok (.Ok ()) ↔
      (OracleProgram.run (calibratedParentBinding target role setup st sources parent) world).run.1.isSome = true := by
  rw [parent_binding_guard_acceptance, calibrated_parent_binding_status_iff]
  have sourceCounts :
      statement.wrong_source_counts
        (parentWireSlice target sources.coefficients) (parentWireSlice target sources.evaluations)
        (parentWireSlice target sources.inputs) (parentWireSlice target sources.accumulators)
        (parentWireSlice target sources.finalAccumulator) 17#usize 1024#usize = ok false ↔
        parentSourceGate target setup sources = ok false := by
    rw [parent_source_counts, parent_source_gate_exact target setup sources cfg]
    simp only [parentWireSlice, NativeGoldPbsInnerBinding.counts, cfg, Bool.and_eq_true,
      decide_eq_true_eq, and_assoc]
    rfl
  constructor
  · rintro ⟨validated, collected, ran, counts, returned⟩
    exact ⟨validation.mp ⟨validated, ran⟩, sourceCounts.mp counts,
      (contexts validated ran).mp ⟨collected, returned⟩⟩
  · rintro ⟨valid, counts, digests⟩
    obtain ⟨validated, ran⟩ := validation.mpr valid
    obtain ⟨collected, returned⟩ := (contexts validated ran).mpr digests
    exact ⟨validated, collected, ran, sourceCounts.mpr counts, returned⟩

/-- Binding appends to the incoming transcript only after its guards.
The incoming transcript does not affect whether binding succeeds. -/
theorem calibrated_parent_binding_status_parent_independent
    (target : System.Platform.numBits = 64)
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (setup : NativeGoldPbsSetupWire.Setup) (st : NativeGoldPbsSetupWire.Statement)
    (sources : NativeGoldPbsSetupWire.Sources) (first second : NativeTranscript.Transcript)
    (world : InputIndexedOracle.World) :
    (OracleProgram.run (calibratedParentBinding target role setup st sources first) world).run.1.isSome =
    (OracleProgram.run (calibratedParentBinding target role setup st sources second) world).run.1.isSome := by
  apply Bool.eq_iff_iff.mpr
  exact (calibrated_parent_binding_status_iff target role setup st sources first world).trans
    (calibrated_parent_binding_status_iff target role setup st sources second world).symm

theorem calibrated_parent_binding_exact (target : System.Platform.numBits = 64)
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (setup : NativeGoldPbsSetupWire.Setup) (st : NativeGoldPbsSetupWire.Statement)
    (sources : NativeGoldPbsSetupWire.Sources) (parent : NativeTranscript.Transcript) (cfg : setup.config = ⟨1024,728,8,5,1,1⟩) :
    calibratedParentBinding target role setup st sources parent =
      NativeGoldPbsInnerBinding.start (parentRoles role) setup st sources parent := by
  have geometry : NativeGoldPbsValidation.decomposition setup.config = some (2097152,8) := by rw [cfg]; decide +kernel
  simp only [calibratedParentBinding,calibrated_validate_exact _ _ cfg,NativeGoldPbsInnerBinding.start,geometry,parent_role_contexts_exact,parent_binding_transcript_exact]
  apply congrArg (OracleProgram.bind _)
  funext valid
  cases valid with
  | false => rfl
  | true =>
    have gate := parent_source_gate_exact target setup sources cfg
    cases h : parentSourceGate target setup sources with
    | fail _ => simp_all
    | div => simp_all
    | ok bad => cases bad <;> simp_all

private def parentChildGate {N R : Type} (target : System.Platform.numBits = 64)
    (proof : NativeGoldPbsHadamardEntry.Proof N R) : Result Bool := do
  let digits ← statement.digit_count 18446744069414584321#u128 nativeRadix
  statement.wrong_child_counts ⟨⟨proof.ntt.val,(parentWireSlice target proof.ntt).property⟩,
    ⟨proof.decomposition.val,(parentWireSlice target proof.decomposition).property⟩⟩ digits

private theorem parent_child_gate_value {N R : Type} (target : System.Platform.numBits = 64)
    (proof : NativeGoldPbsHadamardEntry.Proof N R) :
    parentChildGate target proof =
      ok (decide (proof.ntt.val.length ≠ 17 ∨ proof.decomposition.val.length ≠ 2)) := by
  simp only [parentChildGate, gold_digit_count, bind_tc_ok, parent_child_counts_value]

private theorem parent_child_gate_exact {N R : Type} (target : System.Platform.numBits = 64)
    (proof : NativeGoldPbsHadamardEntry.Proof N R) :
    parentChildGate target proof = ok false ↔ proof.ntt.val.length = 17 ∧ proof.decomposition.val.length = 2 := by
  rw [parent_child_gate_value]
  simp

private def calibratedAfterBinding {N R M : Type} (target : System.Platform.numBits = 64)
    (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup)
    (proof : NativeGoldPbsHadamardEntry.Proof N R) (execution : NativeGoldPbsHadamardEntry.Execution)
    (binding : NativeGoldPbsInnerBinding.Output) (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) :
    OracleProgram.Program (NativeGoldPbsHadamardEntry.Outcome M) :=
  match parentChildGate target proof with
  | ok false => OracleProgram.bind (parentKeySources (pp 2) setup.br.context setup.br.roots) (fun keys =>
    match keys with
    | none => .pure (.keyRejected binding)
    | some keys =>
      match NativeGoldPbsHadamardContext.construct (NativeGoldPbsHadamardEntry.input pp setup proof.sources nativeSourceLength)
          (NativeGoldPbsHadamardEntry.runtime execution binding proof) with
      | none => .pure (.constructionRejected binding)
      | some built => OracleProgram.bind (NativeGoldRelationVerification.program built.context choose memory)
          (fun result => .pure (.entered binding keys built result)))
  | _ => .pure (.childrenRejected binding)

def calibratedHadamardEntry {N R M : Type} (target : System.Platform.numBits = 64)
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (setup : NativeGoldPbsSetupWire.Setup) (st : NativeGoldPbsSetupWire.Statement)
    (proof : NativeGoldPbsHadamardEntry.Proof N R) (execution : NativeGoldPbsHadamardEntry.Execution)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) : OracleProgram.Program (NativeGoldPbsHadamardEntry.Outcome M) :=
  OracleProgram.bind (calibratedParentBinding target role setup st proof.sources execution.parent) (fun binding =>
    match binding with
    | none => .pure .bindingRejected
    | some result => calibratedAfterBinding target (parentRoles role) setup proof execution result choose memory)

/-- The extracted native source-count guard rejects before querying the
ordered binding contexts. A child-count rejection keeps the binding log. -/
theorem calibrated_hadamard_count_rejections {N R M : Type} (target : System.Platform.numBits = 64)
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (setup : NativeGoldPbsSetupWire.Setup) (st : NativeGoldPbsSetupWire.Statement)
    (proof : NativeGoldPbsHadamardEntry.Proof N R) (execution : NativeGoldPbsHadamardEntry.Execution)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World) :
    let checked := (OracleProgram.run (calibratedValidate (parentRoles role) setup) world).run
    let bound := (OracleProgram.run (calibratedParentBinding target role setup st proof.sources execution.parent) world).run
    let result := (OracleProgram.run (calibratedHadamardEntry target role setup st proof execution choose memory) world).run
    (checked.1 = true → parentSourceGate target setup proof.sources = ok true →
      result = (.bindingRejected, checked.2)) ∧
    (∀ binding, bound.1 = some binding → parentChildGate target proof = ok true →
      result = (.childrenRejected binding, bound.2)) := by
  dsimp only
  constructor
  · intro valid badCount
    simp only [calibratedHadamardEntry, calibratedParentBinding, OracleProgram.run_bind,
      ObservationReplay.run_bind, valid, ite_true, badCount, OracleProgram.run,
      CanonicalTranscriptSampler.run_pure, List.append_nil]
  · intro binding bound badCount
    simp only [calibratedHadamardEntry, OracleProgram.run_bind, ObservationReplay.run_bind,
      bound, calibratedAfterBinding, badCount, OracleProgram.run,
      CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- Successful binding and key lookup hand the constructed context and
original scheduler memory to the Hadamard relation, in native call order. -/
theorem calibrated_hadamard_relation_handoff {N R M : Type} (target : System.Platform.numBits = 64)
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (setup : NativeGoldPbsSetupWire.Setup) (st : NativeGoldPbsSetupWire.Statement)
    (proof : NativeGoldPbsHadamardEntry.Proof N R) (execution : NativeGoldPbsHadamardEntry.Execution)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (binding : NativeGoldPbsInnerBinding.Output)
    (bound : (OracleProgram.run (calibratedParentBinding target role setup st proof.sources execution.parent)
      world).run.1 = some binding)
    (counts : parentChildGate target proof = ok false) :
    let pp := parentRoles role
    let keysRun := (OracleProgram.run (parentKeySources (pp 2) setup.br.context setup.br.roots) world).run
    ∀ keys, keysRun.1 = some keys →
    ∀ built, NativeGoldPbsHadamardContext.construct
      (NativeGoldPbsHadamardEntry.input pp setup proof.sources nativeSourceLength)
      (NativeGoldPbsHadamardEntry.runtime execution binding proof) = some built →
    let relation := (OracleProgram.run (NativeGoldRelationVerification.program built.context choose memory) world).run
    (OracleProgram.run (calibratedHadamardEntry target role setup st proof execution choose memory) world).run =
      (.entered binding keys built relation.1,
        (OracleProgram.run (calibratedParentBinding target role setup st proof.sources execution.parent) world).run.2 ++
          (keysRun.2 ++ relation.2)) := by
  dsimp only
  intro keys keyAt built builtAt
  simp only [calibratedHadamardEntry, calibratedAfterBinding, OracleProgram.run_bind,
    ObservationReplay.run_bind, bound, counts, keyAt, builtAt, OracleProgram.run,
    CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- A key-context mismatch ends Hadamard verification after binding and
the key-context computation, before the relation verifier runs. -/
theorem calibrated_hadamard_key_rejected {N R M : Type} (target : System.Platform.numBits = 64)
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (setup : NativeGoldPbsSetupWire.Setup) (st : NativeGoldPbsSetupWire.Statement)
    (proof : NativeGoldPbsHadamardEntry.Proof N R) (execution : NativeGoldPbsHadamardEntry.Execution)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (binding : NativeGoldPbsInnerBinding.Output)
    (bound : (OracleProgram.run (calibratedParentBinding target role setup st proof.sources execution.parent)
      world).run.1 = some binding)
    (counts : parentChildGate target proof = ok false)
    (digest : NativeRootMessage.Digest) (log : List NativeTranscript.Observation)
    (computed : (OracleProgram.run (singleContextProgram singleCodeDescription.row ((parentRoles role) 2)) world).run =
      (some digest, log))
    (mismatch : nativeBootstrapKeyContextRejected digest setup.br.context = true) :
    (OracleProgram.run (calibratedHadamardEntry target role setup st proof execution choose memory) world).run =
      (.keyRejected binding,
        (OracleProgram.run (calibratedParentBinding target role setup st proof.sources execution.parent) world).run.2 ++
          log) := by
  have rejected := native_bootstrap_key_context_rejected _ _ _ setup.br.roots world log computed mismatch
  simp only [calibratedHadamardEntry, calibratedAfterBinding, OracleProgram.run_bind,
    ObservationReplay.run_bind, bound, counts, rejected, OracleProgram.run,
    CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- The relation's even slots retain the original evaluation roots.
Its odd slots use the same ordered key oracles produced by key lookup. -/
theorem calibrated_hadamard_operand_slots {N R : Type}
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (setup : NativeGoldPbsSetupWire.Setup) (proof : NativeGoldPbsHadamardEntry.Proof N R)
    (execution : NativeGoldPbsHadamardEntry.Execution) (binding : NativeGoldPbsInnerBinding.Output)
    (built : NativeGoldPbsHadamardContext.Built)
    (constructed : NativeGoldPbsHadamardContext.construct
      (NativeGoldPbsHadamardEntry.input (parentRoles role) setup proof.sources nativeSourceLength)
      (NativeGoldPbsHadamardEntry.runtime execution binding proof) = some built) :
    (∀ i : Fin (built.pairs.val + 1), ∃ source,
      built.context.sources.val[2 * i.val]? = some source ∧ source.parameters = (parentRoles role) 1 ∧
        proof.sources.evaluations.val[i.val]? = some source.root) ∧
    (∀ i : Fin built.pairs.val, ∃ source,
      built.context.sources.val[2 * i.val + 1]? = some source ∧
        (NativeGoldPbsParameters.publicSources ((parentRoles role) 2) setup.br.roots).val[i.val]? = some source) := by
  constructor
  · exact NativeGoldPbsHadamardContext.original_evaluation _ _ built constructed
  · intro i
    obtain ⟨source, slot, parameters, root⟩ :=
      NativeGoldPbsHadamardContext.original_key _ _ built constructed i
    change source.parameters = (parentRoles role) 2 at parameters
    change setup.br.roots.val[i.val]? = some source.root at root
    refine ⟨source, slot, ?_⟩
    simp only [NativeGoldPbsParameters.publicSources, List.getElem?_map, root, Option.map_some]
    cases source
    cases parameters
    rfl

theorem calibrated_hadamard_entry_exact {N R M : Type} (target : System.Platform.numBits = 64)
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (setup : NativeGoldPbsSetupWire.Setup) (st : NativeGoldPbsSetupWire.Statement)
    (proof : NativeGoldPbsHadamardEntry.Proof N R) (execution : NativeGoldPbsHadamardEntry.Execution)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (cfg : setup.config = ⟨1024,728,8,5,1,1⟩) :
    calibratedHadamardEntry target role setup st proof execution choose memory =
      NativeGoldPbsHadamardEntry.program (parentRoles role) setup st proof execution choose memory := by
  rw [calibratedHadamardEntry,calibrated_parent_binding_exact _ _ _ _ _ _ cfg,NativeGoldPbsHadamardEntry.program]
  apply congrArg (OracleProgram.bind _)
  funext binding
  cases binding with
  | none => rfl
  | some result =>
    have geometry : NativeGoldPbsValidation.decomposition setup.config = some (2097152,8) := by rw [cfg]; decide +kernel
    simp only [calibratedAfterBinding,NativeGoldPbsHadamardEntry.afterBinding,geometry,parent_key_sources_exact]
    have counts := parent_child_gate_exact target proof
    cases h : parentChildGate target proof with
    | fail _ => simp_all
    | div => simp_all
    | ok bad =>
      cases bad <;> simp_all
      rfl

/-- Borrow the four parameter objects allocated by the classical setup. -/
def constructedRole (bundle : ClassicalGoldRoleBundle.Bundle) (index : Fin 4) :=
  (ClassicalGoldRoleBundle.entry bundle index).initialized.parameters

private def publicSumResult : Result Std.U64 → Option NativeFieldRepresentation.GoldWord
  | ok out => some out.bv.toFin
  | _ => none

private def publicAdd (a b : NativeFieldRepresentation.GoldWord) :=
  publicSumResult (statement.single_gold_add ⟨BitVec.ofFin a⟩ ⟨BitVec.ofFin b⟩)

private theorem public_add_words (a b : Std.U64) :
    publicSumResult (statement.single_gold_add a b) =
      some (NativeGoldArithmetic.add a.bv.toFin b.bv.toFin) := by
  obtain ⟨out,run,value⟩ := single_gold_add_exact a b
  exact (congrArg publicSumResult run).trans (congrArg some (Fin.ext value))

private theorem public_add_exact (a b : NativeFieldRepresentation.GoldWord) :
    publicAdd a b = some (NativeGoldArithmetic.add a b) :=
  public_add_words ⟨BitVec.ofFin a⟩ ⟨BitVec.ofFin b⟩

private theorem public_mask_exact (pairs : List (NativeFieldRepresentation.GoldWord × NativeFieldRepresentation.GoldWord)) :
    pairs.mapM (fun p => publicAdd p.1 p.2) = some (pairs.map (fun p => NativeGoldArithmetic.add p.1 p.2)) := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    rw [List.mapM_cons,public_add_exact p.1 p.2]
    simp only [ih,List.map_cons]
    rfl

private theorem public_rotations_exact (after : NativeUsizeMessage.Usize) (mask : List NativeFieldRepresentation.GoldWord) :
    mask.mapM (fun word => publicSwitch word after) = NativeGoldPbsPublicInputs.switches after mask := by
  induction mask with
  | nil => rfl
  | cons word rest ih =>
    rw [List.mapM_cons,public_switch_exact word after,ih,NativeGoldPbsPublicInputs.switches]
    cases NativeGoldPbsPublicInputs.switch word after <;> cases NativeGoldPbsPublicInputs.switches after rest <;> rfl

private def planPadding (rounds : Nat) : Nat :=
  if rounds = nativePlanGeometry.2.1 then nativePlanGeometry.2.2 else 2^NativeGoldBlockCode.nextLog rounds

private theorem plan_padding_exact (rounds : Nat) :
    planPadding rounds = 2^NativeGoldBlockCode.nextLog rounds := by
  rw [planPadding,native_plan_geometry_exact]
  split
  · rename_i same
    subst rounds
    rfl
  · rfl

open NativeGoldPbsValidation in
private def planCells (n padded : NativeUsizeMessage.Usize) := do
  let cells ← checked (n.val * padded.val)
  checked (cells.val * 2)

private theorem plan_cells_exact (n padded : NativeUsizeMessage.Usize) :
    planCells n padded = NativeGoldPbsValidation.checked (n.val*padded.val*2) := by
  unfold planCells NativeGoldPbsValidation.checked
  by_cases fits : n.val*padded.val < 2^64
  · simp only [dite_eq_left fits]
    rfl
  · have overflow : ¬ n.val*padded.val*2 < 2^64 := by omega
    simp only [dite_eq_right fits,dite_eq_right overflow]
    rfl

open NativeGoldPbsPublicInputs NativeGoldPbsValidation in
private def publicPlan (n : NativeUsizeMessage.Usize) (mask : List NativeFieldRepresentation.GoldWord) : Option Plan := do
  let twice ← checked (2*n.val)
  let rotations ← mask.mapM (fun word => publicSwitch word twice)
  if !power n.val || rotations.isEmpty || rotations.any (fun rotation => decide (twice.val ≤ rotation.val)) then none else do
    let padded ← checked (planPadding rotations.length)
    let _ ← planCells n padded
    pure ⟨n,rotations,padded⟩

private theorem public_plan_exact (n mask) :
    publicPlan n mask = NativeGoldPbsPublicInputs.plan n mask := by
  simp only [publicPlan,NativeGoldPbsPublicInputs.plan,public_rotations_exact,plan_padding_exact,plan_cells_exact]

private def publicSlot (n index rotation : Nat) : Nat × Bool :=
  if n = 1024 then nativeAccumulatorSlot index rotation else
    let pos := (index+rotation)%(2*n)
    (if pos < n then n+pos else pos,decide (pos < n))

private theorem public_slot_exact (n index rotation : Nat) :
    let pos := (index+rotation)%(2*n)
    publicSlot n index rotation = (if pos < n then n+pos else pos,decide (pos < n)) := by
  by_cases h : n = 1024
  · subst n
    exact (ite_eq_left rfl).trans (native_accumulator_slot_exact index rotation)
  · exact ite_eq_right h

private def publicAccumulate (n rotation : ℕ) :
    List (NativeFieldRepresentation.GoldWord × ℕ) → List NativeFieldRepresentation.GoldWord →
      Option (List NativeFieldRepresentation.GoldWord)
  | [], current => some current
  | (value,index) :: rest, current => do
    let selection := publicSlot n index rotation
    let prior ← current[selection.1]?
    let updated ← if selection.2 then publicAdd prior value else some (compiledSubWord prior value)
    publicAccumulate n rotation rest (current.set selection.1 updated)

theorem public_accumulate_exact (n rotation items current) :
    publicAccumulate n rotation items current = NativeGoldPbsPublicInputs.accumulate n rotation items current := by
  induction items generalizing current with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨value,index⟩ := entry
    unfold publicAccumulate NativeGoldPbsPublicInputs.accumulate
    rw [public_slot_exact]
    by_cases first : (index+rotation)%(2*n) < n <;>
      simp only [first,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,public_add_exact,compiled_sub_word_exact,ih] <;> rfl

/-- Byte extents of each calibrated input load and output read-modify-write,
relative to the bases returned by the two successful allocations. -/
theorem accumulator_buffer_extents (index rotation : Nat) (live : index < 1024) :
    1024 ≤ accumulatorInputLimits.1 ∧ 8192 ≤ accumulatorInputLimits.2 ∧
    1024 ≤ accumulatorAllocationLimit ∧ accumulatorEndOffset 1024 = 8192 ∧
    (index+1)*accumulatorWordBytes ≤ 8192 ∧
    ((nativeAccumulatorSlot index rotation).1+1)*accumulatorWordBytes ≤ accumulatorOutputBytes 1024 ∧
    accumulatorOutputBytes 1024 = 16384 ∧ accumulatorOutputBytes 1024 < 2^63 := by
  have slot := (native_accumulator_slot_bounds index rotation).2.1
  unfold accumulatorInputLimits accumulatorAllocationLimit accumulatorEndOffset accumulatorWordBytes accumulatorOutputBytes
  omega

private def accumulatorCursor (n rotation endOffset : Nat) (index offset : Nat) :
    List NativeFieldRepresentation.GoldWord → List NativeFieldRepresentation.GoldWord →
      Option (List NativeFieldRepresentation.GoldWord)
  | [], current => if offset = endOffset then some current else none
  | value :: rest, current => do
    if offset = endOffset then none else
      let selection := publicSlot n index rotation
      let prior ← current[selection.1]?
      let updated ← if selection.2 then publicAdd prior value else some (compiledSubWord prior value)
      accumulatorCursor n rotation endOffset (index+accumulatorIndexStep) (offset+accumulatorWordBytes)
        rest (current.set selection.1 updated)

theorem accumulator_cursor_exact (n rotation index offset endOffset : Nat)
    (words current : List NativeFieldRepresentation.GoldWord)
    (remaining : endOffset = offset + accumulatorEndOffset words.length) :
    accumulatorCursor n rotation endOffset index offset words current =
      publicAccumulate n rotation (words.zipIdx index) current := by
  induction words generalizing current index offset with
  | nil => simp [accumulatorCursor,publicAccumulate,remaining,accumulatorEndOffset]
  | cons word rest ih =>
    have length : endOffset = offset + (rest.length+1)*8 := by
      exact remaining
    have live : offset ≠ endOffset := by omega
    have next : endOffset = offset+accumulatorWordBytes + accumulatorEndOffset rest.length := by
      unfold accumulatorWordBytes accumulatorEndOffset
      omega
    simp only [accumulatorCursor,ite_eq_right live,List.zipIdx_cons,publicAccumulate,
      ih _ _ _ next,accumulatorIndexStep]

private def accumulatorZeros : Nat → List NativeFieldRepresentation.GoldWord
  | 0 => []
  | count+1 => List.replicate count 0 ++ [0]

private theorem accumulator_zeros_exact (count : Nat) :
    accumulatorZeros count = List.replicate count 0 := by
  cases count with
  | zero => rfl
  | succ n => exact (List.replicate_succ' ..).symm

open NativeGoldPbsPublicInputs NativeGoldPbsValidation in
private def publicInitial (table : List NativeFieldRepresentation.GoldWord) (body : NativeFieldRepresentation.GoldWord) : Option (List NativeFieldRepresentation.GoldWord) := do
  let twice ← checked (2*table.length)
  if !power table.length then none else do
    let switched ← publicSwitch body twice
    accumulatorCursor table.length ((twice.val-switched.val)%twice.val) (accumulatorEndOffset table.length)
      0 0 table (accumulatorZeros twice.val)

private theorem public_initial_exact (table body) :
    publicInitial table body = NativeGoldPbsPublicInputs.initial table body := by
  simp only [publicInitial,NativeGoldPbsPublicInputs.initial,public_switch_exact,accumulator_zeros_exact,accumulator_cursor_exact _ _ 0 0 _ table _ (Nat.zero_add _).symm,public_accumulate_exact]

/-- The compiled dimension guard compares the left length to the expected
length, then compares the other lengths to the left length. -/
def compiledPublicDimensionsRejected (left right output lwe : Nat) : Bool :=
  (decide (left ≠ lwe) || decide (right ≠ left)) || decide (output ≠ left)

theorem compiled_public_dimensions_exact (left right output lwe : Nat) :
    compiledPublicDimensionsRejected left right output lwe =
      decide (left ≠ lwe ∨ right ≠ lwe ∨ output ≠ lwe) := by
  by_cases leftMatches : left = lwe
  · simp [compiledPublicDimensionsRejected, leftMatches]
  · simp [compiledPublicDimensionsRejected, leftMatches]

open NativeGoldPbsPublicInputs in
def calibratedPublicInputs (config : NativeGoldPbsSetupWire.Config) (st : NativeGoldPbsSetupWire.Statement) : Option Output :=
  if compiledPublicDimensionsRejected st.leftA.val.length st.rightA.val.length
      st.outputA.val.length config.lwe.val then none else do
    let mask ← (st.leftA.val.zip st.rightA.val).mapM (fun p => publicAdd p.1 p.2)
    let plan ← publicPlan config.n mask
    let table ← populatedNandTable
    let body ← publicAdd st.leftB st.rightB
    let initial ← publicInitial table body
    pure ⟨mask,plan,table,initial⟩

theorem calibrated_public_inputs_exact (config : NativeGoldPbsSetupWire.Config) (st : NativeGoldPbsSetupWire.Statement)
    (cfg : config = ⟨1024,728,8,5,1,1⟩) :
    calibratedPublicInputs config st = NativeGoldPbsPublicInputs.build config st := by
  subst config
  unfold calibratedPublicInputs NativeGoldPbsPublicInputs.build
  simp only [compiled_public_dimensions_exact, decide_eq_true_eq]
  rw [public_mask_exact]
  simp only [populated_table_exact,← native_nand_table_exact,public_add_exact,public_plan_exact,public_initial_exact]
  rfl

/-- The pinned classical backend compares the decoded protocol word with
the version selected by its dispatch declaration. -/
def nativeClassicalVersionRejected (version : NativeGoldPbsDigits.Bits) : Bool :=
  match statement.classical_wrong_version (U32.ofNatCore version.val version.isLt) with
  | ok rejected => rejected
  | _ => true

theorem native_classical_version_exact (version : NativeGoldPbsDigits.Bits) :
    nativeClassicalVersionRejected version = decide (version ≠ 12) := by
  let value := U32.ofNatCore version.val version.isLt
  have stored : value.val = version.val := U32.ofNatCore_val_eq _
  have equal : value = 12#u32 ↔ version = 12 := by
    constructor
    · intro same
      exact Fin.ext (stored.symm.trans (congrArg UScalar.val same))
    · intro same
      exact UScalar.eq_of_val_eq (stored.trans (congrArg Fin.val same))
  change (match statement.classical_wrong_version value with | ok rejected => rejected | _ => true) = _
  by_cases sameWord : value = 12#u32
  · simp [statement.classical_wrong_version, sameWord, equal.mp sameWord]
  · simp [statement.classical_wrong_version, sameWord, mt equal.mpr sameWord]

open NativeGoldClassicalPbsEntry in
def calibratedClassicalAfterParent {N R M : Type} (target : System.Platform.numBits = 64)
    (bundle : ClassicalGoldRoleBundle.Bundle) (setup : Expected) (st : NativeGoldPbsSetupWire.Statement)
    (proof : Proof N R) (runtime : Runtime) (parent : NativeTranscript.Transcript)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) : OracleProgram.Program (Outcome M) :=
  if nativeClassicalVersionRejected proof.protocolVersion then .pure (.versionRejected parent) else
    OracleProgram.bind (calibratedValidate (NativeGoldPbsParameters.retained bundle) setup.inner)
      (fun valid => if !valid then .pure (.parametersRejected parent) else
        match nativeDecomposition with
        | none => .pure (.configurationRejected parent)
        | some _ => match calibratedPublicInputs setup.inner.config st with
          | none => .pure (.publicRejected parent)
          | some inputs => OracleProgram.bind
              (calibratedHadamardEntry target (constructedRole bundle) setup.inner st proof.payload
                (execution runtime parent) choose memory)
              (fun result => .pure (.entered parent inputs result)))

open NativeGoldClassicalPbsEntry in
theorem calibrated_classical_after_parent_exact {N R M : Type} (target : System.Platform.numBits = 64)
    (bundle : ClassicalGoldRoleBundle.Bundle) (setup : Expected) (st : NativeGoldPbsSetupWire.Statement)
    (proof : Proof N R) (runtime : Runtime) (parent : NativeTranscript.Transcript)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (cfg : setup.inner.config = ⟨1024,728,8,5,1,1⟩) :
    calibratedClassicalAfterParent target bundle setup st proof runtime parent choose memory =
      afterParent (NativeGoldPbsParameters.retained bundle) setup st proof runtime parent choose memory := by
  unfold calibratedClassicalAfterParent afterParent
  simp only [native_classical_version_exact, decide_eq_true_eq]
  simp only [calibrated_public_inputs_exact _ _ cfg,native_decomposition_exact _ cfg,calibrated_validate_exact _ _ cfg,calibrated_hadamard_entry_exact target _ _ _ _ _ _ _ cfg]
  rfl

def nativeClassicalProfileRejected (id setup proof : NativeRootMessage.Digest) : Bool :=
  match statement.profile_mismatch (nativeProfileDigest id) (nativeProfileDigest setup) (nativeProfileDigest proof) with
  | ok rejected => rejected
  | _ => true

theorem native_classical_profile_rejection_exact (id setup proof : NativeRootMessage.Digest) :
    nativeClassicalProfileRejected id setup proof = decide (id ≠ setup ∨ id ≠ proof) := by
  classical
  unfold nativeClassicalProfileRejected
  rw [profile_mismatch_exact]
  apply Bool.decide_congr
  exact or_congr (not_congr nativeProfileDigest_injective.eq_iff)
    (not_congr nativeProfileDigest_injective.eq_iff)

open NativeGoldClassicalPbsEntry in
def calibratedClassicalEntry {N R M : Type} (target : System.Platform.numBits = 64)
    (profile : NativeGoldProfileWire.Profile) (bundle : ClassicalGoldRoleBundle.Bundle) (setup : Expected)
    (st : NativeGoldPbsSetupWire.Statement) (proof : Proof N R) (runtime : Runtime)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) : OracleProgram.Program (Outcome M) :=
  if !nativeProfileFieldValid profile then .pure .fieldRejected else
    OracleProgram.bind (NativeGoldProfileParent.identifier profile) (fun id =>
      if nativeClassicalProfileRejected id setup.profileId proof.profileId then .pure .profileRejected else
        OracleProgram.bind (NativeGoldProfileParent.start profile) (fun parent => match parent with
          | none => .pure .parentRejected
          | some parent => calibratedClassicalAfterParent target bundle setup st proof runtime parent choose memory))

open NativeGoldClassicalPbsEntry in
/-- A profile mismatch records the identifier hash and rejects before
starting a transcript or calling any child verifier. -/
theorem calibrated_classical_profile_rejected {N R M : Type} (target : System.Platform.numBits = 64)
    (profile : NativeGoldProfileWire.Profile) (bundle : ClassicalGoldRoleBundle.Bundle) (setup : Expected)
    (st : NativeGoldPbsSetupWire.Statement) (proof : Proof N R) (runtime : Runtime)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (field : nativeProfileFieldValid profile = true)
    (rejected : nativeClassicalProfileRejected
      (InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile)) setup.profileId proof.profileId = true) :
    (OracleProgram.run (calibratedClassicalEntry target profile bundle setup st proof runtime choose memory) world).run =
      (.profileRejected, [.hash (NativeGoldProfileParent.idInput profile)
        (List.ofFn (InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile)))]) := by
  simp only [calibratedClassicalEntry, field, Bool.not_true, Bool.false_eq_true, ite_false,
    OracleProgram.run_bind, ObservationReplay.run_bind, NativeGoldProfileParent.identifier_exact,
    rejected, ite_true, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

open NativeGoldClassicalPbsEntry in
/-- The matched wrapper passes the initialized transcript to the canonical
verifier after the two identifier computations, in that order. -/
theorem calibrated_classical_parent_handoff {N R M : Type} (target : System.Platform.numBits = 64)
    (profile : NativeGoldProfileWire.Profile) (bundle : ClassicalGoldRoleBundle.Bundle) (setup : Expected)
    (st : NativeGoldPbsSetupWire.Statement) (proof : Proof N R) (runtime : Runtime)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (field : nativeProfileFieldValid profile = true)
    (matched : nativeClassicalProfileRejected
      (InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile)) setup.profileId proof.profileId = false) :
    let digest := InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile)
    let observed := NativeTranscript.Observation.hash (NativeGoldProfileParent.idInput profile) (List.ofFn digest)
    let tail := (OracleProgram.run (calibratedClassicalAfterParent target bundle setup st proof runtime
      (NativeGoldProfileParent.parent profile digest) choose memory) world).run
    (OracleProgram.run (calibratedClassicalEntry target profile bundle setup st proof runtime choose memory) world).run =
      (tail.1, observed :: observed :: tail.2) := by
  have fieldModel : NativeGoldProfileConstruction.fieldValid profile = true :=
    (native_profile_field_exact profile).symm.trans field
  have prime : profile.prime = NativeBrakedownContext.modulus := by
    simp only [NativeGoldProfileConstruction.fieldValid, Bool.and_eq_true, decide_eq_true_eq] at fieldModel
    exact fieldModel.1.1
  have started :
      (OracleProgram.run (NativeGoldProfileParent.start profile) world).run =
        (some (NativeGoldProfileParent.parent profile
          (InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile))),
         [.hash (NativeGoldProfileParent.idInput profile)
          (List.ofFn (InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile)))]) := by
    simp only [NativeGoldProfileParent.start, ite_eq_left prime, OracleProgram.run_bind,
      ObservationReplay.run_bind, NativeGoldProfileParent.identifier_exact, OracleProgram.run,
      CanonicalTranscriptSampler.run_pure, List.append_nil]
  simp only [calibratedClassicalEntry, field, Bool.not_true, Bool.false_eq_true, ite_false,
    OracleProgram.run_bind, ObservationReplay.run_bind, NativeGoldProfileParent.identifier_exact,
    matched, started, List.singleton_append]

open NativeGoldClassicalPbsEntry in
/-- A protocol version mismatch occurs after both profile identifier
hashes and before canonical parameter validation or child calls. -/
theorem calibrated_classical_version_rejected {N R M : Type} (target : System.Platform.numBits = 64)
    (profile : NativeGoldProfileWire.Profile) (bundle : ClassicalGoldRoleBundle.Bundle) (setup : Expected)
    (st : NativeGoldPbsSetupWire.Statement) (proof : Proof N R) (runtime : Runtime)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (field : nativeProfileFieldValid profile = true)
    (matched : nativeClassicalProfileRejected
      (InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile)) setup.profileId proof.profileId = false)
    (version : nativeClassicalVersionRejected proof.protocolVersion = true) :
    let digest := InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile)
    let observed := NativeTranscript.Observation.hash (NativeGoldProfileParent.idInput profile) (List.ofFn digest)
    (OracleProgram.run (calibratedClassicalEntry target profile bundle setup st proof runtime choose memory) world).run =
      (.versionRejected (NativeGoldProfileParent.parent profile digest), [observed, observed]) := by
  rw [calibrated_classical_parent_handoff target profile bundle setup st proof runtime choose memory world field matched]
  simp only [calibratedClassicalAfterParent, version, ite_true, OracleProgram.run, CanonicalTranscriptSampler.run_pure]

open NativeGoldClassicalPbsEntry in
/-- A failed parameter check returns before public-input construction or
binding, preserving exactly the wrapper and validation observations. -/
theorem calibrated_classical_validation_rejected {N R M : Type} (target : System.Platform.numBits = 64)
    (profile : NativeGoldProfileWire.Profile) (bundle : ClassicalGoldRoleBundle.Bundle) (setup : Expected)
    (st : NativeGoldPbsSetupWire.Statement) (proof : Proof N R) (runtime : Runtime)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (field : nativeProfileFieldValid profile = true)
    (matched : nativeClassicalProfileRejected
      (InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile)) setup.profileId proof.profileId = false)
    (version : nativeClassicalVersionRejected proof.protocolVersion = false)
    (invalid : (OracleProgram.run (calibratedValidate (NativeGoldPbsParameters.retained bundle) setup.inner) world).run.1 =
      false) :
    let digest := InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile)
    let observed := NativeTranscript.Observation.hash (NativeGoldProfileParent.idInput profile) (List.ofFn digest)
    (OracleProgram.run (calibratedClassicalEntry target profile bundle setup st proof runtime choose memory) world).run =
      (.parametersRejected (NativeGoldProfileParent.parent profile digest),
        observed :: observed ::
          (OracleProgram.run (calibratedValidate (NativeGoldPbsParameters.retained bundle) setup.inner) world).run.2) := by
  rw [calibrated_classical_parent_handoff target profile bundle setup st proof runtime choose memory world field matched]
  simp only [calibratedClassicalAfterParent, version, Bool.false_eq_true, ite_false,
    OracleProgram.run_bind, ObservationReplay.run_bind, invalid, Bool.not_false, ite_true,
    OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

open NativeGoldClassicalPbsEntry in
/-- If any public ciphertext has the wrong dimension, successful parameter
validation is the last observed operation. The Hadamard binder is skipped. -/
theorem calibrated_classical_public_dimensions_rejected {N R M : Type} (target : System.Platform.numBits = 64)
    (profile : NativeGoldProfileWire.Profile) (bundle : ClassicalGoldRoleBundle.Bundle) (setup : Expected)
    (st : NativeGoldPbsSetupWire.Statement) (proof : Proof N R) (runtime : Runtime)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (field : nativeProfileFieldValid profile = true)
    (matched : nativeClassicalProfileRejected
      (InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile)) setup.profileId proof.profileId = false)
    (version : nativeClassicalVersionRejected proof.protocolVersion = false)
    (valid : (OracleProgram.run (calibratedValidate (NativeGoldPbsParameters.retained bundle) setup.inner) world).run.1 =
      true)
    (length digits : NativeUsizeMessage.Usize) (configured : nativeDecomposition = some (length, digits))
    (invalid : st.leftA.val.length ≠ setup.inner.config.lwe.val ∨
      st.rightA.val.length ≠ setup.inner.config.lwe.val ∨ st.outputA.val.length ≠ setup.inner.config.lwe.val) :
    let digest := InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile)
    let observed := NativeTranscript.Observation.hash (NativeGoldProfileParent.idInput profile) (List.ofFn digest)
    (OracleProgram.run (calibratedClassicalEntry target profile bundle setup st proof runtime choose memory) world).run =
      (.publicRejected (NativeGoldProfileParent.parent profile digest),
        observed :: observed ::
          (OracleProgram.run (calibratedValidate (NativeGoldPbsParameters.retained bundle) setup.inner) world).run.2) := by
  have rejected : calibratedPublicInputs setup.inner.config st = none := by
    simp only [calibratedPublicInputs, compiled_public_dimensions_exact, decide_eq_true_eq, ite_eq_left invalid]
  rw [calibrated_classical_parent_handoff target profile bundle setup st proof runtime choose memory world field matched]
  simp only [calibratedClassicalAfterParent, version, Bool.false_eq_true, ite_false,
    OracleProgram.run_bind, ObservationReplay.run_bind, valid, Bool.not_true, configured, rejected,
    OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

open NativeGoldClassicalPbsEntry in
/-- Once validation and public-input construction pass, the canonical
wrapper runs the Hadamard stage with its initialized transcript, original
proof payload, and scheduler memory. -/
theorem calibrated_classical_hadamard_handoff {N R M : Type} (target : System.Platform.numBits = 64)
    (profile : NativeGoldProfileWire.Profile) (bundle : ClassicalGoldRoleBundle.Bundle) (setup : Expected)
    (st : NativeGoldPbsSetupWire.Statement) (proof : Proof N R) (runtime : Runtime)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (field : nativeProfileFieldValid profile = true)
    (matched : nativeClassicalProfileRejected
      (InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile)) setup.profileId proof.profileId = false)
    (version : nativeClassicalVersionRejected proof.protocolVersion = false)
    (valid : (OracleProgram.run (calibratedValidate (NativeGoldPbsParameters.retained bundle) setup.inner) world).run.1 =
      true)
    (length digits : NativeUsizeMessage.Usize) (configured : nativeDecomposition = some (length, digits))
    (inputs : NativeGoldPbsPublicInputs.Output)
    (computed : calibratedPublicInputs setup.inner.config st = some inputs) :
    let digest := InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile)
    let parent := NativeGoldProfileParent.parent profile digest
    let observed := NativeTranscript.Observation.hash (NativeGoldProfileParent.idInput profile) (List.ofFn digest)
    let validateLog := (OracleProgram.run (calibratedValidate (NativeGoldPbsParameters.retained bundle)
      setup.inner) world).run.2
    let child := (OracleProgram.run (calibratedHadamardEntry target (constructedRole bundle)
      setup.inner st proof.payload (execution runtime parent) choose memory) world).run
    (OracleProgram.run (calibratedClassicalEntry target profile bundle setup st proof runtime choose memory) world).run =
      (.entered parent inputs child.1, observed :: observed :: (validateLog ++ child.2)) := by
  rw [calibrated_classical_parent_handoff target profile bundle setup st proof runtime choose memory world field matched]
  simp only [calibratedClassicalAfterParent, version, Bool.false_eq_true, ite_false,
    OracleProgram.run_bind, ObservationReplay.run_bind, valid, Bool.not_true, configured, computed,
    OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

open NativeGoldClassicalPbsEntry in
theorem calibrated_classical_entry_exact {N R M : Type} (target : System.Platform.numBits = 64)
    (profile : NativeGoldProfileWire.Profile) (bundle : ClassicalGoldRoleBundle.Bundle) (setup : Expected)
    (st : NativeGoldPbsSetupWire.Statement) (proof : Proof N R) (runtime : Runtime)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (cfg : setup.inner.config = ⟨1024,728,8,5,1,1⟩) :
    calibratedClassicalEntry target profile bundle setup st proof runtime choose memory =
      program profile (NativeGoldPbsParameters.retained bundle) setup st proof runtime choose memory := by
  unfold calibratedClassicalEntry program
  simp only [native_profile_field_exact, native_classical_profile_rejection_exact, decide_eq_true_eq,
    calibrated_classical_after_parent_exact target _ _ _ _ _ _ _ _ cfg]
  rfl

/-- The guarded key-switch extraction writes the target body using the
two compiled Goldilocks subtractions in their source order. -/
theorem compiled_key_switch_body_exact (outputBody accumulatorBody bias : NativeFieldRepresentation.GoldWord) :
    compiledSubWord (compiledSubWord outputBody accumulatorBody) bias =
      NativeGoldArithmetic.sub (NativeGoldArithmetic.sub outputBody accumulatorBody) bias := by
  simp only [compiled_sub_word_exact]

private theorem collected_context_trace
    (parameters : List (NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored))
    (world : InputIndexedOracle.World) :
    (OracleProgram.run (NativeGoldPbsParameters.collect parameters) world).run =
      (some (parameters.map (fun p => InputIndexedOracle.sha512 world (NativeGoldPbsParameters.contextInput p))),
       parameters.map (fun p => .hash (NativeGoldPbsParameters.contextInput p)
         (List.ofFn (InputIndexedOracle.sha512 world (NativeGoldPbsParameters.contextInput p))))) := by
  induction parameters with
  | nil => rfl
  | cons p rest ih =>
    simp only [NativeGoldPbsParameters.collect,OracleProgram.run_bind,ObservationReplay.run_bind,
      NativeGoldPbsParameters.context_exact,ih,List.map_cons,Option.map_some]
    simp only [OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil,List.singleton_append]

/-- Collecting the parent binding contexts queries each parameter in order
and records repeated SHA-512 queries each time they occur. -/
theorem parent_context_trace (pp : NativeGoldPbsParameters.Roles) (world : InputIndexedOracle.World) :
    (OracleProgram.run (NativeGoldPbsParameters.contexts pp) world).run.2 =
      (List.ofFn pp).map (fun p => .hash (NativeGoldPbsParameters.contextInput p)
        (List.ofFn (InputIndexedOracle.sha512 world (NativeGoldPbsParameters.contextInput p)))) := by
  simp only [NativeGoldPbsParameters.contexts,OracleProgram.run_bind,ObservationReplay.run_bind,
    collected_context_trace,List.length_map,List.length_ofFn]
  rw [dite_eq_left (by decide)]
  exact List.append_nil _

/-- The role-context callback has one digest and one oracle observation
for each selected role, including repeated selections. -/
theorem parent_role_contexts_execution
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (world : InputIndexedOracle.World) :
    let parameters := List.ofFn (parentRoles role)
    let input := NativeGoldPbsParameters.contextInput
    let digest := fun parameter => InputIndexedOracle.sha512 world (input parameter)
    (OracleProgram.run (parentRoleContexts role) world).run =
      (some ⟨parameters.map digest, by simp [parameters]⟩,
       parameters.map (fun p => .hash (input p) (List.ofFn (digest p)))) := by
  simp only [parent_role_contexts_exact, NativeGoldPbsParameters.contexts, OracleProgram.run_bind,
    ObservationReplay.run_bind, collected_context_trace, List.length_map, List.length_ofFn]
  rw [dite_eq_left (by decide)]
  simp only [OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- After validation and the source-count gate succeed, binding appends
the actual context responses and preserves every validation observation. -/
theorem binding_context_execution (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup)
    (st : NativeGoldPbsSetupWire.Statement) (sources : NativeGoldPbsSetupWire.Sources)
    (parent : NativeTranscript.Transcript) (world : InputIndexedOracle.World)
    (valid : (OracleProgram.run (NativeGoldPbsValidation.validate pp setup) world).run.1 = true)
    (cfg : setup.config = ⟨1024,728,8,5,1,1⟩)
    (counts : NativeGoldPbsInnerBinding.counts setup sources 8 = true) :
    let digests : NativePrefixCodec.Vector NativeRootMessage.Digest :=
      ⟨(List.ofFn pp).map (fun p => InputIndexedOracle.sha512 world (NativeGoldPbsParameters.contextInput p)),
        by simp⟩
    (OracleProgram.run (NativeGoldPbsInnerBinding.start pp setup st sources parent) world).run =
      (some ⟨NativeGoldPbsInnerBinding.append parent setup st sources digests,digests⟩,
       (OracleProgram.run (NativeGoldPbsValidation.validate pp setup) world).run.2 ++
       (List.ofFn pp).map (fun p => .hash (NativeGoldPbsParameters.contextInput p)
         (List.ofFn (InputIndexedOracle.sha512 world (NativeGoldPbsParameters.contextInput p))))) := by
  have geometry : NativeGoldPbsValidation.decomposition setup.config = some (2097152,8) := by
    rw [cfg]
    decide +kernel
  simp only [NativeGoldPbsInnerBinding.start,OracleProgram.run_bind,ObservationReplay.run_bind,
    valid,ite_true,geometry,counts,NativeGoldPbsParameters.contexts,collected_context_trace,
    List.length_map,List.length_ofFn]
  rw [dite_eq_left (by decide)]
  simp only [OracleProgram.run,CanonicalTranscriptSampler.run_pure,Option.map_some,List.append_nil]

/-- Passing the extracted child guard makes the key parameter context hash
the first modeled observation after binding, for every continuation. -/
theorem parent_key_observation {N R A B M : Type} (native : statement.ChildCounts N R)
    (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup)
    (proof : NativeGoldPbsHadamardEntry.Proof A B) (execution : NativeGoldPbsHadamardEntry.Execution)
    (before : NativeGoldPbsInnerBinding.Output) (choose : NativeGoldPcsProgram.Scheduler M) (memory : M)
    (cfg : setup.config = ⟨1024,728,8,5,1,1⟩)
    (ntt : native.ntt.val.length = proof.ntt.val.length)
    (radix : native.decomposition.val.length = proof.decomposition.val.length)
    (passed : statement.wrong_child_counts native 8#usize = ok false) (world : InputIndexedOracle.World) :
    (OracleProgram.run (NativeGoldPbsHadamardEntry.afterBinding pp setup proof execution before choose memory)
      world).run.2.head? = some (.hash (NativeGoldPbsParameters.contextInput (pp 2))
        (List.ofFn (InputIndexedOracle.sha512 world (NativeGoldPbsParameters.contextInput (pp 2))))) := by
  rw [parent_count_pass native pp setup proof execution before choose memory cfg ntt radix passed]
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldPbsParameters.publicKey,
    NativeGoldPbsParameters.context_exact,OracleProgram.run,CanonicalTranscriptSampler.run_pure,
    List.append_nil,List.singleton_append,List.head?_cons]

private abbrev vecScan {R : Type} := @statement.alloc.vec.Vec.Insts.StatementScan R
local infixr:65 " ⊗ₛ " => Pair.Insts.StatementScan

private theorem scanExtension : ScanSound Extension.Insts.StatementScan NativeScalarBatchWire.goldCodec := by
  intro input pos stop run
  change Extension.Insts.StatementScan.end input pos = _ at run
  unfold Extension.Insts.StatementScan.end at run
  obtain ⟨opt,read,run⟩ := successfulBind run
  obtain _ | ⟨count,next⟩ := opt <;> try cases Result.ok.inj run
  change (if count != 3#u64 then ok none else (wordScanner ⊗ₛ wordScanner ⊗ₛ wordScanner).«end» input next) = _ at run
  split at run <;> try cases Result.ok.inj run
  rename_i valid
  have eq : count = 3#u64 := by simpa only [bne_iff_ne,not_not] using valid
  subst count
  obtain ⟨⟨a,b,c⟩,body⟩ := scanPair scanWord (scanPair scanWord scanWord) input next stop run
  have head := word_prefixes input _ _ _ read
  change suffix input pos = _ ++ suffix input next at head
  refine ⟨![a,b,c],?_⟩
  rw [head,body]
  simp [NativeScalarBatchWire.goldCodec,NativePrefixCodec.fixed,NativePrefixCodec.vector,
    NativePrefixCodec.product,NativePrefixCodec.usize,List.append_assoc,List.ofFn_succ,wireWord]

private abbrev rootsScanner := vecScan ArrayU864.Insts.StatementScan
private abbrev scalarScanner := vecScan (vecScan (vecScan Extension.Insts.StatementScan))
private abbrev lookupScanner := rowsScanner ⊗ₛ rootsScanner ⊗ₛ scalarScanner ⊗ₛ rowsScanner ⊗ₛ
  vecScan Extension.Insts.StatementScan ⊗ₛ vecScan batchScanner ⊗ₛ vecScan openingScanner
private abbrev linearScanner := rowsScanner ⊗ₛ vecScan openingScanner
private abbrev radixScanner := rootsScanner ⊗ₛ linearScanner ⊗ₛ lookupScanner
private abbrev nttScanner := rowsScanner ⊗ₛ rowsScanner ⊗ₛ batchScanner ⊗ₛ batchScanner
private abbrev zeroScanner := rowsScanner ⊗ₛ rowsScanner
private abbrev relationScanner := zeroScanner ⊗ₛ rowsScanner ⊗ₛ vecScan openingScanner

private theorem tableSound : ScanSound rowsScanner NativeLookupRequestWire.tableCodec := scanVector (scanVector scanWord)
private theorem rootsSound : ScanSound rootsScanner NativeGoldPbsSetupWire.rootsCodec := scanVector scanDigest

private theorem tableWordsBound (rows : List NativeLookupRequestWire.Row) :
    (rows.flatMap Subtype.val).length ≤ (rows.flatMap NativeLookupRequestWire.rowCodec.encode).length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have parsed := NativeLookupRequestWire.rowCodec.read_encode r []
    change (UsizeVectorCost.read _).value = some (r,[]) at parsed
    have bound := UsizeVectorCost.read_remaining _ _ _ parsed
    simp only [List.append_nil,List.length_nil,Nat.add_zero] at bound
    simp only [List.flatMap_cons,List.length_append]
    omega

private theorem scanLookup : ScanSound lookupScanner SharedProofByteCodec.codec := by
  have msg := scanTransport NativeScalarBatchWire.messageEquiv (scanVector scanExtension)
  have alg : ScanSound scalarScanner ScalarProofFraming.proofCodec := scanVector (scanVector msg)
  have fields : ScanSound lookupScanner SharedProofByteCodec.fieldsCodec :=
    scanPair tableSound (scanPair rootsSound (scanPair alg (scanPair tableSound
      (scanPair (scanVector scanExtension) (scanPair (scanVector scanBatch) (scanVector scanOpening))))))
  intro input pos stop run
  obtain ⟨data,frame⟩ := fields input pos stop run
  have bytes := congrArg List.length frame
  change (suffix input pos).length = ((NativeLookupRequestWire.tableCodec.encode data.1 ++ _) ++ _).length at bytes
  change (suffix input pos).length = (((_ ++ data.1.val.flatMap NativeLookupRequestWire.rowCodec.encode) ++ _) ++ _).length at bytes
  simp only [suffix,List.length_map,List.length_drop,List.length_append] at bytes
  have words := tableWordsBound data.1.val
  have capacity := input.length_ineq
  have max : Usize.max < 2^64 := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> norm_num [U32.max_eq,U64.max_eq]
  have fits : data.1.values.flatten.length < 2^64 := by
    simpa only [NativeLookupRequestWire.Table.values,List.flatten_eq_flatMap,List.flatMap_map,Function.comp_def,id_eq] using
      (show (data.1.val.flatMap Subtype.val).length < 2^64 from by omega)
  exact ⟨SharedProofByteCodec.assemble data fits,frame⟩

private theorem scanRadix : ScanSound radixScanner radixCodec := by
  have linear := scanTransport NativeGoldLinearWire.proofEquiv (scanPair tableSound (scanVector scanOpening))
  apply scanTransport
  exact scanPair rootsSound (scanPair linear scanLookup)

private abbrev accumulatorScanner := vecScan rowsScanner ⊗ₛ vecScan batchScanner
private abbrev monomialScanner := rootsScanner ⊗ₛ vecScan nttScanner ⊗ₛ zeroScanner ⊗ₛ rowsScanner ⊗ₛ vecScan openingScanner
private abbrev extractionScanner := zeroScanner ⊗ₛ rowScanner ⊗ₛ openingScanner
private abbrev switchingScanner := rootsScanner ⊗ₛ rootsScanner ⊗ₛ ArrayU864.Insts.StatementScan ⊗ₛ openingScanner ⊗ₛ
  vecScan nttScanner ⊗ₛ relationScanner ⊗ₛ radixScanner ⊗ₛ extractionScanner
private abbrev tailScanner := vecScan radixScanner ⊗ₛ accumulatorScanner ⊗ₛ monomialScanner ⊗ₛ switchingScanner

private abbrev tailCodec := NativePrefixCodec.product (NativePrefixCodec.vector radixCodec)
  (NativePrefixCodec.product NativeGoldAccumulatorWire.proofCodec (NativePrefixCodec.product monomialCodec switchingCodec))

private theorem scanTailRest : ScanSound (accumulatorScanner ⊗ₛ monomialScanner ⊗ₛ switchingScanner)
    (NativePrefixCodec.product NativeGoldAccumulatorWire.proofCodec (NativePrefixCodec.product monomialCodec switchingCodec)) := by
  have zero := scanTransport NativeGoldPackedZeroWire.instanceEquiv (scanPair tableSound tableSound)
  have rel : ScanSound relationScanner relationCodec := by
    apply scanTransport
    exact scanPair zero (scanPair tableSound (scanVector scanOpening))
  have ntt := scanTransport NativeGoldNttRelationWire.proofEquiv
    (scanPair tableSound (scanPair tableSound (scanPair scanBatch scanBatch)))
  have acc := scanTransport NativeGoldAccumulatorWire.proofEquiv (scanPair (scanVector tableSound) (scanVector scanBatch))
  have mono : ScanSound monomialScanner monomialCodec := by
    apply scanTransport
    exact scanPair rootsSound (scanPair (scanVector ntt) (scanPair zero (scanPair tableSound (scanVector scanOpening))))
  have extract : ScanSound extractionScanner extractionCodec := by
    apply scanTransport
    exact scanPair zero (scanPair (scanVector scanWord) scanOpening)
  have switching : ScanSound switchingScanner switchingCodec := by
    apply scanTransport
    exact scanPair rootsSound (scanPair rootsSound (scanPair scanDigest (scanPair scanOpening
      (scanPair (scanVector ntt) (scanPair rel (scanPair scanRadix extract))))))
  exact scanPair acc (scanPair mono switching)

private theorem scanExtension_complete : ScanComplete Extension.Insts.StatementScan NativeScalarBatchWire.goldCodec := by
  intro input pos value tail frame
  have bytes : suffix input pos = NativeUsizeMessage.encode (wireWord 3#u64) ++
      (NativeUsizeMessage.encode (value 0) ++ (NativeUsizeMessage.encode (value 1) ++
        (NativeUsizeMessage.encode (value 2) ++ tail))) := by
    simpa [NativeScalarBatchWire.goldCodec,NativePrefixCodec.fixed,NativePrefixCodec.vector,
      NativePrefixCodec.usize,List.ofFn_succ,List.append_assoc,wireWord] using frame
  obtain ⟨raw,next,read,meaning,_⟩ := word_canonical input pos (wireWord 3#u64) _ bytes
  have same : raw = 3#u64 := UScalar.eq_of_val_eq (congrArg Fin.val meaning)
  subst raw
  have rest := List.append_cancel_left ((word_prefixes input pos _ next read).symm.trans bytes)
  have triple := scanPair_complete scanWord_complete (scanPair_complete scanWord_complete scanWord_complete)
  obtain ⟨stop,run,unread,fit⟩ := triple input next (value 0,value 1,value 2) tail (by
    simpa only [NativePrefixCodec.product,NativePrefixCodec.usize,List.append_assoc] using rest)
  exact ⟨stop,by simpa [Extension.Insts.StatementScan.end,read] using run,unread,fit⟩

private theorem tableComplete : ScanComplete rowsScanner NativeLookupRequestWire.tableCodec :=
  scanVector_complete (scanVector_complete scanWord_complete)

private theorem rootsComplete : ScanComplete rootsScanner NativeGoldPbsSetupWire.rootsCodec :=
  scanVector_complete scanDigest_complete

private theorem scanLookup_complete : ScanComplete lookupScanner SharedProofByteCodec.codec := by
  have msg := scanTransport_complete NativeScalarBatchWire.messageEquiv (scanVector_complete scanExtension_complete)
  have alg : ScanComplete scalarScanner ScalarProofFraming.proofCodec := scanVector_complete (scanVector_complete msg)
  have fields : ScanComplete lookupScanner SharedProofByteCodec.fieldsCodec :=
    scanPair_complete tableComplete (scanPair_complete rootsComplete (scanPair_complete alg (scanPair_complete tableComplete
      (scanPair_complete (scanVector_complete scanExtension_complete)
        (scanPair_complete (scanVector_complete scanBatch_complete) (scanVector_complete scanOpening_complete))))))
  intro input pos value tail frame
  exact fields input pos _ tail frame

private theorem scanRadix_complete : ScanComplete radixScanner radixCodec := by
  have linear := scanTransport_complete NativeGoldLinearWire.proofEquiv
    (scanPair_complete tableComplete (scanVector_complete scanOpening_complete))
  apply scanTransport_complete
  exact scanPair_complete rootsComplete (scanPair_complete linear scanLookup_complete)

private theorem scanTailRest_complete : ScanComplete (accumulatorScanner ⊗ₛ monomialScanner ⊗ₛ switchingScanner)
    (NativePrefixCodec.product NativeGoldAccumulatorWire.proofCodec (NativePrefixCodec.product monomialCodec switchingCodec)) := by
  have zero := scanTransport_complete NativeGoldPackedZeroWire.instanceEquiv (scanPair_complete tableComplete tableComplete)
  have rel : ScanComplete relationScanner relationCodec := by
    apply scanTransport_complete
    exact scanPair_complete zero (scanPair_complete tableComplete (scanVector_complete scanOpening_complete))
  have ntt := scanTransport_complete NativeGoldNttRelationWire.proofEquiv
    (scanPair_complete tableComplete (scanPair_complete tableComplete (scanPair_complete scanBatch_complete scanBatch_complete)))
  have acc := scanTransport_complete NativeGoldAccumulatorWire.proofEquiv (scanPair_complete (scanVector_complete tableComplete) (scanVector_complete scanBatch_complete))
  have mono : ScanComplete monomialScanner monomialCodec := by
    apply scanTransport_complete
    exact scanPair_complete rootsComplete (scanPair_complete (scanVector_complete ntt) (scanPair_complete zero (scanPair_complete tableComplete (scanVector_complete scanOpening_complete))))
  have extract : ScanComplete extractionScanner extractionCodec := by
    apply scanTransport_complete
    exact scanPair_complete zero (scanPair_complete (scanVector_complete scanWord_complete) scanOpening_complete)
  have switching : ScanComplete switchingScanner switchingCodec := by
    apply scanTransport_complete
    exact scanPair_complete rootsComplete (scanPair_complete rootsComplete (scanPair_complete scanDigest_complete (scanPair_complete scanOpening_complete
      (scanPair_complete (scanVector_complete ntt) (scanPair_complete rel (scanPair_complete scanRadix_complete extract))))))
  exact scanPair_complete acc (scanPair_complete mono switching)

/-- The extracted tail fields accept their canonical encoding and leave the suffix unread. -/
theorem canonical_tail_fields : ScanComplete tailScanner tailCodec :=
  scanPair_complete (scanVector_complete scanRadix_complete) scanTailRest_complete

/-- The extracted proof-tail scanner accepts a complete canonical tail at EOF. -/
theorem canonical_proof_tail (input : Slice Std.U8) (pos : Std.Usize)
    (proof : NativePrefixCodec.Vector NativeGoldRadixProgram.Proof × NativeGoldAccumulatorWire.Proof ×
      NativeGoldMonomialWire.Proof × NativeGoldKeySwitchWire.Proof)
    (frame : suffix input pos = tailCodec.encode proof) :
    statement.proof_tail input pos = ok true := by
  obtain ⟨stop,run,unread,fit⟩ := canonical_tail_fields input pos proof [] (by simpa using frame)
  have len := congrArg List.length unread
  simp only [suffix,List.length_map,List.length_drop,List.length_nil] at len
  have eof : stop = input.len := UScalar.eq_of_val_eq (by
    rw [Slice.len_val]
    change stop.val = input.val.length
    omega)
  change Pair.Insts.StatementScan.end (vecScan radixScanner)
    (accumulatorScanner ⊗ₛ monomialScanner ⊗ₛ switchingScanner) input pos = _ at run
  simp [statement.proof_tail,run,eof]

theorem proof_tail_count_frame (input : Slice Std.U8) (pos : Std.Usize)
    (run : statement.proof_tail input pos = ok true) :
    ∃ (t : NativePrefixCodec.Vector NativeGoldRadixProgram.Proof × NativeGoldAccumulatorWire.Proof ×
      NativeGoldMonomialWire.Proof × NativeGoldKeySwitchWire.Proof), ∃ count next, statement.word input pos = ok (some (count,next)) ∧
      t.1.val.length = count.val ∧ suffix input pos = tailCodec.encode t := by
  unfold statement.proof_tail at run
  obtain ⟨opt,fields,run⟩ := successfulBind run
  obtain _ | stop := opt <;> try cases Result.ok.inj run
  have atEnd : stop = input.len := by simpa using Result.ok.inj run
  change Pair.Insts.StatementScan.end (vecScan radixScanner)
    (accumulatorScanner ⊗ₛ monomialScanner ⊗ₛ switchingScanner) input pos = _ at fields
  unfold Pair.Insts.StatementScan.end at fields
  obtain ⟨opt,first,rest⟩ := successfulBind fields
  obtain _ | mid := opt <;> try cases Result.ok.inj rest
  obtain ⟨ds,count,next,word,size,front⟩ := scanVectorCount scanRadix input pos mid first
  obtain ⟨tail,back⟩ := scanTailRest input mid stop rest
  refine ⟨(ds,tail),count,next,word,size,?_⟩
  rw [front,back]
  simp [tailCodec,NativePrefixCodec.product,atEnd,suffix]

theorem proof_tail_frame (input : Slice Std.U8) (pos : Std.Usize)
    (run : statement.proof_tail input pos = ok true) :
    ∃ t, suffix input pos = tailCodec.encode t := by
  obtain ⟨t,_,_,_,_,frame⟩ := proof_tail_count_frame input pos run
  exact ⟨t,frame⟩

/-- The successful native scan identifies the entire serialized source
section in the binding, including raw digest arrays and stored field words. -/
theorem scanned_source_binding_bytes (input : Slice Std.U8) (pos stop : Std.Usize)
    (run : statement.sources_end input pos = ok (some stop)) :
    ∃ s : NativeGoldPbsSetupWire.Sources,
      suffix input pos = NativeGoldPbsSetupWire.sourceCodec.encode s ++ suffix input stop ∧
      NativeGoldPbsSetupWire.sourceCodec.encode s =
        ([17] ++ s.coefficients.val.flatMap List.ofFn) ++
        (([17] ++ s.evaluations.val.flatMap List.ofFn) ++
        (([2] ++ s.inputs.val.flatMap List.ofFn) ++
        (([4] ++ s.accumulators.val.flatMap List.ofFn) ++
        ([251,0,8] ++ s.finalAccumulator.val.flatMap bindingStoredWord)))) := by
  obtain ⟨s,c,e,i,a,f,frame⟩ := sources_frame input pos stop run
  refine ⟨s,frame,?_⟩
  change NativeGoldPbsSetupWire.rootsCodec.encode s.coefficients ++
    (NativeGoldPbsSetupWire.rootsCodec.encode s.evaluations ++
    (NativeGoldPbsSetupWire.rootsCodec.encode s.inputs ++
    (NativeGoldPbsSetupWire.rootsCodec.encode s.accumulators ++
     NativeGoldPbsSetupWire.wordsCodec.encode s.finalAccumulator))) = _
  rw [binding_digest_vector _ (by omega),binding_digest_vector _ (by omega),
    binding_digest_vector _ (by omega),binding_digest_vector _ (by omega),binding_accumulator_words _ f]
  simp only [c,e,i,a]
  rfl

/-- Reconstruct the parent message from the public setup after its 64-byte
identifier, the statement file, and the exact proof section consumed by Rust. -/
theorem binding_payload_from_files (setupBytes : InputIndexedOracle.Input)
    (roots : ConstructedGoldPbsExternalSetup.Roots)
    (setupRead : ConstructedGoldPbsExternalSetup.decodePublicSetup setupBytes = some roots)
    (statementFile proofFile : Slice Std.U8)
    (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize) (pos stop : Std.Usize)
    (st : statement.statement statementFile = ok (some parsed))
    (scan : statement.sources_end proofFile pos = ok (some stop))
    (contexts : NativePrefixCodec.Vector NativeRootMessage.Digest) :
    ∃ l r o, ∃ sources : NativeGoldPbsSetupWire.Sources,
      parsed = Array.make 3#usize [l,r,o] ∧
      suffix proofFile pos = NativeGoldPbsSetupWire.sourceCodec.encode sources ++ suffix proofFile stop ∧
      NativeGoldPbsInnerBinding.payload (ConstructedGoldPbsExternalSetup.publicSetup roots,contexts,
        statementOf l r o,sources) =
        [12,3] ++ (setupBytes.drop 64 ++ (NativeGoldPbsSetupWire.rootsCodec.encode contexts ++
        (statementFile.val.map wireByte ++ (suffix proofFile pos).take
          ((suffix proofFile pos).length - (suffix proofFile stop).length)))) := by
  obtain ⟨l,r,o,arr,decoded⟩ := calibrated_statement_decode statementFile parsed st
  obtain ⟨sources,_,_,_,_,_,frame⟩ := sources_frame proofFile pos stop scan
  refine ⟨l,r,o,sources,arr,frame,?_⟩
  have setupWire := ConstructedGoldPbsExternalSetup.decodePublicSetup_sound setupRead
  change NativeByteCodec.digest.encode roots.id ++ NativeGoldPbsSetupWire.setupCodec.encode _ = setupBytes at setupWire
  have setupLen : (NativeByteCodec.digest.encode roots.id).length = 64 := List.length_ofFn
  have setupPart : setupBytes.drop 64 = NativeGoldPbsSetupWire.setupCodec.encode
      (ConstructedGoldPbsExternalSetup.publicSetup roots) := by
    rw [← setupWire,← setupLen,List.drop_left]
  have statementWire := (NativeExactCodec.read_iff _ _ _).mp decoded
  rw [setupPart,← statementWire,frame,List.length_append,Nat.add_sub_cancel,List.take_left]
  rfl

private theorem fileFrame (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (start relation ntt radix : Std.Usize)
    (id : statement.proof_prefix input profile version = ok (some start))
    (source : statement.sources_end input start = ok (some relation))
    (had : statement.hadamard_end input relation = ok (some ntt))
    (transforms : statement.ntts_end input ntt = ok (some radix))
    (tail : statement.proof_tail input radix = ok true) :
    ∃ p : ConstructedGoldPbsExternalPacketCodec.Proof,
      p.1.profileId = profileDigest profile ∧ p.1.protocolVersion = version.bv.toFin ∧
      (∀ setup : NativeGoldPbsSetupWire.Setup, setup.config.n.val = 1024 →
        NativeGoldPbsInnerBinding.counts setup p.1.payload.sources 8 = true) ∧
      (∃ nc np rc rp, statement.word input ntt = ok (some (nc,np)) ∧
        statement.word input radix = ok (some (rc,rp)) ∧
        p.1.payload.ntt.val.length = nc.val ∧ p.1.payload.decomposition.val.length = rc.val) ∧
      NativeExactCodec.read proofCodec (input.val.map wireByte) = some p ∧
      suffix input ntt = (NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).encode p.1.payload.ntt ++
        suffix input radix := by
  obtain ⟨s,co,ev,ins,acc,finalSize,sources⟩ := sources_frame input start relation source
  obtain ⟨h,hadamard⟩ := hadamard_frame input relation ntt had
  obtain ⟨ts,nc,np,nword,nsize,ntts⟩ := ntts_count_frame input ntt radix transforms
  obtain ⟨⟨ds,a,m,k⟩,rc,rp,rword,rsize,last⟩ := proof_tail_count_frame input radix tail
  let head : Header := ⟨profileDigest profile,version.bv.toFin,⟨s,ts,ds,h⟩⟩
  refine ⟨(head,a,m,k),rfl,rfl,?_,⟨nc,np,rc,rp,nword,rword,nsize,rsize⟩,(NativeExactCodec.read_iff ..).mpr ?_,ntts⟩
  · intro setup size
    change NativeGoldPbsInnerBinding.counts setup s 8 = true
    simp [NativeGoldPbsInnerBinding.counts,co,ev,ins,acc,finalSize,size]
  have digest : NativeByteCodec.digest.encode (profileDigest profile) = profile.val.map wireByte := by
    rw [NativeByteCodec.digest_encode]
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_map]; exact profile.property.symm
    · intro j _ _; simp only [List.getElem_ofFn,List.getElem_map,profileDigest]
  have cast : wireWord (core.convert.num.FromU64U32.from version) = NativeGoldPbsSetupWire.bitsWord version.bv.toFin :=
    Fin.ext (core.convert.num.FromU64U32.from_val_eq version)
  have headerBytes := proof_prefix_bytes input profile version start id
  change input.val.map wireByte = _ ++ _ ++ suffix input start at headerBytes
  rw [← digest,cast,sources,hadamard,ntts,last] at headerBytes
  change (NativeByteCodec.digest.encode (profileDigest profile) ++
    (NativeGoldPbsSetupWire.bitsCodec.encode version.bv.toFin ++
    (NativeGoldPbsSetupWire.sourceCodec.encode s ++ (relationCodec.encode h ++
    ((NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).encode ts ++
      (NativePrefixCodec.vector radixCodec).encode ds))))) ++ _ = _
  simpa only [NativeGoldPbsSetupWire.bitsCodec,NativePrefixCodec.usize,tailCodec,NativePrefixCodec.product,
    List.append_assoc] using headerBytes.symm

private theorem calibrated_proof_counts_with_ntt (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (layout : Std.Usize × Std.Usize × Std.Usize)
    (run : statement.proof input profile version = ok (some layout)) :
    ∃ p : ConstructedGoldPbsExternalPacketCodec.Proof,
      p.1.profileId = profileDigest profile ∧ p.1.protocolVersion = version.bv.toFin ∧
      (∀ setup : NativeGoldPbsSetupWire.Setup, setup.config.n.val = 1024 →
        NativeGoldPbsInnerBinding.counts setup p.1.payload.sources 8 = true) ∧
      (∃ nc np rc rp, statement.word input layout.2.1 = ok (some (nc,np)) ∧
        statement.word input layout.2.2 = ok (some (rc,rp)) ∧
        p.1.payload.ntt.val.length = nc.val ∧ p.1.payload.decomposition.val.length = rc.val) ∧
      NativeExactCodec.read proofCodec (input.val.map wireByte) = some p ∧
      suffix input layout.2.1 =
        (NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).encode p.1.payload.ntt ++
          suffix input layout.2.2 := by
  unfold statement.proof at run
  obtain ⟨o,id,run⟩ := successfulBind run
  obtain _ | start := o <;> try cases Result.ok.inj run
  obtain ⟨o,source,run⟩ := successfulBind run
  obtain _ | relation := o <;> try cases Result.ok.inj run
  obtain ⟨o,had,run⟩ := successfulBind run
  obtain _ | ntt := o <;> try cases Result.ok.inj run
  obtain ⟨o,transforms,run⟩ := successfulBind run
  obtain _ | radix := o <;> try cases Result.ok.inj run
  obtain ⟨accepted,tail,run⟩ := successfulBind run
  cases accepted with
  | false => cases Result.ok.inj run
  | true =>
    have layoutEq : (relation,ntt,radix) = layout := Option.some.inj (Result.ok.inj run)
    subst layout
    exact fileFrame input profile version start relation ntt radix id source had transforms tail

/-- For any accepted input to the Rust file scanner, the exact modeled
proof decoder returns a proof bearing the supplied profile and version. -/
theorem calibrated_proof_counts (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (layout : Std.Usize × Std.Usize × Std.Usize)
    (run : statement.proof input profile version = ok (some layout)) :
    ∃ p : ConstructedGoldPbsExternalPacketCodec.Proof,
      p.1.profileId = profileDigest profile ∧ p.1.protocolVersion = version.bv.toFin ∧
      (∀ setup : NativeGoldPbsSetupWire.Setup, setup.config.n.val = 1024 →
        NativeGoldPbsInnerBinding.counts setup p.1.payload.sources 8 = true) ∧
      (∃ nc np rc rp, statement.word input layout.2.1 = ok (some (nc,np)) ∧
        statement.word input layout.2.2 = ok (some (rc,rp)) ∧
        p.1.payload.ntt.val.length = nc.val ∧ p.1.payload.decomposition.val.length = rc.val) ∧
      NativeExactCodec.read proofCodec (input.val.map wireByte) = some p := by
  obtain ⟨p, id, versionAt, counts, sizes, decoded, _⟩ :=
    calibrated_proof_counts_with_ntt input profile version layout run
  exact ⟨p, id, versionAt, counts, sizes, decoded⟩

theorem calibrated_proof_source_counts (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (layout : Std.Usize × Std.Usize × Std.Usize)
    (run : statement.proof input profile version = ok (some layout)) :
    ∃ p : ConstructedGoldPbsExternalPacketCodec.Proof,
      p.1.profileId = profileDigest profile ∧ p.1.protocolVersion = version.bv.toFin ∧
      (∀ setup : NativeGoldPbsSetupWire.Setup, setup.config.n.val = 1024 →
        NativeGoldPbsInnerBinding.counts setup p.1.payload.sources 8 = true) ∧
      NativeExactCodec.read proofCodec (input.val.map wireByte) = some p := by
  obtain ⟨p,id,v,counts,_,decoded⟩ := calibrated_proof_counts input profile version layout run
  exact ⟨p,id,v,counts,decoded⟩

/-- Both successful native file scans determine the statement and proof
sources appended to the parent, including the validation and context log. -/
theorem scanned_binding_execution (statementFile proofFile : Slice Std.U8)
    (profile : Array Std.U8 64#usize) (version : Std.U32)
    (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize)
    (layout : Std.Usize × Std.Usize × Std.Usize)
    (sr : statement.statement statementFile = ok (some parsed))
    (pr : statement.proof proofFile profile version = ok (some layout))
    (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup)
    (parent : NativeTranscript.Transcript) (world : InputIndexedOracle.World)
    (valid : (OracleProgram.run (NativeGoldPbsValidation.validate pp setup) world).run.1 = true)
    (cfg : setup.config = ⟨1024,728,8,5,1,1⟩) :
    ∃ l r o, ∃ p : ConstructedGoldPbsExternalPacketCodec.Proof,
      parsed = Array.make 3#usize [l,r,o] ∧
      NativeExactCodec.read NativeGoldPbsSetupWire.statementCodec (statementFile.val.map wireByte) =
        some (statementOf l r o) ∧
      NativeExactCodec.read proofCodec (proofFile.val.map wireByte) = some p ∧
      p.1.profileId = profileDigest profile ∧ p.1.protocolVersion = version.bv.toFin ∧
      let digests : NativePrefixCodec.Vector NativeRootMessage.Digest :=
        ⟨(List.ofFn pp).map (fun p => InputIndexedOracle.sha512 world (NativeGoldPbsParameters.contextInput p)),
          by simp⟩
      (OracleProgram.run (NativeGoldPbsInnerBinding.start pp setup (statementOf l r o)
        p.1.payload.sources parent) world).run =
        (some ⟨NativeGoldPbsInnerBinding.append parent setup (statementOf l r o) p.1.payload.sources digests,digests⟩,
         (OracleProgram.run (NativeGoldPbsValidation.validate pp setup) world).run.2 ++
           (List.ofFn pp).map (fun p => .hash (NativeGoldPbsParameters.contextInput p)
             (List.ofFn (InputIndexedOracle.sha512 world (NativeGoldPbsParameters.contextInput p))))) := by
  obtain ⟨l,r,o,arr,st⟩ := calibrated_statement_decode statementFile parsed sr
  obtain ⟨p,id,v,counts,decoded⟩ := calibrated_proof_source_counts proofFile profile version layout pr
  refine ⟨l,r,o,p,arr,st,decoded,id,v,?_⟩
  exact binding_context_execution pp setup _ _ parent world valid cfg (counts setup (by rw [cfg]; rfl))

theorem calibrated_proof_decode (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (layout : Std.Usize × Std.Usize × Std.Usize)
    (run : statement.proof input profile version = ok (some layout)) :
    ∃ p : ConstructedGoldPbsExternalPacketCodec.Proof,
      p.1.profileId = profileDigest profile ∧ p.1.protocolVersion = version.bv.toFin ∧
      NativeExactCodec.read proofCodec (input.val.map wireByte) = some p := by
  obtain ⟨p,id,v,_,decoded⟩ := calibrated_proof_source_counts input profile version layout run
  exact ⟨p,id,v,decoded⟩

/-- The two unsigned subtractions returned by the Rust entrypoint have
strictly ordered operands after the file scanner succeeds. -/
theorem proof_layout_order (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (layout : Std.Usize × Std.Usize × Std.Usize)
    (run : statement.proof input profile version = ok (some layout)) :
    layout.1.val < layout.2.1.val ∧ layout.2.1.val < layout.2.2.val := by
  unfold statement.proof at run
  obtain ⟨o,id,run⟩ := successfulBind run
  obtain _ | start := o <;> try cases Result.ok.inj run
  obtain ⟨o,source,run⟩ := successfulBind run
  obtain _ | relation := o <;> try cases Result.ok.inj run
  obtain ⟨o,had,run⟩ := successfulBind run
  obtain _ | ntt := o <;> try cases Result.ok.inj run
  obtain ⟨o,transforms,run⟩ := successfulBind run
  obtain _ | radix := o <;> try cases Result.ok.inj run
  obtain ⟨accepted,tail,run⟩ := successfulBind run
  cases accepted <;> try cases Result.ok.inj run
  have cursor {A : Type} (codec : NativePrefixCodec.Codec A) (empty : codec.read [] = none)
      (x : A) (left right : Std.Usize)
      (frame : suffix input left = codec.encode x ++ suffix input right) : left.val < right.val := by
    have positive : 0 < (codec.encode x).length := by
      by_contra! zero
      have nil : codec.encode x = [] := List.length_eq_zero_iff.mp (by omega)
      have decoded := codec.read_encode x []
      simp [nil,empty] at decoded
    have length := congrArg List.length frame
    simp only [suffix,List.length_map,List.length_drop,List.length_append] at length
    omega
  obtain ⟨h,left⟩ := hadamard_frame input relation ntt had
  obtain ⟨ts,right⟩ := ntts_frame input ntt radix transforms
  exact ⟨cursor relationCodec rfl h _ _ left,
    cursor (NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec) rfl ts _ _ right⟩

/-- Successful scanning makes the exact native return expression total. -/
theorem proof_section_lengths (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (layout : Std.Usize × Std.Usize × Std.Usize)
    (run : statement.proof input profile version = ok (some layout)) :
    ∃ h n, statement.section_lengths layout.1 layout.2.1 layout.2.2 = ok (h,n) ∧
      h.val = layout.2.1.val - layout.1.val ∧ n.val = layout.2.2.val - layout.2.1.val := by
  obtain ⟨left,right⟩ := proof_layout_order input profile version layout run
  obtain ⟨h,hs,hv,_⟩ := WP.spec_imp_exists (UScalar.sub_spec (x := layout.2.1) (y := layout.1) left.le)
  obtain ⟨n,ns,nv,_⟩ := WP.spec_imp_exists (UScalar.sub_spec (x := layout.2.2) (y := layout.2.1) right.le)
  exact ⟨h,n,by simp [statement.section_lengths,hs,ns],hv,nv⟩

/-- For scanned proof boundaries, the Rust return gate forwards the
verifier error or returns the two measured lengths. -/
theorem native_request_finish_scanned {E : Type}
    (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (layout : Std.Usize × Std.Usize × Std.Usize)
    (scanned : statement.proof input profile version = ok (some layout)) :
    ∃ h n : Std.Usize,
      h.val = layout.2.1.val - layout.1.val ∧ n.val = layout.2.2.val - layout.2.1.val ∧
      ∀ verdict : core.result.Result Unit E,
        statement.finish_request verdict layout.1 layout.2.1 layout.2.2 =
          ok (match verdict with
              | .Ok () => .Ok (h,n)
              | .Err err => .Err err) := by
  obtain ⟨h,n,measured,hValue,nValue⟩ := proof_section_lengths input profile version layout scanned
  refine ⟨h,n,hValue,nValue,?_⟩
  intro verdict
  cases verdict with
  | Ok value =>
    cases value
    simp only [native_request_finish_accepted, measured, bind_tc_ok]
  | Err error => exact native_request_finish_rejected error _ _ _

/-- Both files accepted by the extracted Rust scans form the same canonical
request consumed by the modeled verifier, with the supplied initial memory. -/
theorem calibrated_request_decode {M : Type} (initial : M) (statementFile proofFile : Slice Std.U8)
    (profile : Array Std.U8 64#usize) (version : Std.U32)
    (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize)
    (layout : Std.Usize × Std.Usize × Std.Usize)
    (sr : statement.statement statementFile = ok (some parsed))
    (pr : statement.proof proofFile profile version = ok (some layout)) :
    ∃ l r o, ∃ packet : ConstructedGoldPbsExternalSetup.Packet M,
      parsed = Array.make 3#usize [l,r,o] ∧ packet.statement = statementOf l r o ∧
      packet.proof.profileId = profileDigest profile ∧ packet.proof.protocolVersion = version.bv.toFin ∧
      packet.memory = initial ∧
      decodeFiles initial (statementFile.val.map wireByte) (proofFile.val.map wireByte) = some packet ∧
      decode initial (statementFile.val.map wireByte ++ proofFile.val.map wireByte) = some packet := by
  obtain ⟨l,r,o,arr,st⟩ := calibrated_statement_decode statementFile parsed sr
  obtain ⟨⟨hdr,a,m,k⟩,id,v,p⟩ := calibrated_proof_decode proofFile profile version layout pr
  let packet : ConstructedGoldPbsExternalSetup.Packet M := ⟨statementOf l r o,hdr,a,m,k,initial⟩
  have files : decodeFiles initial (statementFile.val.map wireByte) (proofFile.val.map wireByte) = some packet := by
    simp [decodeFiles,st,p,packet]
  exact ⟨l,r,o,packet,arr,rfl,id,v,rfl,files,(decodeFiles_sound _ _ _ _ files).2.2⟩

/-- Empty requests and reserved initial tags are rejected by both the
extracted splitter and the joined service decoder. -/
theorem calibrated_joined_bad_first_tag {M : Type} (initial : M) (input : Slice Std.U8)
    (bad : input.val = [] ∨
      ∃ suffix, input.val = 254#u8 :: suffix ∨ input.val = 255#u8 :: suffix) :
    statement.joined_files input = ok none ∧ decode initial (input.val.map wireByte) = none := by
  have rejected (h : statement.word input 0#usize = ok none) :
      statement.joined_files input = ok none := by
    simp [statement.joined_files,statement.statement_prefix,statement.ciphertext,h]
  rcases bad with empty | ⟨tail,head | head⟩
  · refine ⟨rejected (word_at_end input _ ?_),?_⟩
    · apply (UScalar.le_equiv ..).mpr
      simp [empty]
    · rw [empty]
      rfl
  · refine ⟨rejected (word_reserved_tag input _ (by simp [head]) (Or.inl ?_)),?_⟩
    · simp [head]
    · rw [head]
      rfl
  · refine ⟨rejected (word_reserved_tag input _ (by simp [head]) (Or.inr ?_)),?_⟩
    · simp [head]
    · rw [head]
      rfl

/-- A model-decoded request with calibrated masks passes the native splitter
and yields exactly the two modeled files. -/
theorem calibrated_decode_implies_joined_split {M : Type} (initial : M)
    (input : Slice Std.U8) (packet : ConstructedGoldPbsExternalSetup.Packet M)
    (decoded : decode initial (input.val.map wireByte) = some packet)
    (hl : packet.statement.leftA.val.length = 728)
    (hr : packet.statement.rightA.val.length = 728)
    (ho : packet.statement.outputA.val.length = 728) :
    ∃ statementFile proofFile, statement.joined_files input = ok (some (statementFile,proofFile)) ∧
      decodeFiles initial (statementFile.val.map wireByte) (proofFile.val.map wireByte) = some packet ∧
      ∃ parsed, statement.statement statementFile = ok (some parsed) := by
  obtain ⟨memory,encoded⟩ := (decode_iff ..).mp decoded
  obtain ⟨s,b,split,statementBytes,proofBytes,statementScan⟩ :=
    canonical_joined_files input packet.statement hl hr ho _ encoded.symm
  exact ⟨s,b,split,(decodeFiles_iff ..).mpr ⟨memory,statementBytes.symm,proofBytes.symm⟩,statementScan⟩

private theorem proofCodec_sections_frame (p : ConstructedGoldPbsExternalPacketCodec.Proof) :
    proofCodec.encode p =
      (NativePrefixCodec.product NativeByteCodec.digest NativeGoldPbsSetupWire.bitsCodec).encode
        (p.1.profileId,p.1.protocolVersion) ++
          (NativeGoldPbsSetupWire.sourceCodec.encode p.1.payload.sources ++
            (relationCodec.encode p.1.payload.hadamard ++
              ((NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).encode p.1.payload.ntt ++
                tailCodec.encode (p.1.payload.decomposition,p.2)))) := by
  simp only [proofCodec,headerCodec,tailCodec,NativePrefixCodec.product,NativePrefixCodec.transport,List.append_assoc]
  rfl

/-- Model acceptance identifies the canonical header, sources, Hadamard proof
and NTT proof vector in the exact file returned by the splitter. -/
theorem calibrated_response_split_sections {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (initial : M) (input : Slice Std.U8) (world : InputIndexedOracle.World)
    (verdict : ConstructedGoldPbsExternalVerifier.response trusted.bundle
      (ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots)
      (input.val.map wireByte) world = true) :
    ∃ (s b : Slice Std.U8) (sources : NativeGoldPbsSetupWire.Sources)
      (hadamard : NativeGoldRelationVerification.Proof)
      (ntts : NativePrefixCodec.Vector NativeGoldNttRelationWire.Proof) (tail : NativePrefixCodec.Vector NativeGoldRadixProgram.Proof × NativeGoldAccumulatorWire.Proof ×
        NativeGoldMonomialWire.Proof × NativeGoldKeySwitchWire.Proof),
      statement.joined_files input = ok (some (s,b)) ∧
      (∃ parsed, statement.statement s = ok (some parsed)) ∧
      sources.coefficients.val.length = 17 ∧ sources.evaluations.val.length = 17 ∧
      sources.inputs.val.length = 2 ∧ sources.accumulators.val.length = 4 ∧
      sources.finalAccumulator.val.length = 2048 ∧
      b.val.map wireByte =
        (NativePrefixCodec.product NativeByteCodec.digest NativeGoldPbsSetupWire.bitsCodec).encode
          (roots.id,12) ++ (NativeGoldPbsSetupWire.sourceCodec.encode sources ++
            (relationCodec.encode hadamard ++
              ((NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).encode ntts ++ tailCodec.encode tail))) := by
  classical
  let deployment := ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots
  change ConstructedGoldPbsExternalVerifier.response trusted.bundle deployment _ world = true at verdict
  cases decodedPair : deployment.decode (input.val.map wireByte) with
  | none => simp [ConstructedGoldPbsExternalVerifier.response,decodedPair] at verdict
  | some pair =>
    obtain ⟨ctx,mem⟩ := pair
    rw [ConstructedGoldPbsExternalVerifier.response,decodedPair] at verdict
    have passed := of_decide_eq_true verdict
    obtain ⟨prior,reached,work,progress,run⟩ := passed.2.2.2
    obtain ⟨proofId,version,built,counts⟩ :=
      ConstructedGoldPbsBlindFrontend.calibrated_header_inputs_sources ctx mem world prior _ run passed.2.1
    have lengths := (NativeGoldPbsPublicInputs.build_spec _ _ _ built)
    cases decoded : decode initial (input.val.map wireByte) with
    | none =>
      simp [deployment,ConstructedGoldPbsExternalSetup.deploy,decoded] at decodedPair
    | some packet =>
      have correspondence := decodedPair
      simp only [deployment,ConstructedGoldPbsExternalSetup.deploy,decoded,Option.map_some,
        Option.some.injEq,Prod.mk.injEq] at correspondence
      have same : packet.statement = ctx.statement :=
        congrArg ConstructedGoldClassicalStandardEntry.Context.statement correspondence.1
      have sameProof : packet.proof = ctx.proof :=
        congrArg ConstructedGoldClassicalStandardEntry.Context.proof correspondence.1
      have sameId : roots.id = ctx.id :=
        congrArg ConstructedGoldClassicalStandardEntry.Context.id correspondence.1
      rw [← same] at lengths
      obtain ⟨s,b,split,files,statementScan⟩ := calibrated_decode_implies_joined_split initial input packet decoded
        lengths.1 lengths.2.1 lengths.2.2.1
      have fields := (decodeFiles_iff ..).mp files
      have header := proofCodec_sections_frame (packet.proof,packet.accumulator,packet.monomial,packet.switching)
      have sizes : packet.proof.payload.sources.coefficients.val.length = 17 ∧
          packet.proof.payload.sources.evaluations.val.length = 17 ∧
          packet.proof.payload.sources.inputs.val.length = 2 ∧
          packet.proof.payload.sources.accumulators.val.length = 4 ∧
          packet.proof.payload.sources.finalAccumulator.val.length = 2048 := by
        simpa only [sameProof] using counts
      refine ⟨s,b,packet.proof.payload.sources,packet.proof.payload.hadamard,packet.proof.payload.ntt,
        (packet.proof.payload.decomposition,packet.accumulator,packet.monomial,packet.switching),
        split,statementScan,sizes.1,sizes.2.1,sizes.2.2.1,
        sizes.2.2.2.1,sizes.2.2.2.2,?_⟩
      rw [← fields.2.2,header]
      have id : packet.proof.profileId = roots.id := by rw [sameProof,proofId,sameId]
      have ver : packet.proof.protocolVersion = 12 := by rw [sameProof,version]
      change (NativePrefixCodec.product NativeByteCodec.digest NativeGoldPbsSetupWire.bitsCodec).encode
        (packet.proof.profileId,packet.proof.protocolVersion) ++ _ = _
      rw [id,ver]

/-- Model acceptance determines the expected header and the calibrated source vectors. -/
theorem calibrated_response_split_sources {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (initial : M) (input : Slice Std.U8) (world : InputIndexedOracle.World)
    (verdict : ConstructedGoldPbsExternalVerifier.response trusted.bundle
      (ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots)
      (input.val.map wireByte) world = true) :
    ∃ (s b : Slice Std.U8) (sources : NativeGoldPbsSetupWire.Sources) (tail : InputIndexedOracle.Input),
      statement.joined_files input = ok (some (s,b)) ∧
      sources.coefficients.val.length = 17 ∧ sources.evaluations.val.length = 17 ∧
      sources.inputs.val.length = 2 ∧ sources.accumulators.val.length = 4 ∧
      sources.finalAccumulator.val.length = 2048 ∧
      b.val.map wireByte =
        (NativePrefixCodec.product NativeByteCodec.digest NativeGoldPbsSetupWire.bitsCodec).encode
          (roots.id,12) ++ (NativeGoldPbsSetupWire.sourceCodec.encode sources ++ tail) := by
  obtain ⟨s,b,sources,hadamard,ntts,tail,split,_,co,ev,ins,acc,finalSize,frame⟩ :=
    calibrated_response_split_sections trusted key roots initial input world verdict
  exact ⟨s,b,sources,relationCodec.encode hadamard ++
    ((NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).encode ntts ++ tailCodec.encode tail),
    split,co,ev,ins,acc,finalSize,frame⟩

/-- Every accepted model request has the deployment's canonical proof header. -/
theorem calibrated_response_split_header {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (initial : M) (input : Slice Std.U8) (world : InputIndexedOracle.World)
    (verdict : ConstructedGoldPbsExternalVerifier.response trusted.bundle
      (ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots)
      (input.val.map wireByte) world = true) :
    ∃ s b tail, statement.joined_files input = ok (some (s,b)) ∧
      b.val.map wireByte =
        (NativePrefixCodec.product NativeByteCodec.digest NativeGoldPbsSetupWire.bitsCodec).encode
          (roots.id,12) ++ tail := by
  obtain ⟨s,b,sources,tail,split,_,_,_,_,_,frame⟩ :=
    calibrated_response_split_sources trusted key roots initial input world verdict
  exact ⟨s,b,NativeGoldPbsSetupWire.sourceCodec.encode sources ++ tail,split,frame⟩

/-- Every accepted model request passes native splitting. -/
theorem calibrated_response_implies_joined_split {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (initial : M) (input : Slice Std.U8) (world : InputIndexedOracle.World)
    (verdict : ConstructedGoldPbsExternalVerifier.response trusted.bundle
      (ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots)
      (input.val.map wireByte) world = true) :
    ∃ s b, statement.joined_files input = ok (some (s,b)) := by
  obtain ⟨s,b,_,split,_⟩ := calibrated_response_split_header trusted key roots initial input world verdict
  exact ⟨s,b,split⟩

/-- When the native profile matches the enrolled profile, a model acceptance
also passes the extracted native proof header check. -/
theorem calibrated_response_implies_proof_prefix {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (initial : M) (input : Slice Std.U8) (world : InputIndexedOracle.World)
    (profile : Array Std.U8 64#usize) (pinned : roots.id = profileDigest profile)
    (verdict : ConstructedGoldPbsExternalVerifier.response trusted.bundle
      (ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots)
      (input.val.map wireByte) world = true) :
    ∃ s b start, statement.joined_files input = ok (some (s,b)) ∧
      statement.proof_prefix b profile 12#u32 = ok (some start) := by
  obtain ⟨s,b,tail,split,frame⟩ := calibrated_response_split_header trusted key roots initial input world verdict
  rw [pinned] at frame
  obtain ⟨stop,header,_⟩ := canonical_proof_prefix b profile 12#u32 tail frame
  exact ⟨s,b,stop,split,header⟩

/-- A model acceptance passes the native splitter, header, and source scan
when the native profile is the one enrolled by model setup. -/
theorem calibrated_response_implies_sources_end {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (initial : M) (input : Slice Std.U8) (world : InputIndexedOracle.World)
    (profile : Array Std.U8 64#usize) (pinned : roots.id = profileDigest profile)
    (verdict : ConstructedGoldPbsExternalVerifier.response trusted.bundle
      (ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots)
      (input.val.map wireByte) world = true) :
    ∃ s b start stop, statement.joined_files input = ok (some (s,b)) ∧
      statement.proof_prefix b profile 12#u32 = ok (some start) ∧
      statement.sources_end b start = ok (some stop) := by
  obtain ⟨s,b,sources,tail,split,co,ev,ins,acc,finalSize,frame⟩ :=
    calibrated_response_split_sources trusted key roots initial input world verdict
  rw [pinned] at frame
  obtain ⟨start,stop,header,scanned,_⟩ :=
    canonical_proof_sources_end b profile 12#u32 sources tail co ev ins acc finalSize frame
  exact ⟨s,b,start,stop,split,header,scanned⟩

/-- A model acceptance passes the extracted scans through the Hadamard proof
and all remaining proof fields through EOF, with the native profile pinned to model setup. -/
theorem calibrated_response_implies_proof_scan {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (initial : M) (input : Slice Std.U8) (world : InputIndexedOracle.World)
    (profile : Array Std.U8 64#usize) (pinned : roots.id = profileDigest profile)
    (verdict : ConstructedGoldPbsExternalVerifier.response trusted.bundle
      (ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots)
      (input.val.map wireByte) world = true) :
    ∃ s b start relation ntt stop, statement.joined_files input = ok (some (s,b)) ∧
      (∃ parsed, statement.statement s = ok (some parsed)) ∧
      statement.proof_prefix b profile 12#u32 = ok (some start) ∧
      statement.sources_end b start = ok (some relation) ∧
      statement.hadamard_end b relation = ok (some ntt) ∧
      statement.ntts_end b ntt = ok (some stop) ∧
      statement.proof b profile 12#u32 = ok (some (relation,ntt,stop)) := by
  obtain ⟨s,b,sources,hadamard,ntts,tail,split,statementScan,co,ev,ins,acc,finalSize,frame⟩ :=
    calibrated_response_split_sections trusted key roots initial input world verdict
  rw [pinned] at frame
  obtain ⟨start,relation,header,sourceScan,afterSources⟩ :=
    canonical_proof_sources_end b profile 12#u32 sources _ co ev ins acc finalSize frame
  obtain ⟨ntt,hadamardScan,afterHadamard⟩ := canonical_hadamard_end b relation hadamard _ afterSources
  obtain ⟨stop,nttScan,afterNtts⟩ := canonical_ntts_end b ntt ntts (tailCodec.encode tail) afterHadamard
  have scanned := canonical_proof_tail b stop tail afterNtts
  exact ⟨s,b,start,relation,ntt,stop,split,statementScan,header,sourceScan,hadamardScan,nttScan,
    by simp [statement.proof,header,sourceScan,hadamardScan,nttScan,scanned]⟩

/-- A model acceptance passes the extracted scans through the Hadamard proof
and the NTT proof vector, with the native profile pinned to model setup. -/
theorem calibrated_response_implies_ntts_end {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (initial : M) (input : Slice Std.U8) (world : InputIndexedOracle.World)
    (profile : Array Std.U8 64#usize) (pinned : roots.id = profileDigest profile)
    (verdict : ConstructedGoldPbsExternalVerifier.response trusted.bundle
      (ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots)
      (input.val.map wireByte) world = true) :
    ∃ s b start relation ntt stop, statement.joined_files input = ok (some (s,b)) ∧
      statement.proof_prefix b profile 12#u32 = ok (some start) ∧
      statement.sources_end b start = ok (some relation) ∧
      statement.hadamard_end b relation = ok (some ntt) ∧
      statement.ntts_end b ntt = ok (some stop) := by
  obtain ⟨s,b,start,relation,ntt,stop,split,_,header,sources,hadamard,ntts,_⟩ :=
    calibrated_response_implies_proof_scan trusted key roots initial input world profile pinned verdict
  exact ⟨s,b,start,relation,ntt,stop,split,header,sources,hadamard,ntts⟩

/-- After the Rust splitter returns a boundary, the two modeled decoders
agree on both successful decoding and rejection, for any proof suffix. -/
theorem calibrated_joined_decoder_eq {M : Type} (initial : M)
    (input statementFile proofFile : Slice Std.U8)
    (split : statement.joined_files input = ok (some (statementFile,proofFile))) :
    decode initial (input.val.map wireByte) =
      decodeFiles initial (statementFile.val.map wireByte) (proofFile.val.map wireByte) := by
  obtain ⟨fields,stop,scan,bytes,suffix⟩ := joined_files_prefix input statementFile proofFile split
  obtain ⟨l,r,o,_,parsed⟩ := calibrated_statement_prefix_decode input fields stop scan
  rw [← suffix] at parsed
  have joined := congrArg (List.map wireByte) bytes
  rw [List.map_append] at joined
  apply Option.ext
  intro packet
  constructor
  · intro decoded
    obtain ⟨memory,encoded⟩ := (decode_iff ..).mp decoded
    have observed := parsed
    rw [← encoded, NativePrefixCodec.Codec.read_encode] at observed
    have proofBytes := (Prod.mk.inj (Option.some.inj observed)).2
    rw [proofBytes,← joined] at encoded
    exact (decodeFiles_iff ..).mpr ⟨memory,List.append_cancel_right encoded,proofBytes⟩
  · intro decoded
    rw [← joined]
    exact (decodeFiles_sound _ _ _ _ decoded).2.2

/-- At the extracted boundary the modeled verifier runs the same oracle
program under both input conventions, including on malformed proof suffixes. -/
theorem calibrated_joined_verifyProgram_eq {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (initial : M) (input statementFile proofFile : Slice Std.U8)
    (split : statement.joined_files input = ok (some (statementFile,proofFile))) :
    ConstructedGoldPbsExternalVerifier.verifyProgram trusted.bundle
      (ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots) (input.val.map wireByte) =
    ConstructedGoldPbsExternalVerifier.verifyProgram trusted.bundle
      (ConstructedGoldPbsExternalSetup.deploy trusted key (decodeFiles initial (statementFile.val.map wireByte)) roots)
      (proofFile.val.map wireByte) := by
  simp only [ConstructedGoldPbsExternalVerifier.verifyProgram,ConstructedGoldPbsExternalSetup.deploy,
    calibrated_joined_decoder_eq initial input statementFile proofFile split]

/-- Dispatching on the extracted splitter gives the same modeled verdict
on every request, including requests rejected at the split. -/
theorem calibrated_joined_response_eq {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (initial : M) (input : Slice Std.U8) (world : InputIndexedOracle.World) :
    (match statement.joined_files input with
    | ok (some (s,b)) => ConstructedGoldPbsExternalVerifier.response trusted.bundle
        (ConstructedGoldPbsExternalSetup.deploy trusted key (decodeFiles initial (s.val.map wireByte)) roots)
        (b.val.map wireByte) world
    | _ => false) =
      ConstructedGoldPbsExternalVerifier.response trusted.bundle
        (ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots)
        (input.val.map wireByte) world := by
  obtain ⟨result,split⟩ := joined_files_total input
  rw [split]
  cases result with
  | none =>
    cases accepted : ConstructedGoldPbsExternalVerifier.response trusted.bundle
        (ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots)
        (input.val.map wireByte) world with
    | false => rfl
    | true =>
      obtain ⟨s,b,acceptedSplit⟩ :=
        calibrated_response_implies_joined_split trusted key roots initial input world accepted
      rw [split] at acceptedSplit
      cases Result.ok.inj acceptedSplit
  | some pair =>
    obtain ⟨s,b⟩ := pair
    have same := congrArg (fun p => (OracleProgram.run p world).run.1)
      (calibrated_joined_verifyProgram_eq trusted key roots initial input s b split)
    simpa only [ConstructedGoldPbsExternalVerifier.verifyProgram_value] using same.symm

/-- Applying the three extracted scans before the modeled two-file verifier
preserves the joined model's verdict on every request. -/
theorem calibrated_joined_scan_response_eq {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (initial : M) (input : Slice Std.U8) (world : InputIndexedOracle.World)
    (profile : Array Std.U8 64#usize) (pinned : roots.id = profileDigest profile) :
    (match statement.joined_files input with
    | ok (some (s,b)) =>
      match statement.statement s, statement.proof b profile 12#u32 with
      | ok (some _), ok (some _) => ConstructedGoldPbsExternalVerifier.response trusted.bundle
          (ConstructedGoldPbsExternalSetup.deploy trusted key (decodeFiles initial (s.val.map wireByte)) roots)
          (b.val.map wireByte) world
      | _, _ => false
    | _ => false) =
      ConstructedGoldPbsExternalVerifier.response trusted.bundle
        (ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots)
        (input.val.map wireByte) world := by
  have dispatch := calibrated_joined_response_eq trusted key roots initial input world
  cases verdict : ConstructedGoldPbsExternalVerifier.response trusted.bundle
      (ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots)
      (input.val.map wireByte) world with
  | true =>
    obtain ⟨s,b,start,relation,ntt,stop,split,⟨parsed,statementScan⟩,_,_,_,_,proofScan⟩ :=
      calibrated_response_implies_proof_scan trusted key roots initial input world profile pinned verdict
    simpa only [split,statementScan,proofScan,verdict] using dispatch
  | false =>
    obtain ⟨result,split⟩ := joined_files_total input
    rw [split]
    cases result with
    | none => rfl
    | some pair =>
      obtain ⟨s,b⟩ := pair
      have rejected : ConstructedGoldPbsExternalVerifier.response trusted.bundle
          (ConstructedGoldPbsExternalSetup.deploy trusted key (decodeFiles initial (s.val.map wireByte)) roots)
          (b.val.map wireByte) world = false := by
        simpa only [split,verdict] using dispatch
      change (match statement.statement s, statement.proof b profile 12#u32 with
        | ok (some _), ok (some _) => ConstructedGoldPbsExternalVerifier.response trusted.bundle
            (ConstructedGoldPbsExternalSetup.deploy trusted key (decodeFiles initial (s.val.map wireByte)) roots)
            (b.val.map wireByte) world
        | _, _ => false) = false
      cases statement.statement s with
      | fail _ | div => rfl
      | ok st =>
        cases st with
        | none => rfl
        | some _ =>
          cases statement.proof b profile 12#u32 with
          | fail _ | div => rfl
          | ok pf => cases pf <;> first | exact rejected | rfl

/-- Successful native joined-request scans decode the exact bytes charged
by the adaptive service, including their original statement/proof boundary. -/
theorem calibrated_joined_request_decode {M : Type} (initial : M) (input statementFile proofFile : Slice Std.U8)
    (profile : Array Std.U8 64#usize) (version : Std.U32)
    (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize)
    (layout : Std.Usize × Std.Usize × Std.Usize)
    (split : statement.joined_files input = ok (some (statementFile,proofFile)))
    (sr : statement.statement statementFile = ok (some parsed))
    (pr : statement.proof proofFile profile version = ok (some layout)) :
    ∃ l r o, ∃ packet : ConstructedGoldPbsExternalSetup.Packet M,
      parsed = Array.make 3#usize [l,r,o] ∧ packet.statement = statementOf l r o ∧
      packet.proof.profileId = profileDigest profile ∧ packet.proof.protocolVersion = version.bv.toFin ∧
      packet.memory = initial ∧
      decodeFiles initial (statementFile.val.map wireByte) (proofFile.val.map wireByte) = some packet ∧
      decode initial (input.val.map wireByte) = some packet := by
  obtain ⟨l,r,o,packet,fields,st,id,v,memory,files,joined⟩ :=
    calibrated_request_decode initial statementFile proofFile profile version parsed layout sr pr
  refine ⟨l,r,o,packet,fields,st,id,v,memory,files,?_⟩
  rw [← joined_files_reconstruct input statementFile proofFile split,List.map_append]
  exact joined

/-- The joined scanner and the deployed service decode the same claim.
In particular the output ciphertext used for the risk event comes from
the third tuple checked by the Rust entrypoint. -/
theorem calibrated_joined_claim_agreement {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (initial : M) (input statementFile proofFile : Slice Std.U8)
    (profile : Array Std.U8 64#usize) (version : Std.U32)
    (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize)
    (layout : Std.Usize × Std.Usize × Std.Usize)
    (split : statement.joined_files input = ok (some (statementFile,proofFile)))
    (sr : statement.statement statementFile = ok (some parsed))
    (pr : statement.proof proofFile profile version = ok (some layout)) :
    let deployment := ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots
    ∃ l r o decoded,
      parsed = Array.make 3#usize [l,r,o] ∧
      deployment.decode (input.val.map wireByte) = some (decoded,initial) ∧
      decoded.statement = statementOf l r o := by
  obtain ⟨l,r,o,packet,fields,claim,_,_,memory,_,joined⟩ :=
    calibrated_joined_request_decode initial input statementFile proofFile profile version parsed layout split sr pr
  dsimp only [ConstructedGoldPbsExternalSetup.deploy]
  rw [joined,Option.map_some,memory]
  exact ⟨l,r,o,_,fields,rfl,claim⟩

open ConstructedGoldPbsExperiment (Reference claimedInput claimedOutput) in
/-- Compare the ciphertext in the Rust statement fields with the calibrated
PBS reference for the same two parsed inputs. -/
def calibratedParsedIncorrect (key : ConstructedGoldPbsExternalSetup.Key)
    (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize) : Prop :=
  match parsed.val with
  | [left,right,output] =>
    let st := statementOf left right output
    claimedOutput st ≠ (⟨1,key,claimedInput st⟩ : Reference).output
  | _ => False

open ConstructedGoldPbsExperiment ConstructedGoldPbsExternalVerifier in
/-- A wrong output reported from the joined Rust statement is the wrong
claim used by the risk transfer theorem for the same request. -/
theorem calibrated_joined_incorrect_claim {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (initial : M) (input statementFile proofFile : Slice Std.U8)
    (profile : Array Std.U8 64#usize) (version : Std.U32)
    (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize)
    (layout : Std.Usize × Std.Usize × Std.Usize)
    (split : statement.joined_files input = ok (some (statementFile,proofFile)))
    (sr : statement.statement statementFile = ok (some parsed))
    (pr : statement.proof proofFile profile version = ok (some layout))
    (incorrect : calibratedParsedIncorrect key parsed) :
    let deployment := ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots
    ∃ decoded mem, deployment.decode (input.val.map wireByte) = some (decoded,mem) ∧
      claimedOutput decoded.statement ≠ (reference deployment decoded).output := by
  obtain ⟨l,r,o,decoded,fields,parsedAt,claim⟩ :=
    calibrated_joined_claim_agreement trusted key roots initial input statementFile proofFile profile version
      parsed layout split sr pr
  refine ⟨decoded,initial,parsedAt,?_⟩
  rw [fields] at incorrect
  have mismatch := incorrect
  simp only [reference,ConstructedGoldPbsExternalSetup.deploy,claim]
  exact mismatch

/-- Interpret the claimed ciphertext directly from a joined request. -/
def calibratedJoinedIncorrect (key : ConstructedGoldPbsExternalSetup.Key) (input : Slice Std.U8) : Prop :=
  match statement.joined_files input with
  | ok (some (statementFile,_)) =>
    match statement.statement statementFile with
    | ok (some parsed) => calibratedParsedIncorrect key parsed
    | _ => False
  | _ => False

open ConstructedGoldPbsExperiment ConstructedGoldPbsExternalVerifier in
/-- On accepted requests, the incorrect-claim event needs only the original
joined bytes. Acceptance supplies the successful proof scan used in decoding. -/
theorem calibrated_joined_claim_refinement {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (initial : M) (input : Slice Std.U8) (world : InputIndexedOracle.World)
    (profile : Array Std.U8 64#usize) (pinned : roots.id = profileDigest profile)
    (accepted : response trusted.bundle
      (ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots)
      (input.val.map wireByte) world = true)
    (incorrect : calibratedJoinedIncorrect key input) :
    let deployment := ConstructedGoldPbsExternalSetup.deploy trusted key (decode initial) roots
    ∃ decoded mem, deployment.decode (input.val.map wireByte) = some (decoded,mem) ∧
      claimedOutput decoded.statement ≠ (reference deployment decoded).output := by
  obtain ⟨s,b,_,relation,ntt,stop,split,⟨parsed,statementScan⟩,_,_,_,_,proofScan⟩ :=
    calibrated_response_implies_proof_scan trusted key roots initial input world profile pinned accepted
  have wrong : calibratedParsedIncorrect key parsed := by
    simpa only [calibratedJoinedIncorrect,split,statementScan] using incorrect
  exact calibrated_joined_incorrect_claim trusted key roots initial input s b profile 12#u32 parsed
    (relation,ntt,stop) split statementScan proofScan wrong

open ClassicalGoldRoleBundle ConstructedGoldPbsIncrementSplit ConstructedGoldPbsExternalSetup
  InputIndexedOracle in
/-- Read the two commitment arrays and three digests computed by setup. -/
noncomputable def calibratedSetupRoots {M : Type} (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : Key) (world : World) : Roots :=
  let committed := (OracleProgram.run (keyRoots trusted.bundle (nttRoot trusted.runtime.tables) key) world).run.1
  ⟨committed.1,committed.2,
    sha512 world (NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description trusted.bundle.specification)),
    sha512 world (NativeGoldPbsParameters.contextInput (parameters trusted.bundle .coefficients)),
    sha512 world (NativeGoldPbsParameters.contextInput (parameters trusted.bundle .finalCoefficients))⟩

open ConstructedGoldPbsExternalSetup InputIndexedOracle in
theorem calibrated_setup_deployment {M : Type} (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : Key) (initial : M) (world : World) :
    (OracleProgram.run (setup trusted key (decode initial)) world).run.1 =
      deploy trusted key (decode initial) (calibratedSetupRoots trusted key world) := by
  simp only [setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
    OracleProgram.run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,List.append_nil,
    calibratedSetupRoots]

open ClassicalGoldRoleBundle ConstructedGoldPbsIncrementSplit ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier ConstructedGoldPbsExperiment InputIndexedOracle in
/-- The deployed setup supplies the exact reference key and profile digest
used by the joined-request incorrect-claim test. -/
theorem calibrated_setup_joined_claim_refinement {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M) (key : Key) (initial : M)
    (input : Slice Std.U8) (world : InputIndexedOracle.World)
    (profile : Array Std.U8 64#usize)
    (pinned : sha512 world
      (NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description trusted.bundle.specification)) =
      profileDigest profile)
    (accepted : response trusted.bundle (OracleProgram.run (setup trusted key (decode initial)) world).run.1
      (input.val.map wireByte) world = true)
    (incorrect : calibratedJoinedIncorrect key input) :
    let deployment := (OracleProgram.run (setup trusted key (decode initial)) world).run.1
    ∃ decoded mem, deployment.decode (input.val.map wireByte) = some (decoded,mem) ∧
      claimedOutput decoded.statement ≠ (reference deployment decoded).output := by
  rw [calibrated_setup_deployment] at accepted ⊢
  exact calibrated_joined_claim_refinement trusted key (calibratedSetupRoots trusted key world)
    initial input world profile pinned accepted incorrect


end HasteBootsExtractedStatement
