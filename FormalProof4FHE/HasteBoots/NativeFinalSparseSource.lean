module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputRadixQuote
public import FormalProof4FHE.HasteBoots.SingleOpeningSelectedChecks
@[expose] public section

/-! The final-source room at a column cut is determined by the literal
key and the source log frozen at its field exposure. Sparse checkpoints
are charged at their original first column read. -/
namespace FormalProof4FHE.HasteBoots.NativeFinalSparseSource
open InputIndexedOracle (Input World law)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open OracleProgram (Program run runPrefix)
open NativeFinalColumnOverlap (Draw)
open NativeFinalColumnOverlapLifetime (nativeDraw firstReadPacketTest)
open MeasureTheory ProbabilityTheory OracleSpec OracleComp
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

def known (dummy context root : Digest) (source : NativeRootFamilySourceSelection.Log) : Finset (Fin 32) :=
  let tag : NativeMerkleShapeFamily.Tag := (context, 5)
  Finset.univ.filter fun position =>
    (NativeGoldRawAvailability.frozenPayload dummy NativeMerkleShapeFamily.height tag
      ⟨root, source⟩ (Fin.ofNat _ position.val)).isSome

def selected (dummy : Digest) (history : List Observation) (key : Input) : Option (Finset (Fin 32)) := do
  let decoded ← SingleOpeningChallengeLink.parse key
  if decoded.column.index.label = NativeGoldPcsColumns.label ∧ decoded.column.index.domain.val = 32 ∧
      decoded.column.index.count.val = 128 then
    let source ← SingleOpeningFirstFieldSource.recover dummy history decoded.field
    some (known dummy decoded.field.data.context decoded.field.data.root source)
  else none

def test (available : Option (Finset (Fin 32))) (draw : Draw) : Prop :=
  available.elim False (fun positions => positions.card ≤ 15 ∧ ∀ i, draw i ∈ positions)

theorem uniform_test (available : Option (Finset (Fin 32))) :
    Pr{let draw ← $ᵗ Draw}[test available draw] ≤ (1 : ENNReal)/2^139 := by
  cases available with
  | none => exact (prEvent_eq_zero_of_forall_not _ _ (fun _ => id)).le.trans zero_le
  | some positions =>
    by_cases sparse : positions.card ≤ 15
    · have equal : test (some positions) = (fun draw : Draw => ∀ i, draw i ∈ positions) := by
        funext draw
        simp only [test, Option.elim_some, sparse, true_and]
      rw [equal, ColumnOpening.probability_all_draws_in]
      change ((positions.card : ENNReal) / 32)^128 ≤ _
      have size : (positions.card : ENNReal) ≤ 15 := by exact_mod_cast sparse
      have rate : ((15 : NNReal)/32)^128 ≤ (1 : NNReal)/2^139 := by
        rw [← NNReal.coe_le_coe]
        norm_num
      have cast := ENNReal.coe_le_coe.mpr rate
      simp only [ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
        ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
        ENNReal.coe_div (by positivity : (2 : NNReal)^139 ≠ 0)] at cast
      exact (pow_le_pow_left₀ zero_le (ENNReal.div_le_div_right size 32) 128).trans cast
    · exact (prEvent_eq_zero_of_forall_not _ _ (fun _ h => sparse h.1)).le.trans zero_le

theorem lifetime {A : Type} (program : Program A) (dummy : Digest) :
    law {world | ∃ position, firstReadPacketTest
      (fun packet key => test (selected dummy packet.2 key))
      (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^139) ∂law :=
  NativeFinalColumnOverlapLifetime.first_read_packet_test_lifetime program
    (fun packet key => test (selected dummy packet.2 key)) _ (fun _ _ => uniform_test _)

theorem observed {A : Type} (program : Program A) (dummy : Digest) (world : World) (key : Input)
    (first : ProgramFirstStreamRead.First program world key)
    (decoded : SingleOpeningChallengeLink.View) (parsed : SingleOpeningChallengeLink.parse key = some decoded)
    (label : decoded.column.index.label = NativeGoldPcsColumns.label)
    (domain : decoded.column.index.domain.val = 32) (quota : decoded.column.index.count.val = 128)
    (source : NativeRootFamilySourceSelection.Log)
    (frozen : SingleOpeningFirstFieldSource.recover dummy (runPrefix first.position program world).run.2 decoded.field = some source)
    (sparse : (known dummy decoded.field.data.context decoded.field.data.root source).card ≤ 15)
    (included : ∀ i, nativeDraw key world i ∈ known dummy decoded.field.data.context decoded.field.data.root source) :
    firstReadPacketTest (fun packet key => test (selected dummy packet.2 key))
      (runPrefix first.position program world).run world := by
  have found : selected dummy (runPrefix first.position program world).run.2 key =
      some (known dummy decoded.field.data.context decoded.field.data.root source) := by
    simp only [selected, parsed, Option.bind_eq_bind, Option.bind_some, label, domain, quota, and_self, ite_true, frozen]
  simp only [firstReadPacketTest, first.selected, Option.elim_some, found, test]
  exact ⟨sparse, included⟩

theorem accepted_available {A Memory : Type} (program : Program A) (dummy : Digest) (world : World)
    (ctx : NativeGoldPcsExecution.Context) (work : NativeGoldPcsWorkers.Prepared)
    (sample : NativeIndexRequest.Result) (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample)
    (origin : CacheBackedSingleOpening.Origin ctx) (choose : NativeGoldPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (accepted : SingleOpeningAvailability.Accepted world (run program world).run.2 ctx choose fuel memory work)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (first : ProgramFirstStreamRead.First program world (SingleOpeningColumnLaw.input receipt world))
    (logSize : NativeGoldBlockCode.logSize ctx.parameters.code = 5)
    (domain : ctx.parameters.code.blocks.val = 32) (quota : ctx.parameters.queries.val = 128)
    (responseFits : (SingleOpeningColumnLaw.payload ctx.opening).length < TranscriptFrame.lengthLimit)
    (decoded : SingleOpeningChallengeLink.View)
    (parsed : SingleOpeningChallengeLink.parse (SingleOpeningColumnLaw.input receipt world) = some decoded)
    (source : NativeRootFamilySourceSelection.Log)
    (frozen : SingleOpeningFirstFieldSource.recover dummy (runPrefix first.position program world).run.2 decoded.field = some source) :
    selected dummy (runPrefix first.position program world).run.2 (SingleOpeningColumnLaw.input receipt world) =
      some (known dummy decoded.field.data.context decoded.field.data.root source) ∧
    ∀ index, nativeDraw (SingleOpeningColumnLaw.input receipt world) world index ∈
      known dummy decoded.field.data.context decoded.field.data.root source := by
  have acceptedCopy := accepted
  obtain ⟨⟨before, parent, valid, fits⟩, completion, _, executed, _, _⟩ := acceptedCopy
  have prepared := (NativeGoldPcsProgram.completed_origin ctx choose fuel memory world work completion executed).prepared
  obtain ⟨_, phase, _, _, _, _, root, _, _, domainAt, quotaAt, label, _⟩ :=
    SingleOpeningPreparedChallenge.parsed_origin receipt prepared before parent valid fits responseFits decoded parsed
  have fieldParsed := SingleOpeningFirstFieldSource.linked_field_parsed _ decoded parsed
  have fieldInput : (SingleOpeningRandomLaw.phase receipt).pending.input = SingleOpeningFirstFieldSource.input decoded.field := by
    rw [← phase]
    exact SingleOpeningFieldInputView.phase_input decoded.field ctx.transcript.profile
  have frozenFull : SingleOpeningFirstFieldSource.recover dummy (run program world).run.2 decoded.field = some source := by
    have lifted := SingleOpeningFirstFieldSource.recover_append dummy (runPrefix first.position program world).run.2
      ((run program world).run.2.drop first.position) decoded.field source frozen
    rw [first.history, List.take_append_drop] at lifted
    exact lifted
  have truthful := (OracleProgram.run_replay program).truthful world
  obtain ⟨view, contextAt, logAt, sampleAt⟩ := SingleOpeningSelectedChecks.recovered_view dummy receipt origin choose fuel memory
    (run program world).run.2 decoded.field (by rw [fieldInput]; exact fieldParsed) source frozenFull accepted truthful safe
  have covered := NativeGoldSingleCandidateSeparation.accepted_draws_known dummy ctx world work (run program world).run.2 origin
    view choose fuel memory accepted truthful safe
  have shape := NativeIndexRequest.accepted_shape _ _ _ _ world sample receipt.column_request
  obtain ⟨draw, typed⟩ := NativeGoldPcsDraws.typed_complete 5 128 sample.draws (shape.1.trans quota)
    (by change ∀ value ∈ sample.draws, value < 32; rw [← domain]; exact shape.2.2.2.2.1)
  have raw := NativeGoldKeySwitchInputRadixQuote.raw_draw_of_receipt ctx world receipt domain quota draw typed
  have ordered := view.ordered.trans (congrArg NativeIndexRequest.Result.draws sampleAt)
  rw [← NativeGoldPcsDraws.typed_values 5 128 sample.draws draw typed] at ordered
  have domainVal : decoded.column.index.domain.val = 32 := by rw [domainAt]; exact domain
  have quotaVal : decoded.column.index.count.val = 128 := by rw [quotaAt]; exact quota
  constructor
  · simp only [selected, parsed, Option.bind_eq_bind, Option.bind_some, label, domainVal, quotaVal,
      and_self, ite_true, frozen]
  · rw [raw]
    intro index
    have inside : index.val < ctx.parameters.queries.val := by rw [quota]; exact index.isLt
    let old : Fin ctx.parameters.queries.val := ⟨index.val, inside⟩
    have value := congrArg (fun values : List ℕ => values[index.val]?) ordered
    simp only [List.getElem?_map, List.getElem?_ofFn, dite_eq_left inside, dite_eq_left index.isLt, Option.map_some] at value
    have same : (view.draw old).val = (draw index).val := Option.some.inj value
    have recovered := (Finset.mem_filter.mp (covered old)).2
    change (NativeGoldRawAvailability.frozenPayload dummy NativeMerkleShapeFamily.height
      (view.context, Fin.ofNat 64 (NativeGoldBlockCode.logSize ctx.parameters.code)) ⟨ctx.root, view.log⟩
      (Fin.ofNat _ (view.draw old).val)).isSome = true at recovered
    rw [same, logSize, contextAt, logAt, ← root] at recovered
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, recovered⟩

theorem accepted_observed {A Memory : Type} (program : Program A) (dummy : Digest) (world : World)
    (ctx : NativeGoldPcsExecution.Context) (work : NativeGoldPcsWorkers.Prepared)
    (sample : NativeIndexRequest.Result) (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample)
    (origin : CacheBackedSingleOpening.Origin ctx) (choose : NativeGoldPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (accepted : SingleOpeningAvailability.Accepted world (run program world).run.2 ctx choose fuel memory work)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (first : ProgramFirstStreamRead.First program world (SingleOpeningColumnLaw.input receipt world))
    (logSize : NativeGoldBlockCode.logSize ctx.parameters.code = 5)
    (domain : ctx.parameters.code.blocks.val = 32) (quota : ctx.parameters.queries.val = 128)
    (responseFits : (SingleOpeningColumnLaw.payload ctx.opening).length < TranscriptFrame.lengthLimit)
    (decoded : SingleOpeningChallengeLink.View)
    (parsed : SingleOpeningChallengeLink.parse (SingleOpeningColumnLaw.input receipt world) = some decoded)
    (source : NativeRootFamilySourceSelection.Log)
    (frozen : SingleOpeningFirstFieldSource.recover dummy (runPrefix first.position program world).run.2 decoded.field = some source)
    (sparse : (known dummy decoded.field.data.context decoded.field.data.root source).card ≤ 15) :
    ∃ position, firstReadPacketTest (fun packet key => test (selected dummy packet.2 key))
      (runPrefix position program world).run world := by
  have available := accepted_available program dummy world ctx work sample receipt origin choose fuel memory accepted safe
    first logSize domain quota responseFits decoded parsed source frozen
  refine ⟨first.position, ?_⟩
  simp only [firstReadPacketTest, first.selected, Option.elim_some, available.1, test]
  exact ⟨sparse, available.2⟩

def overlapTest (source : Option (Finset (Fin 32))) (first : Option Draw) (later : Draw) : Prop :=
  source.elim False fun available => first.elim False fun early =>
    let fitting := Finset.univ.image early
    (fitting ⊆ available ∧ 7 ≤ fitting.card ∧ (available \ fitting).card ≤ 7) ∧
    (∀ index, later index ∈ available) ∧ (fitting ∩ Finset.univ.image later).card < 8

theorem uniform_overlap (source : Option (Finset (Fin 32))) (first : Option Draw) :
    Pr{let draw ← $ᵗ Draw}[overlapTest source first draw] ≤ (1 : ENNReal)/2^133 := by
  cases source with
  | none => exact (prEvent_eq_zero_of_forall_not _ _ (fun _ => id)).le.trans zero_le
  | some available =>
    cases first with
    | none => exact (prEvent_eq_zero_of_forall_not _ _ (fun _ => id)).le.trans zero_le
    | some early =>
      let fitting := Finset.univ.image early
      by_cases usable : fitting ⊆ available ∧ 7 ≤ fitting.card ∧ (available \ fitting).card ≤ 7
      · have extracted (draw : Draw) (event : overlapTest (some available) (some early) draw) :
            (∀ index, draw index ∈ available) ∧ (fitting ∩ Finset.univ.image draw).card < 8 := event.2
        exact (prEvent_mono _ _ _ extracted).trans
          (BalancedTwoOpeningColumns.final_fitting_available_coverage available fitting (Fintype.card_fin _) 128 rfl
            usable.1 usable.2.1 usable.2.2)
      · exact (prEvent_eq_zero_of_forall_not _ _ (fun _ event => usable event.1)).le.trans zero_le

def quote (ancestor : Input → Option Input) (key : Input) : Option Draw :=
  (ancestor key).bind fun earlier => NativeIndexQuoteView.draw 5 128 earlier key

/-- An actual reconstruction that stays within the recovered set must
hit eight of the original columns, provided at most seven recovered
columns lie outside the earlier draw. -/
theorem overlap_lifetime {A : Type} (program : Program A) (dummy : Digest) (ancestor : Input → Option Input) :
    law {world | ∃ position, firstReadPacketTest
      (fun packet key => overlapTest (selected dummy packet.2 key) (quote ancestor key))
      (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^133) ∂law :=
  NativeFinalColumnOverlapLifetime.first_read_packet_test_lifetime program
    (fun packet key => overlapTest (selected dummy packet.2 key) (quote ancestor key)) _
    (fun _ _ => uniform_overlap _ _)

theorem observed_overlap {A : Type} (program : Program A) (dummy : Digest) (world : World)
    (ancestor : Input → Option Input) (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world)
    (available : Finset (Fin 32))
    (selectedSource : selected dummy (runPrefix cut.first.position program world).run.2
      (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
        NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some available)
    (selectedAncestor : ancestor (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
        NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier)
    (firstInside : Finset.univ.image cut.firstDraw ⊆ available)
    (firstSize : 7 ≤ (Finset.univ.image cut.firstDraw).card)
    (outside : (available \ Finset.univ.image cut.firstDraw).card ≤ 7)
    (laterInside : ∀ index, cut.laterDraw index ∈ available)
    (few : (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8) :
    firstReadPacketTest (fun packet key => overlapTest (selected dummy packet.2 key) (quote ancestor key))
      (runPrefix cut.first.position program world).run world := by
  have raw := Option.some.inj
    ((NativeFinalColumnOverlapLifetime.nativeDraw_value cut.parent NativeGoldPcsColumns.label world).symm.trans cut.draws)
  simp only [firstReadPacketTest, cut.first.selected, Option.elim_some,
    selectedSource, quote, selectedAncestor, Option.bind_some, cut.quoted, overlapTest, raw]
  exact ⟨⟨firstInside, firstSize, outside⟩, laterInside, few⟩

theorem covered_twenty_one {A : Type} (program : Program A) (dummy : Digest) (world : World)
    (ancestor : Input → Option Input) (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world)
    (available : Finset (Fin 32))
    (selectedSource : selected dummy (runPrefix cut.first.position program world).run.2
      (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
        NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some available)
    (selectedAncestor : ancestor (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
        NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier)
    (firstInside : Finset.univ.image cut.firstDraw ⊆ available)
    (firstSize : 14 ≤ (Finset.univ.image cut.firstDraw).card)
    (size : available.card ≤ 21)
    (laterInside : ∀ index, cut.laterDraw index ∈ available)
    (few : (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8) :
    firstReadPacketTest (fun packet key => overlapTest (selected dummy packet.2 key) (quote ancestor key))
      (runPrefix cut.first.position program world).run world := by
  apply observed_overlap program dummy world ancestor cut available selectedSource selectedAncestor firstInside
    (by omega) _ laterInside few
  rw [Finset.card_sdiff_of_subset firstInside]
  omega

end
end FormalProof4FHE.HasteBoots.NativeFinalSparseSource
