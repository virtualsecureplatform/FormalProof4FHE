module
public import FormalProof4FHE.HasteBoots.NativeFinalNoNearbyColumns
public import FormalProof4FHE.HasteBoots.ByteScalarLogWork
public import FormalProof4FHE.HasteBoots.ProgramContinuationPrefix
public import FormalProof4FHE.HasteBoots.ProgramStreamReadCoverage
public import FormalProof4FHE.HasteBoots.CountableCoinOuterBound
public import FormalProof4FHE.HasteBoots.PrivateCoinProgramPrefix
public import FormalProof4FHE.HasteBoots.NativeFieldObservationScope
public import FormalProof4FHE.HasteBoots.NativeGoldPbsPrefixMarker
public import FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames
public import FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorTranscriptExtension
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeFinalColumnWork
open InputIndexedOracle (World Input law)
open NativeRootMessage (Digest)
open OracleProgram (Program run runPrefix)
open NativeGoldPcsExecution (Context)
open NativeIndexExposureRisk (Packet)
open NativeFinalNoNearbyColumns (Failure rate score)
open MeasureTheory ProbabilityTheory
noncomputable section

def IndexKeyBound {A : Type} (program : Program A) (world : World) (cap : ℕ) : Prop :=
  ∃ keys : Finset Input, keys.card ≤ cap ∧ ∀ key offset raw,
    (NativeIndexInputView.parse key).isSome = true →
    NativeTranscript.Observation.output key offset raw ∈ (run program world).run.2 → key ∈ keys

theorem index_key_bound_pure {A : Type} (value : A) (world : World) (cap : ℕ) :
    IndexKeyBound (.pure value) world cap := by
  refine ⟨∅, by simp, ?_⟩
  intro key offset raw parsed observed
  cases observed

theorem single_prelude_not_index (ctx : Context) (world : World)
    (framed : ∀ bound, (run (NativeGoldPcsBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed) world).run.1 = some bound →
      NativeTranscriptFraming.Framed (NativePrimeRequest.prepare bound .vector))
    (key raw : Input) (offset : ℕ)
    (observed : NativeTranscript.Observation.output key offset raw ∈
      (run (NativeGoldPcsPrelude.protocol NativeGoldBlockCode.description ctx.parameters ctx.transcript
        ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel) world).run.2) :
    NativeIndexInputView.parse key = none := by
  rw [NativeGoldPcsPrelude.run_protocol] at observed
  cases shape : NativeBrakedownParameters.build NativeGoldBlockCode.description ctx.parameters with
  | none => simp only [shape, List.not_mem_nil] at observed
  | some geometry =>
    simp only [shape] at observed
    by_cases valid : NativeGoldPcsOpening.check geometry ctx.parameters.queries ctx.opening = true
    · simp only [valid, ite_true] at observed
      let binding := (run (NativeGoldPcsBinding.protocol NativeGoldBlockCode.description.row
        ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed) world).run
      have silent := NativeGoldPcsBinding.output_free NativeGoldBlockCode.description.row
        ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed world key raw offset
      change NativeTranscript.Observation.output key offset raw ∉ binding.2 at silent
      change NativeTranscript.Observation.output key offset raw ∈
        (match binding.1 with
          | none => (NativeGoldPcsPrelude.Outcome.rejected .binding, binding.2)
          | some bound => (.sampling geometry (run (NativeGoldPcsPrelude.sample geometry ctx.fieldFuel bound) world).run.1,
              binding.2 ++ (run (NativeGoldPcsPrelude.sample geometry ctx.fieldFuel bound) world).run.2)).2 at observed
      cases boundAt : binding.1 with
      | none => exact (silent (by simpa only [boundAt] using observed)).elim
      | some bound =>
        simp only [boundAt, List.mem_append, silent, false_or] at observed
        rw [NativeGoldPcsPrelude.sample, NativePrimeRequest.request_eq_collector] at observed
        rcases NativeFieldObservationScope.request_output_key _ _ _ _ _ world key raw offset observed with
          pending | ⟨consumed, receipt⟩
        · obtain ⟨before, encoded, frames⟩ := framed bound boundAt
          rw [pending]
          exact NativeIndexInputView.field_parse_none _ before encoded frames _ (by decide +kernel) _ _
        · rw [receipt]
          exact NativeIndexInputView.receipt_parse_none consumed
    · simp only [valid, Bool.false_eq_true, ite_false, List.not_mem_nil] at observed

theorem single_opening_index_keys {Memory : Type} (ctx : Context) (world : World)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (choose work workers state) current).run.2)
    (framed : ∀ bound, (run (NativeGoldPcsBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed) world).run.1 = some bound →
      NativeTranscriptFraming.Framed (NativePrimeRequest.prepare bound .vector)) :
    IndexKeyBound (NativeGoldPcsProgram.program ctx choose fuel memory) world 1 := by
  let prior := (run (NativeGoldPcsPrelude.protocol NativeGoldBlockCode.description ctx.parameters ctx.transcript
    ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel) world).run
  let keyOf := fun next => NativeTranscript.requestInput
    (NativeIndexRequest.prepare (NativeGoldPcsWire.bindResponses next ctx.opening.test ctx.opening.evaluation)
      (NativeGoldBlockCode.description.row.blocks ctx.parameters.code))
    NativeGoldPcsColumns.label (ctx.parameters.queries.val * 8)
  let keys := match prior.1 with
    | .sampling _ (.finished _ next) => ({keyOf next} : Finset Input)
    | _ => ∅
  refine ⟨keys, ?_, ?_⟩
  · unfold keys
    split <;> simp
  · intro key offset raw parsed present
    have prep := (NativeGoldPcsProgram.output_mem_iff ctx choose fuel memory world quiet key offset raw).mp present
    unfold NativeGoldPcsExecution.Context.prefix at prep
    rw [NativeGoldPcsWorkers.run_protocol, NativeGoldPcsEncoding.run_protocol] at prep
    change NativeTranscript.Observation.output key offset raw ∈
      (run (NativeGoldPcsColumns.protocol NativeGoldBlockCode.description ctx.parameters ctx.transcript
        ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel) world).run.2 at prep
    rcases NativeGoldPcsColumns.output_origin _ _ _ _ _ _ _ _ world key raw offset prep with
      earlier | ⟨geometry, state, next, reached, same⟩
    · rw [single_prelude_not_index ctx world framed key raw offset earlier] at parsed
      cases parsed
    · change prior.1 = .sampling geometry (.finished state next) at reached
      change key = keyOf next at same
      simp [keys, reached, same]

theorem batch_prelude_not_index (ctx : NativeGoldBatchPcsProgram.Context) (world : World)
    (framed : ∀ bound, (run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 = some bound →
      NativeTranscriptFraming.Framed (NativePrimeRequest.prepare bound.parent .vector))
    (key raw : Input) (offset : ℕ)
    (observed : NativeTranscript.Observation.output key offset raw ∈
      (run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters ctx.parent
        ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.2) :
    NativeIndexInputView.parse key = none := by
  rw [NativeGoldBatchPrelude.run_protocol] at observed
  cases shape : NativeBrakedownParameters.build NativeGoldBlockCode.description ctx.parameters with
  | none => simp only [shape, List.not_mem_nil] at observed
  | some geometry =>
    simp only [shape] at observed
    have silent := NativeGoldBatchBinding.output_free NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values world key raw offset
    cases boundAt : (run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
        ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 with
    | none => exact (silent (by simpa only [boundAt] using observed)).elim
    | some bound =>
      simp only [boundAt] at observed
      split at observed
      next valid =>
        have sampled := (List.mem_append.mp observed).resolve_left silent
        rw [NativeGoldBatchPrelude.sample, NativePrimeRequest.request_eq_collector] at sampled
        rcases NativeFieldObservationScope.request_output_key _ _ _ _ _ world key raw offset sampled with
          pending | ⟨consumed, receipt⟩
        · obtain ⟨before, encoded, frames⟩ := framed bound boundAt
          rw [pending]
          exact NativeIndexInputView.field_parse_none _ before encoded frames _ (by decide +kernel) _ _
        · rw [receipt]
          exact NativeIndexInputView.receipt_parse_none consumed
      next => exact (silent observed).elim

theorem batch_opening_index_keys {Memory : Type} (ctx : NativeGoldBatchPcsProgram.Context) (world : World)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (choose work workers state) current).run.2)
    (framed : ∀ bound, (run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 = some bound →
      NativeTranscriptFraming.Framed (NativePrimeRequest.prepare bound.parent .vector)) :
    IndexKeyBound (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world 1 := by
  let prior := (run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters ctx.parent
    ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run
  let keyOf := fun next => NativeTranscript.requestInput
    (NativeIndexRequest.prepare (NativeGoldBatchOpening.bindResponses next ctx.opening)
      (NativeGoldBlockCode.description.row.blocks ctx.parameters.code))
    NativeGoldBatchColumns.label (ctx.parameters.queries.val * 8)
  let keys := match prior.1 with
    | .sampling _ _ (.finished _ next) => ({keyOf next} : Finset Input)
    | _ => ∅
  refine ⟨keys, ?_, ?_⟩
  · unfold keys
    split <;> simp
  · intro key offset raw parsed present
    have prep := (NativeGoldBatchPcsProgram.output_mem_iff ctx choose fuel memory world quiet key offset raw).mp present
    rw [NativeGoldBatchPcsProgram.run_prepareProgram] at prep
    change NativeTranscript.Observation.output key offset raw ∈
      (run (NativeGoldBatchColumns.protocol NativeGoldBlockCode.description ctx.parameters ctx.parent
        ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.2 at prep
    rcases NativeGoldBatchColumns.output_origin _ _ _ _ _ _ _ _ world key raw offset prep with
      earlier | ⟨geometry, binding, state, next, reached, same⟩
    · rw [batch_prelude_not_index ctx world framed key raw offset earlier] at parsed
      cases parsed
    · change prior.1 = .sampling geometry binding (.finished state next) at reached
      change key = keyOf next at same
      simp [keys, reached, same]

/-- The literal column key contains the original context digest, root
digest, and 80-byte field receipt in three separate frames. -/
theorem key_length (input : Input) (decoded : SingleOpeningChallengeLink.View)
    (parsed : SingleOpeningChallengeLink.parse input = some decoded) :
    256 ≤ input.length := by
  let profile : Digest := fun _ => 0
  obtain ⟨column, receipt, field, frames, _⟩ := SingleOpeningChallengeLink.parse_sound input decoded parsed profile
  have bytes := (SingleOpeningColumnInputView.parse_sound input decoded.column column profile).1
  have index : NativePrequeryIndexLaw.requestInput (decoded.column.index.request profile).transcript
      decoded.column.index.label decoded.column.index.domain decoded.column.index.count =
        TranscriptFrame.encodeMany decoded.column.index.frames := by
    rw [NativeIndexInputView.View.frames, SingleOpeningExposure.encodeMany_append]
    simp only [NativePrequeryIndexLaw.requestInput, NativeIndexInputView.View.request, NativeIndexRequest.prepare,
      NativeTranscript.appendBytes, NativeTranscript.absorb, TranscriptFrame.encodeMany, List.append_nil, List.append_assoc]
  have frameBytes := (SingleOpeningFieldInputView.phase_input decoded.field profile).symm.trans field
  rw [← bytes, index, NativeIndexInputView.View.frames, frames,
    SingleOpeningExposure.encodeMany_append, SingleOpeningExposure.encodeMany_append, ← frameBytes,
    SingleOpeningFieldInputView.View.frames, SingleOpeningExposure.encodeMany_append]
  simp only [TranscriptFrame.encodeMany, List.length_append, TranscriptFrame.encode_length, List.length_nil]
  simp only [SingleOpeningFieldInputView.contextFrame, SingleOpeningExposure.contextFrame,
    SingleOpeningFieldInputView.openingFrame, SingleOpeningExposure.openingFrame, SingleOpeningChallengeLink.receiptFrame,
    NativeGoldPcsWire.opening_encode, List.length_ofFn, List.length_append, receipt]
  omega

theorem score_le_selected_bytes {A : Type} (ctx : Context) (limit : ℕ)
    (coefficient : ENNReal) (calibrated : rate limit ≤ (256 : ENNReal) * coefficient)
    (packet : Packet (Program A) A) :
    score ctx limit packet ≤ (ScalarEquationWork.selectedBytes OracleProgramMachine.step packet : ENNReal) * coefficient := by
  cases chosen : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet with
  | none => simp only [score, chosen, Option.elim_none, zero_le]
  | some decoded =>
    obtain ⟨input, first, parsed, _, _, _, _, _⟩ :=
      SingleOpeningProfileColumnExposure.selected_link ctx OracleProgramMachine.step packet decoded chosen
    simp only [score, chosen, Option.elim_some, ScalarEquationWork.selectedBytes, first]
    exact calibrated.trans (mul_le_mul' (by exact_mod_cast key_length input decoded parsed) le_rfl)

theorem byte_lifetime {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (limit : ℕ)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (coefficient : ENNReal) (calibrated : rate limit ≤ (256 : ENNReal) * coefficient) :
    law {world | Failure dummy ctx primitive program world limit} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * coefficient ∂law := by
  apply (NativeFinalNoNearbyColumns.lifetime_score program dummy ctx primitive limit size quota).trans
  apply lintegral_mono
  intro world
  have charge := ENNReal.tsum_le_tsum (fun position =>
    score_le_selected_bytes ctx limit coefficient calibrated (runPrefix position program world).run)
  rw [ENNReal.tsum_mul_right, ← ScalarEquationWork.totalBytes] at charge
  exact charge.trans (mul_le_mul' (ScalarLogWork.program_bytes program world) le_rfl)

/-- Charge a confined first draw at its actual request-length threshold.
The length gate is determined before the draw, so it can be imposed on the
same prefix fiber as the confined-column test. -/
theorem byte_lifetime_of_min_request_length {A : Type} (program : Program A)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (limit minBytes : ℕ)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (coefficient : ENNReal) (calibrated : rate limit ≤ (minBytes : ENNReal) * coefficient) :
    law {world | ∃ position,
      let packet := (runPrefix position program world).run
      minBytes ≤ ScalarEquationWork.selectedBytes OracleProgramMachine.step packet ∧
        NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step packet world} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * coefficient ∂law := by
  let bytes := ScalarEquationWork.selectedBytes (OracleProgramMachine.step (A := A))
  let trace := fun position world => (runPrefix position program world).run
  let tested := fun position other =>
    NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step (trace position other) other
  let sliced := fun position => {world | minBytes ≤ bytes (trace position world) ∧ tested position world}
  let charge := fun packet => if minBytes ≤ bytes packet then score ctx limit packet else 0
  have conditional (position : ℕ) (world : World) :
      (law[|{other | trace position other = trace position world}]) (sliced position) ≤ charge (trace position world) := by
    by_cases long : minBytes ≤ bytes (trace position world)
    · rw [show charge (trace position world) = score ctx limit (trace position world) from ite_eq_left long]
      exact (measure_mono (fun _ member => member.2)).trans
        (NativeFinalNoNearbyColumns.conditional_score program dummy ctx primitive limit size quota position world)
    · rw [show charge (trace position world) = 0 from ite_eq_right long]
      have empty : (law[|{other | trace position other = trace position world}]) (sliced position) =
          (law[|{other | trace position other = trace position world}]) ∅ := by
        apply NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position program) world
        intro other same
        change (minBytes ≤ bytes (trace position other) ∧ tested position other) ↔ False
        refine ⟨?_, False.elim⟩
        intro passed
        apply long
        have packetEq : trace position other = trace position world := same
        rw [← packetEq]
        exact passed.1
      rw [empty, measure_empty]
  have union : {world | ∃ position, minBytes ≤ bytes (trace position world) ∧ tested position world} =
      ⋃ position, sliced position := by
    ext world
    simp only [sliced, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [union]
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum (fun position => OracleFiberOuterBound.score_bound
    (OracleProgram.prefix_replay position program) _ charge (conditional position))).trans
  rw [← lintegral_tsum (fun position =>
    (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) charge).aemeasurable)]
  apply lintegral_mono
  intro world
  have paid (packet : Packet (Program A) A) : charge packet ≤ (bytes packet : ENNReal) * coefficient := by
    by_cases long : minBytes ≤ bytes packet
    · rw [show charge packet = score ctx limit packet from ite_eq_left long]
      apply le_trans _ (calibrated.trans (mul_le_mul' (by exact_mod_cast long) le_rfl))
      cases picked : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet <;>
        simp only [score, picked, Option.elim_none, Option.elim_some, zero_le, le_rfl]
    · rw [show charge packet = 0 from ite_eq_right long]
      exact zero_le
  have sum := ENNReal.tsum_le_tsum (fun position => paid (trace position world))
  rw [ENNReal.tsum_mul_right, ← ScalarEquationWork.totalBytes] at sum
  exact sum.trans (mul_le_mul' (ScalarLogWork.program_bytes program world) le_rfl)

theorem joint_quote_byte_lifetime_of_rate {A : Type} (program : Program A) (ancestor : Input → Option Input)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (minimum limit : ℕ) (coefficient : ENNReal)
    (calibrated : rate limit * ((1 : ENNReal) / 256^minimum) ≤ 1024 * coefficient) :
    law {world | ∃ position, NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
      (runPrefix position program world).run world minimum limit} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * coefficient ∂law := by
  let loss := rate limit * ((1 : ENNReal) / 256^minimum)
  let charge := fun (packet : Packet (Program A) A) =>
    (NativeFinalBackwardQuote.selectPartialQuote ancestor packet minimum).elim 0 (fun _ => loss)
  have atUnseen (unseen : ℕ) (enough : minimum ≤ unseen) :
      rate limit * ((1 : ENNReal) / 256^unseen) ≤ loss :=
    mul_le_mul' le_rfl (ENNReal.div_le_div_left (pow_le_pow_right' (by norm_num) enough) 1)
  have charge_le (packet : Packet (Program A) A) : charge packet ≤
      (ScalarEquationWork.selectedBytes OracleProgramMachine.step packet : ENNReal) * coefficient := by
    cases picked : NativeFinalBackwardQuote.selectPartialQuote ancestor packet minimum with
    | none => simp [charge, picked]
    | some result =>
      obtain ⟨earlier, target⟩ := result
      obtain ⟨later, first, bound⟩ := NativeFinalBackwardQuote.selectPartialQuote_key_length ancestor packet minimum earlier target picked
      simp only [charge, picked, Option.elim_some, ScalarEquationWork.selectedBytes, first]
      exact calibrated.trans (mul_le_mul' (by exact_mod_cast bound) le_rfl)
  rw [show {world | ∃ position, NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
      (runPrefix position program world).run world minimum limit} =
      ⋃ position, {world | NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
        (runPrefix position program world).run world minimum limit} by ext world; simp]
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum fun position => OracleFiberOuterBound.score_bound
    (OracleProgram.prefix_replay position program) _ charge
    (NativeFinalNoNearbyColumns.joint_quote_conditional_limit program ancestor dummy ctx primitive size quota
      minimum limit loss atUnseen position)).trans
  rw [← lintegral_tsum (fun position =>
    (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) charge).aemeasurable)]
  apply lintegral_mono
  intro world
  have charged := ENNReal.tsum_le_tsum (fun position => charge_le (runPrefix position program world).run)
  rw [ENNReal.tsum_mul_right, ← ScalarEquationWork.totalBytes] at charged
  exact charged.trans (mul_le_mul' (ScalarLogWork.program_bytes program world) le_rfl)

theorem joint_quote_byte_lifetime {A : Type} (program : Program A) (ancestor : Input → Option Input)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128) :
    law {world | ∃ position, NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
      (runPrefix position program world).run world 8} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * ((1 : ENNReal)/2^134) ∂law := by
  apply joint_quote_byte_lifetime_of_rate program ancestor dummy ctx primitive size quota 8 23
  refine (NativeFinalNoNearbyColumns.quoted_opening_eight_rate 8 le_rfl).trans_eq ?_
  have numeric : (1 : NNReal)/2^124 = 1024 * (1/2^134) := by
    rw [← NNReal.coe_inj]
    norm_num
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_one,
    ENNReal.coe_div (by positivity : (2 : NNReal)^124 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^134 ≠ 0)] using congrArg ENNReal.ofNNReal numeric

theorem conflicting_byte_rate : rate 19 ≤ (256 : ENNReal) * (1 / 2^104) := by
  have rational : ((19 : NNReal)/32)^128 ≤ 256 * (1/2^104) := by
    rw [← NNReal.coe_le_coe]
    norm_num
  simpa only [rate, Nat.cast_ofNat, ENNReal.coe_mul, ENNReal.coe_pow,
    ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^104 ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat]
    using ENNReal.coe_le_coe.mpr rational

theorem sixteen_byte_rate : rate 16 ≤ (256 : ENNReal) * (1 / 2^136) := by
  have rational : ((16 : NNReal)/32)^128 ≤ 256 * (1/2^136) := by
    rw [← NNReal.coe_le_coe]
    norm_num
  simpa only [rate, Nat.cast_ofNat, ENNReal.coe_mul, ENNReal.coe_pow,
    ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^136 ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat]
    using ENNReal.coe_le_coe.mpr rational

theorem private_prefix_work (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input) (tape : PrivateCoinReplay.Tape)
    (fuel : ℕ) (state : PrivateCoinByteMachine.State) (limit bits : ℕ)
    (calibrated : rate limit ≤ (256 : ENNReal) * (1 / 2^bits)) :
    let program := PrivateCoinByteMachine.take code publicData tape fuel state
    law {world | Failure dummy ctx primitive program world limit} ≤
      ∫⁻ world, ((run program world).run.1.work : ENNReal) * ((1 : ENNReal)/2^bits) ∂law := by
  dsimp only
  apply (byte_lifetime _ dummy ctx primitive limit size quota _ calibrated).trans
  apply lintegral_mono
  intro world
  exact mul_le_mul' (Nat.cast_le.mpr (ByteScalarLogWork.private_prefix_bytes code publicData tape fuel state world)) le_rfl

/-- Appending a continuation preserves the literal selected column key,
its first-read ordinal, and the entire prefix that determines its test. -/
theorem event_bind_with_request_length {A B : Type} (program : Program A) (next : A → Program B) (world : World)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (limit position : ℕ)
    (tested : NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step
      (runPrefix position program world).run world) :
    let later := (runPrefix position (OracleProgram.bind program next) world).run
    NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step later world ∧
      ScalarEquationWork.selectedBytes OracleProgramMachine.step later =
        ScalarEquationWork.selectedBytes OracleProgramMachine.step (runPrefix position program world).run := by
  intro later
  let packet := (runPrefix position program world).run
  change NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step packet world at tested
  cases chosen : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet with
  | none => simp only [NativeFinalNoNearbyColumns.event, chosen] at tested
  | some view =>
    obtain ⟨input, selected, _, _, _, _, _, _⟩ :=
      SingleOpeningProfileColumnExposure.selected_link ctx OracleProgramMachine.step packet view chosen
    obtain ⟨original, originalAt⟩ := ProgramStreamReadCoverage.first program world position input selected
    have after : CausalStreamExposure.firstRead OracleProgramMachine.step
        (runPrefix position (OracleProgram.bind program next) world).run = some input := by
      rw [← originalAt]
      exact (ProgramContinuationPrefix.first original next).selected
    have history : (runPrefix position (OracleProgram.bind program next) world).run.2 = packet.2 := by
      change _ = (runPrefix position program world).run.2
      rw [← originalAt]
      exact congrArg Prod.snd (ProgramContinuationPrefix.active_bind program next original.position world _ original.active)
    have selectedAfter : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step
        (runPrefix position (OracleProgram.bind program next) world).run = some view := by
      calc
        _ = SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet := by
          unfold SingleOpeningProfileColumnExposure.select
          rw [after, selected]
        _ = _ := chosen
    refine ⟨?_, ?_⟩
    · change NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step
        (runPrefix position (OracleProgram.bind program next) world).run world
      simp only [NativeFinalNoNearbyColumns.event, selectedAfter, history]
      simpa only [NativeFinalNoNearbyColumns.event, chosen] using tested
    · change ScalarEquationWork.selectedBytes OracleProgramMachine.step later =
        ScalarEquationWork.selectedBytes OracleProgramMachine.step packet
      simp only [later, ScalarEquationWork.selectedBytes, after, selected]

theorem failure_bind {A B : Type} (program : Program A) (next : A → Program B) (world : World)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (limit : ℕ) (occurred : Failure dummy ctx primitive program world limit) :
    Failure dummy ctx primitive (OracleProgram.bind program next) world limit := by
  obtain ⟨position, tested⟩ := occurred
  exact ⟨position, (event_bind_with_request_length program next world dummy ctx primitive limit position tested).1⟩

theorem first_read_before_handoff {A B : Type} (program : Program A) (next : A → Program B)
    (world : World) (position : ℕ) (input : Input) (before : position < (run program world).run.2.length)
    (selected : CausalStreamExposure.firstRead OracleProgramMachine.step
      (runPrefix position (OracleProgram.bind program next) world).run = some input) :
    CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run = some input ∧
    (runPrefix position program world).run.2 = (runPrefix position (OracleProgram.bind program next) world).run.2 := by
  obtain ⟨continued, continuedAt⟩ :=
    ProgramStreamReadCoverage.first (OracleProgram.bind program next) world position input selected
  let raw := InputIndexedOracle.bytes world input continued.offset continued.count
  have outputAt : (run program world).run.2[position]? =
      some (NativeTranscript.Observation.output input continued.offset raw) := by
    have actual := continued.outputAt
    rw [continuedAt, OracleProgram.run_bind, ObservationReplay.run_bind, List.getElem?_append_left before] at actual
    exact actual
  have positive : raw ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [InputIndexedOracle.bytes_length]
    exact continued.positive
  obtain ⟨original⟩ := ProgramFirstStreamRead.of_output program world input continued.offset raw positive
    (List.mem_of_getElem? outputAt)
  have same := (ProgramContinuationPrefix.first original next).position_unique continued
  have positionEq : original.position = position := same.trans continuedAt
  have initial : CausalStreamExposure.firstRead OracleProgramMachine.step
      (runPrefix position program world).run = some input := by
    rw [← positionEq]
    exact original.selected
  refine ⟨initial, ?_⟩
  rw [← positionEq]
  exact (congrArg Prod.snd (ProgramContinuationPrefix.active_bind program next original.position world _ original.active)).symm

private theorem joint_quote_packet_congr {A B : Type} (ancestor : Input → Option Input)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (left : Packet (Program A) A) (right : Packet (Program B) B) (world : World) (minimum : ℕ) {limit : ℕ}
    (first : CausalStreamExposure.firstRead OracleProgramMachine.step left =
      CausalStreamExposure.firstRead OracleProgramMachine.step right)
    (log : left.2 = right.2) :
    NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive left world minimum limit ↔
      NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive right world minimum limit := by
  have selected : NativeFinalBackwardQuote.selectPartialQuote ancestor left minimum =
      NativeFinalBackwardQuote.selectPartialQuote ancestor right minimum := by
    unfold NativeFinalBackwardQuote.selectPartialQuote
    rw [first, log]
  have profile : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step left =
      SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step right := by
    unfold SingleOpeningProfileColumnExposure.select
    rw [first]
  have tested : NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step left world =
      NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step right world := by
    unfold NativeFinalNoNearbyColumns.event
    rw [profile, log]
  simp only [NativeFinalNoNearbyColumns.JointQuoteEvent, selected, first, tested]

theorem joint_quote_before_handoff {A B : Type} (program : Program A) (next : A → Program B)
    (world : World) (ancestor : Input → Option Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (minimum position : ℕ) {limit : ℕ}
    (before : position < (run program world).run.2.length)
    (tested : NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
      (runPrefix position (OracleProgram.bind program next) world).run world minimum limit) :
    NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive (runPrefix position program world).run world minimum limit := by
  let packet := (runPrefix position (OracleProgram.bind program next) world).run
  change NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive packet world minimum limit at tested
  cases picked : NativeFinalBackwardQuote.selectPartialQuote ancestor packet minimum with
  | none => simp only [NativeFinalNoNearbyColumns.JointQuoteEvent, picked] at tested
  | some result =>
    obtain ⟨earlier, target⟩ := result
    obtain ⟨input, selected, _⟩ := NativeFinalBackwardQuote.selectPartialQuote_key_length ancestor packet minimum earlier target picked
    obtain ⟨first, log⟩ := first_read_before_handoff program next world position input before selected
    exact (joint_quote_packet_congr ancestor dummy ctx primitive _ packet world minimum
      (first.trans selected.symm) log).mpr tested

theorem joint_quote_bind {A B : Type} (program : Program A) (next : A → Program B)
    (world : World) (ancestor : Input → Option Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (minimum position : ℕ) {limit : ℕ}
    (tested : NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
      (runPrefix position program world).run world minimum limit) :
    NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
      (runPrefix position (OracleProgram.bind program next) world).run world minimum limit := by
  let packet := (runPrefix position program world).run
  change NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive packet world minimum limit at tested
  cases picked : NativeFinalBackwardQuote.selectPartialQuote ancestor packet minimum with
  | none => simp only [NativeFinalNoNearbyColumns.JointQuoteEvent, picked] at tested
  | some result =>
    obtain ⟨earlier, target⟩ := result
    obtain ⟨input, selected, _⟩ := NativeFinalBackwardQuote.selectPartialQuote_key_length ancestor packet minimum earlier target picked
    obtain ⟨read, atPosition⟩ := ProgramStreamReadCoverage.first program world position input selected
    have first : CausalStreamExposure.firstRead OracleProgramMachine.step
        (runPrefix position (OracleProgram.bind program next) world).run = some input := by
      rw [← atPosition]
      exact (ProgramContinuationPrefix.first read next).selected
    have log : (runPrefix position (OracleProgram.bind program next) world).run.2 = packet.2 := by
      change _ = (runPrefix position program world).run.2
      rw [← atPosition]
      exact congrArg Prod.snd (ProgramContinuationPrefix.active_bind program next read.position world _ read.active)
    exact (joint_quote_packet_congr ancestor dummy ctx primitive _ packet world minimum
      (first.trans selected.symm) log).mpr tested

/-- A charged first read of the continued execution belongs to the
prelude whenever its observation ordinal precedes the handoff. -/
theorem event_before_handoff {A B : Type} (program : Program A) (next : A → Program B)
    (world : World) (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (limit position : ℕ) (before : position < (run program world).run.2.length)
    (tested : NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step
      (runPrefix position (OracleProgram.bind program next) world).run world) :
    NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step
      (runPrefix position program world).run world := by
  let packet := (runPrefix position (OracleProgram.bind program next) world).run
  change NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step packet world at tested
  cases chosen : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet with
  | none => simp only [NativeFinalNoNearbyColumns.event, chosen] at tested
  | some view =>
    obtain ⟨input, selected, _, _, _, _, _, _⟩ :=
      SingleOpeningProfileColumnExposure.selected_link ctx OracleProgramMachine.step packet view chosen
    obtain ⟨initial, history⟩ := first_read_before_handoff program next world position input before selected
    have chosenBefore : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step
        (runPrefix position program world).run = some view := by
      calc
        _ = SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet := by
          unfold SingleOpeningProfileColumnExposure.select
          rw [initial, selected]
        _ = _ := chosen
    simp only [NativeFinalNoNearbyColumns.event, chosenBefore, history]
    simpa only [NativeFinalNoNearbyColumns.event, chosen] using tested

/-- A marked draw made before handoff charges the same literal key in the
attacker prefix as it does in the combined run. -/
theorem request_length_before_handoff {A B : Type} (program : Program A) (next : A → Program B)
    (world : World) (position : ℕ) (key : Input) (before : position < (run program world).run.2.length)
    (selected : CausalStreamExposure.firstRead OracleProgramMachine.step
      (runPrefix position (OracleProgram.bind program next) world).run = some key) :
    ScalarEquationWork.selectedBytes OracleProgramMachine.step (runPrefix position program world).run = key.length := by
  have read := (first_read_before_handoff program next world position key before selected).1
  simp only [ScalarEquationWork.selectedBytes, read]

private theorem handoff_log_prefix {A B : Type} (program : Program A) (next : A → Program B)
    (world : World) (position : ℕ) (after : (run program world).run.2.length ≤ position) :
    (run program world).run.2.IsPrefix (runPrefix position (OracleProgram.bind program next) world).run.2 := by
  induction program generalizing position with
  | pure value => exact ⟨_, rfl⟩
  | start input rest ih =>
    cases position with
    | zero =>
      simp only [run, ObservationReplay.run_bind, ObservationReplay.start, WriterT.run_mk,
        List.singleton_append, List.length_cons] at after
      omega
    | succ position =>
      simp only [run, OracleProgram.bind, runPrefix, ObservationReplay.run_bind, ObservationReplay.start,
        WriterT.run_mk, List.singleton_append, List.length_cons] at after ⊢
      obtain ⟨tail, whole⟩ := ih position (by omega)
      exact ⟨tail, by simpa only [List.cons_append] using congrArg (List.cons _) whole⟩
  | read input offset count rest ih =>
    cases position with
    | zero =>
      simp only [run, ObservationReplay.run_bind, ObservationReplay.read, WriterT.run_mk,
        List.singleton_append, List.length_cons] at after
      omega
    | succ position =>
      simp only [run, OracleProgram.bind, runPrefix, ObservationReplay.run_bind, ObservationReplay.read,
        WriterT.run_mk, List.singleton_append, List.length_cons] at after ⊢
      obtain ⟨tail, whole⟩ := ih (InputIndexedOracle.bytes world input offset count) position (by omega)
      exact ⟨tail, by simpa only [List.cons_append] using congrArg (List.cons _) whole⟩
  | hash input rest ih =>
    cases position with
    | zero =>
      simp only [run, ObservationReplay.run_bind, ObservationReplay.hash, WriterT.run_mk,
        List.singleton_append, List.length_cons] at after
      omega
    | succ position =>
      simp only [run, OracleProgram.bind, runPrefix, ObservationReplay.run_bind, ObservationReplay.hash,
        WriterT.run_mk, List.singleton_append, List.length_cons] at after ⊢
      obtain ⟨tail, whole⟩ := ih (InputIndexedOracle.sha512 world input) position (by omega)
      exact ⟨tail, by simpa only [List.cons_append] using congrArg (List.cons _) whole⟩

section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- A completed opening retained by the prelude can be replayed at any
later selecting ordinal in the continued execution. -/
theorem accepted_confinement_after_handoff {A B Memory : Type} (program : Program A) (next : A → Program B)
    (world : World) (dummy : Digest) (ctx : Context) (key : Input)
    (cut : NativeFinalPairedAvailability.AtCut (OracleProgram.bind program next) dummy world ctx key)
    (evidence : NativeFinalPairedAvailability.AcceptedReceipt (Memory := Memory)
      (OracleProgram.bind program next) world ctx key)
    (limit position : ℕ)
    (small : (NativeFinalNoNearbyColumns.nativeHits dummy ctx evidence.origin.primitive
      cut.decoded cut.source evidence.receipt.state).card ≤ limit)
    (retained : (run (NativeGoldPcsProgram.program ctx evidence.choose evidence.fuel evidence.memory) world).run.2.Sublist
      (run program world).run.2)
    (after : (run program world).run.2.length ≤ position)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy (run (OracleProgram.bind program next) world).run.2)) :
    NativeFinalNoNearbyColumns.CoveredConfinement dummy ctx evidence.origin.primitive limit
      (runPrefix cut.read.position (OracleProgram.bind program next) world).run
      (runPrefix position (OracleProgram.bind program next) world).run.2 world := by
  exact NativeFinalNoNearbyColumns.accepted_matching_covered_of_log cut evidence limit small _
    (retained.trans (handoff_log_prefix program next world position after).sublist) safe

end

theorem handoff_fiber {A B : Type} (program : Program A) (next : A → Program B)
    (world other : World) (position : ℕ)
    (same : (runPrefix position (OracleProgram.bind program next) other).run =
      (runPrefix position (OracleProgram.bind program next) world).run)
    (after : (run program world).run.2.length ≤ position) :
    (run program other).run = (run program world).run := by
  obtain ⟨tail, whole⟩ := handoff_log_prefix program next world position after
  have truthful := (OracleProgram.prefix_replay position (OracleProgram.bind program next)).truthful other
  rw [same, ← whole] at truthful
  exact (OracleProgram.run_replay program).replay world other
    ((ObservationReplay.agrees_append other (run program world).run.2 tail).mp truthful).1

theorem fresh_after_handoff {A B : Type} (program : Program A) (next : A → Program B)
    (world : World) (input : Input)
    (first : ProgramFirstStreamRead.First (OracleProgram.bind program next) world input)
    (after : (run program world).run.2.length ≤ first.position) :
    CausalStreamExposure.seen (run program world).run.2 input = false := by
  obtain ⟨tail, whole⟩ := ProgramContinuationPrefix.log_prefix program next world
  have fresh := first.fresh
  rw [first.history, ← whole, List.take_append] at fresh
  simp only [List.take_of_length_le after, CausalStreamExposure.seen, List.any_append,
    Bool.or_eq_false_iff] at fresh
  exact fresh.1

theorem failure_handoff {A B : Type} (program : Program A) (next : A → Program B) (world : World)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (limit : ℕ) :
    Failure dummy ctx primitive (OracleProgram.bind program next) world limit ↔
      Failure dummy ctx primitive program world limit ∨
      ∃ position input, (run program world).run.2.length ≤ position ∧
        CausalStreamExposure.firstRead OracleProgramMachine.step
          (runPrefix position (OracleProgram.bind program next) world).run = some input ∧
        CausalStreamExposure.seen (run program world).run.2 input = false ∧
        NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step
          (runPrefix position (OracleProgram.bind program next) world).run world := by
  constructor
  · rintro ⟨position, tested⟩
    by_cases before : position < (run program world).run.2.length
    · exact Or.inl ⟨position, event_before_handoff program next world dummy ctx primitive limit position before tested⟩
    · let packet := (runPrefix position (OracleProgram.bind program next) world).run
      change NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step packet world at tested
      cases chosen : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet with
      | none => simp only [NativeFinalNoNearbyColumns.event, chosen] at tested
      | some view =>
        obtain ⟨input, selected, _, _, _, _, _, _⟩ :=
          SingleOpeningProfileColumnExposure.selected_link ctx OracleProgramMachine.step packet view chosen
        obtain ⟨first, firstAt⟩ :=
          ProgramStreamReadCoverage.first (OracleProgram.bind program next) world position input selected
        have after := Nat.le_of_not_gt before
        exact Or.inr ⟨position, input, after, selected,
          fresh_after_handoff program next world input first (firstAt.symm ▸ after), tested⟩
  · rintro (old | ⟨position, _, _, _, _, tested⟩)
    · exact failure_bind program next world dummy ctx primitive limit old
    · exact ⟨position, tested⟩

private theorem verifier_event_lifetime {A B : Type} (program : Program A) (next : A → Program B)
    (tested : ℕ → World → Prop) (score : Packet (Program B) B → ENNReal)
    (conditional : ∀ position world,
      (law[|{other | (runPrefix position (OracleProgram.bind program next) other).run =
          (runPrefix position (OracleProgram.bind program next) world).run}])
        {other | tested position other} ≤
          score (runPrefix position (OracleProgram.bind program next) world).run) :
    law {world | ∃ position, (run program world).run.2.length ≤ position ∧ tested position world} ≤
      ∫⁻ world, ∑' position, if (run program world).run.2.length ≤ position then
        score (runPrefix position (OracleProgram.bind program next) world).run else 0 ∂law := by
  classical
  let combined := OracleProgram.bind program next
  let trace := fun position world => (runPrefix position combined world).run
  let eligible := fun position world => (run program world).run.2.length ≤ position
  let sliced := fun position => {world | eligible position world ∧ tested position world}
  let charge := fun position (packet : Packet (Program B) B) =>
    if ∃ world, trace position world = packet ∧ eligible position world then score packet else 0
  have eligible_congr (position : ℕ) (world other : World)
      (same : trace position other = trace position world) :
      eligible position other ↔ eligible position world := by
    constructor
    · intro after
      have equal := handoff_fiber program next other world position same.symm after
      simpa only [eligible, equal] using after
    · intro after
      have equal := handoff_fiber program next world other position same after
      simpa only [eligible, equal] using after
  have charge_eq (position : ℕ) (world : World) :
      charge position (trace position world) =
        if eligible position world then score (trace position world) else 0 := by
    have equivalent : (∃ other, trace position other = trace position world ∧ eligible position other) ↔
        eligible position world :=
      ⟨fun ⟨other, same, after⟩ => (eligible_congr position world other same).mp after,
        fun after => ⟨world, rfl, after⟩⟩
    simp only [charge, equivalent]
  have localBound (position : ℕ) (world : World) :
      (law[|{other | trace position other = trace position world}]) (sliced position) ≤
        charge position (trace position world) := by
    rw [charge_eq]
    rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position combined) world
      (fun other => eligible position other ∧ tested position other)
      (fun other => eligible position world ∧ tested position other)
      (fun other same => and_congr_left' (eligible_congr position world other same))]
    by_cases after : eligible position world
    · simp only [after, true_and, ite_true]
      exact conditional position world
    · simp only [after, false_and, ite_false, Set.ofPred_false, measure_empty, le_refl]
  change law {world | ∃ position, eligible position world ∧ tested position world} ≤ _
  rw [show {world | ∃ position, eligible position world ∧ tested position world} =
      ⋃ position, sliced position by ext world; simp [sliced]]
  calc
    _ ≤ ∑' position, law (sliced position) := measure_iUnion_le _
    _ ≤ ∑' position, ∫⁻ world, charge position (trace position world) ∂law :=
      ENNReal.tsum_le_tsum fun position => OracleFiberOuterBound.score_bound
        (OracleProgram.prefix_replay position combined) _ _ (localBound position)
    _ = ∫⁻ world, ∑' position, charge position (trace position world) ∂law :=
      (lintegral_tsum (fun position => (OracleExecutionLaw.score_measurable
        (OracleProgram.prefix_replay position combined) (charge position)).aemeasurable)).symm
    _ = _ := by simp only [charge_eq, eligible, trace, combined]

theorem verifier_first_lifetime {A B : Type} (program : Program A) (next : A → Program B)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (limit : ℕ) (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (quota : ctx.parameters.queries.val = 128) :
    law {world | ∃ position, (run program world).run.2.length ≤ position ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step
        (runPrefix position (OracleProgram.bind program next) world).run world} ≤
      ∫⁻ world, ∑' position, if (run program world).run.2.length ≤ position then
        score ctx limit (runPrefix position (OracleProgram.bind program next) world).run else 0 ∂law :=
  verifier_event_lifetime program next _ _ (fun position =>
    NativeFinalNoNearbyColumns.conditional_score (OracleProgram.bind program next) dummy ctx primitive limit size quota position)

noncomputable def jointQuoteScore {B : Type} (ancestor : Input → Option Input)
    (ctx : Context) (packet : Packet (Program B) B) (minimum : ℕ) (loss : ENNReal) : ENNReal :=
  if (SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet).isSome then
    (NativeFinalBackwardQuote.selectPartialQuote ancestor packet minimum).elim 0 (fun _ => loss)
  else 0

theorem verifier_joint_quote_lifetime_limit {A B : Type} (program : Program A) (next : A → Program B)
    (ancestor : Input → Option Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (quota : ctx.parameters.queries.val = 128) (minimum limit : ℕ) (loss : ENNReal)
    (calibrated : ∀ unseen, minimum ≤ unseen → rate limit * ((1 : ENNReal) / 256^unseen) ≤ loss) :
    law {world | ∃ position, (run program world).run.2.length ≤ position ∧
      NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
        (runPrefix position (OracleProgram.bind program next) world).run world minimum limit} ≤
      ∫⁻ world, ∑' position, if (run program world).run.2.length ≤ position then
        jointQuoteScore ancestor ctx (runPrefix position (OracleProgram.bind program next) world).run
          minimum loss else 0 ∂law := by
  refine verifier_event_lifetime program next
    (fun position world => NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
      (runPrefix position (OracleProgram.bind program next) world).run world minimum limit)
    (fun packet => jointQuoteScore ancestor ctx packet minimum loss) ?_
  intro position world
  let combined := OracleProgram.bind program next
  let packet := (runPrefix position combined world).run
  cases selected : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet with
  | some profile =>
    change _ ≤ jointQuoteScore ancestor ctx packet minimum loss
    simpa [jointQuoteScore, selected] using
      NativeFinalNoNearbyColumns.joint_quote_conditional_limit combined ancestor dummy ctx primitive
        size quota minimum limit loss calibrated position world
  | none =>
    rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position combined) world
      (fun other => NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
        (runPrefix position combined other).run other minimum limit)
      (fun other => NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive packet other minimum limit)
      (by intro other same; rw [same])]
    have empty : {other | NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive packet other minimum limit} = ∅ := by
      ext other
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      unfold NativeFinalNoNearbyColumns.JointQuoteEvent
      split
      · exact id
      · split
        · exact id
        · simp [NativeFinalNoNearbyColumns.event, selected]
    rw [empty, measure_empty]
    exact bot_le

theorem verifier_joint_quote_lifetime {A B : Type} (program : Program A) (next : A → Program B)
    (ancestor : Input → Option Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (quota : ctx.parameters.queries.val = 128) (minimum : ℕ) (loss : ENNReal)
    (calibrated : ∀ unseen, minimum ≤ unseen → rate 23 * ((1 : ENNReal) / 256^unseen) ≤ loss) :
    law {world | ∃ position, (run program world).run.2.length ≤ position ∧
      NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
        (runPrefix position (OracleProgram.bind program next) world).run world minimum} ≤
      ∫⁻ world, ∑' position, if (run program world).run.2.length ≤ position then
        jointQuoteScore ancestor ctx (runPrefix position (OracleProgram.bind program next) world).run
          minimum loss else 0 ∂law :=
  verifier_joint_quote_lifetime_limit program next ancestor dummy ctx primitive size quota minimum 23 loss calibrated

def verifierColumnPositions {A B : Type} (program : Program A) (next : A → Program B)
    (ctx : Context) (world : World) : Finset ℕ :=
  let combined := OracleProgram.bind program next
  (Finset.Ico (run program world).run.2.length (run combined world).run.2.length).filter fun position =>
    (SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step
      (runPrefix position combined world).run).isSome = true

theorem verifierColumnPositions_key {A B : Type} (program : Program A) (next : A → Program B)
    (ctx : Context) (world : World) {position : ℕ}
    (member : position ∈ verifierColumnPositions program next ctx world) :
    ∃ input, CausalStreamExposure.firstRead OracleProgramMachine.step
      (runPrefix position (OracleProgram.bind program next) world).run = some input ∧
      CausalStreamExposure.seen (run program world).run.2 input = false ∧
      ∀ other, CausalStreamExposure.firstRead OracleProgramMachine.step
        (runPrefix other (OracleProgram.bind program next) world).run = some input → other = position := by
  let combined := OracleProgram.bind program next
  let packet := (runPrefix position combined world).run
  obtain ⟨inRange, chosen⟩ := Finset.mem_filter.mp member
  change (SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet).isSome = true at chosen
  obtain ⟨decoded, selected⟩ := Option.isSome_iff_exists.mp chosen
  obtain ⟨input, first, _, _, _, _, _, _⟩ :=
    SingleOpeningProfileColumnExposure.selected_link ctx OracleProgramMachine.step packet decoded selected
  obtain ⟨read, readAt⟩ := ProgramStreamReadCoverage.first combined world position input first
  have after : (run program world).run.2.length ≤ position := (Finset.mem_Ico.mp inRange).1
  refine ⟨input, first, fresh_after_handoff program next world input read (readAt.symm ▸ after), ?_⟩
  intro other same
  obtain ⟨otherRead, otherAt⟩ := ProgramStreamReadCoverage.first combined world other input same
  exact otherAt.symm.trans ((otherRead.position_unique read).trans readAt)

theorem verifierColumnPositions_packet_congr {A B : Type} (program : Program A) (next : A → Program B)
    (ctx : Context) (position : ℕ) (source current : World)
    (same : (runPrefix position (OracleProgram.bind program next) source).run =
      (runPrefix position (OracleProgram.bind program next) current).run)
    (member : position ∈ verifierColumnPositions program next ctx source) :
    position ∈ verifierColumnPositions program next ctx current := by
  obtain ⟨range, chosen⟩ := Finset.mem_filter.mp member
  have after := (Finset.mem_Ico.mp range).1
  have agree := handoff_fiber program next source current position same.symm after
  change (SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step
    (runPrefix position (OracleProgram.bind program next) source).run).isSome = true at chosen
  rw [same] at chosen
  have active : position < (run (OracleProgram.bind program next) current).run.2.length := by
    by_contra! late
    have absent := ProgramObservationClock.request_after_length (OracleProgram.bind program next) current position late
    simp [SingleOpeningProfileColumnExposure.select, CausalStreamExposure.firstRead, absent] at chosen
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by simpa only [agree] using after, active⟩, chosen⟩

theorem verifier_ordered_pair_budget {A B : Type} (program : Program A) (next : A → Program B)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (first left right cap : ℕ) (total : left + right ≤ 39)
    (bounded : ∀ current, (verifierColumnPositions program next ctx current).card ≤ cap) (world : World) :
    let combined := OracleProgram.bind program next
    (law[|{other | (runPrefix first combined other).run = (runPrefix first combined world).run}])
      {other | ∃ position ∈ verifierColumnPositions program next ctx other, first < position ∧
        NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step
          (runPrefix first combined other).run other ∧
        NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step
          (runPrefix position combined other).run other} ≤ (cap : ENNReal) * ((1 : ENNReal)/2^183) := by
  classical
  dsimp only
  let combined := OracleProgram.bind program next
  let trace := fun offset current => (runPrefix (first + offset + 1) combined current).run
  let eligible := fun offset (packet : Packet (Program B) B) =>
    ∃ source, trace offset source = packet ∧ first + offset + 1 ∈ verifierColumnPositions program next ctx source
  have transfer (offset : ℕ) (current : World) (yes : eligible offset (trace offset current)) :
      first + offset + 1 ∈ verifierColumnPositions program next ctx current := by
    obtain ⟨source, same, member⟩ := yes
    exact verifierColumnPositions_packet_congr program next ctx _ source current same member
  have count (current : World) :
      (∑' offset, {other | eligible offset (trace offset other)}.indicator (fun _ => (1 : ENNReal)) current) ≤ cap := by
    let offsets := (verifierColumnPositions program next ctx current).image (fun position => position - (first + 1))
    rw [tsum_eq_sum (s := offsets)]
    · calc
        _ ≤ ∑ _offset ∈ offsets, (1 : ENNReal) := by
          apply Finset.sum_le_sum
          intro offset _
          by_cases yes : current ∈ {other | eligible offset (trace offset other)}
          · rw [Set.indicator_of_mem yes]
          · rw [Set.indicator_of_notMem yes]; exact zero_le
        _ = (offsets.card : ENNReal) := by simp
        _ ≤ _ := by exact_mod_cast Finset.card_image_le.trans (bounded current)
    · intro offset outside
      apply Set.indicator_of_notMem
      intro yes
      apply outside
      exact Finset.mem_image.mpr ⟨first + offset + 1, transfer offset current yes, by omega⟩
  apply (measure_mono ?_).trans
    (NativeFinalNoNearbyColumns.ordered_pair_budget combined dummy ctx primitive size quota
      first left right cap total eligible count world)
  rintro other ⟨position, member, ordered, firstTest, secondTest⟩
  let offset := position - (first + 1)
  have same : first + offset + 1 = position := by dsimp only [offset]; omega
  refine ⟨offset, ⟨other, rfl, ?_⟩, firstTest, ?_⟩
  · rwa [same]
  · rwa [same]

def VerifierPair {A B : Type} (program : Program A) (next : A → Program B)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (left right : ℕ) (world : World) : Prop :=
  let combined := OracleProgram.bind program next
  ∃ first ∈ verifierColumnPositions program next ctx world,
    ∃ later ∈ verifierColumnPositions program next ctx world, first < later ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step
        (runPrefix first combined world).run world ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step
        (runPrefix later combined world).run world

theorem verifier_pair_probability {A B : Type} (program : Program A) (next : A → Program B)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (left right cap : ℕ) (total : left + right ≤ 39)
    (bounded : ∀ current, (verifierColumnPositions program next ctx current).card ≤ cap) :
    law {world | VerifierPair program next dummy ctx primitive left right world} ≤
      (cap : ENNReal)^2 * ((1 : ENNReal)/2^183) := by
  classical
  let combined := OracleProgram.bind program next
  let positions := verifierColumnPositions program next ctx
  let trace := fun position world => (runPrefix position combined world).run
  let tested := fun first world => ∃ later ∈ positions world, first < later ∧
    NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step (trace first world) world ∧
    NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step (trace later world) world
  let sliced := fun first => {world | first ∈ positions world ∧ tested first world}
  let loss : ENNReal := (cap : ENNReal) * ((1 : ENNReal)/2^183)
  let charge := fun first (packet : Packet (Program B) B) =>
    if ∃ source, trace first source = packet ∧ first ∈ positions source then loss else 0
  have charge_eq (first : ℕ) (world : World) :
      charge first (trace first world) = if first ∈ positions world then loss else 0 := by
    have same : (∃ source, trace first source = trace first world ∧ first ∈ positions source) ↔
        first ∈ positions world :=
      ⟨fun ⟨source, matchAt, member⟩ => verifierColumnPositions_packet_congr program next ctx first source world matchAt member,
        fun member => ⟨world, rfl, member⟩⟩
    simp only [charge, same]
  have localBound (first : ℕ) (world : World) :
      (law[|{other | trace first other = trace first world}]) (sliced first) ≤ charge first (trace first world) := by
    rw [charge_eq]
    by_cases member : first ∈ positions world
    · rw [ite_eq_left member]
      exact (measure_mono (fun _ present => present.2)).trans
        (verifier_ordered_pair_budget program next dummy ctx primitive size quota first left right cap total bounded world)
    · simp only [member, ite_false]
      rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay first combined) world
        (fun other => first ∈ positions other ∧ tested first other) (fun _ => False)]
      · simp
      · intro other same
        exact ⟨fun yes => member (verifierColumnPositions_packet_congr program next ctx first other world same yes.1), False.elim⟩
  have work (world : World) : (∑' first, charge first (trace first world)) ≤ (cap : ENNReal) * loss := by
    simp only [charge_eq]
    rw [tsum_eq_sum (s := positions world) (fun first outside => ite_eq_right outside)]
    calc
      _ = ∑ _first ∈ positions world, loss := by
        apply Finset.sum_congr rfl
        intro first member
        exact ite_eq_left member
      _ = ((positions world).card : ENNReal) * loss := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul' (by exact_mod_cast bounded world) le_rfl
  change law {world | ∃ first, first ∈ positions world ∧ tested first world} ≤ _
  rw [show {world | ∃ first, first ∈ positions world ∧ tested first world} = ⋃ first, sliced first by
    ext world; simp [sliced]]
  calc
    _ ≤ ∑' first, law (sliced first) := measure_iUnion_le _
    _ ≤ ∑' first, ∫⁻ world, charge first (trace first world) ∂law :=
      ENNReal.tsum_le_tsum fun first => OracleFiberOuterBound.score_bound
        (OracleProgram.prefix_replay first combined) _ _ (localBound first)
    _ = ∫⁻ world, ∑' first, charge first (trace first world) ∂law :=
      (lintegral_tsum (fun first => (OracleExecutionLaw.score_measurable
        (OracleProgram.prefix_replay first combined) (charge first)).aemeasurable)).symm
    _ ≤ ∫⁻ _, (cap : ENNReal) * loss ∂law := lintegral_mono work
    _ = _ := by simp [loss, pow_two, mul_assoc]

private theorem paired_byte_rate (cap : ℕ) :
    (cap : ENNReal) * ((1 : ENNReal) / 2^183) = (256 : ENNReal) * ((cap : ENNReal) * ((1 : ENNReal) / 2^191)) := by
  have scale : (256 : ENNReal) * (1 / 2^191) = 1 / 2^183 := by
    have rational : (256 : NNReal) * (1 / 2^191) = 1 / 2^183 := by
      rw [← NNReal.coe_inj]
      push_cast
      norm_num
    simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
      ENNReal.coe_div (by positivity : (2 : NNReal)^191 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^183 ≠ 0)]
      using congrArg ENNReal.ofNNReal rational
  rw [← scale]
  ac_rfl

noncomputable def earlierPacket {A : Type} (program : Program A) (before after : ℕ)
    (ordered : before ≤ after) : Packet (Program A) A → Packet (Program A) A :=
  Classical.choose (OraclePrefixTrace.packet_projection program before after ordered)

open scoped Classical in
/-- Admit the first eligible later requests by replaying their selecting
prefixes from the current packet. The current draw is still unread. -/
def rankedContinuation {A : Type} (program : Program A) (first cap : ℕ)
    (eligible : ℕ → Packet (Program A) A → Prop) (offset : ℕ) (packet : Packet (Program A) A) : Prop :=
  eligible offset packet ∧
    ∑ prior : Fin offset, (if eligible prior.val
      (earlierPacket program (first + prior.val + 1) (first + offset + 1) (by have := prior.isLt; omega) packet)
      then 1 else 0 : ℕ) < cap

open scoped Classical in
theorem rankedContinuation_at_prefix {A : Type} (program : Program A) (first cap : ℕ)
    (eligible : ℕ → Packet (Program A) A → Prop) (offset : ℕ) (world : World) :
    rankedContinuation program first cap eligible offset (runPrefix (first + offset + 1) program world).run ↔
      eligible offset (runPrefix (first + offset + 1) program world).run ∧
        ∑ prior ∈ Finset.range offset,
          (if eligible prior (runPrefix (first + prior + 1) program world).run then 1 else 0 : ℕ) < cap := by
  unfold rankedContinuation
  have replay (prior : Fin offset) :
      earlierPacket program (first + prior.val + 1) (first + offset + 1) (by have := prior.isLt; omega)
        (runPrefix (first + offset + 1) program world).run = (runPrefix (first + prior.val + 1) program world).run :=
    Classical.choose_spec (OraclePrefixTrace.packet_projection program (first + prior.val + 1)
      (first + offset + 1) (by have := prior.isLt; omega)) world
  simp only [replay]
  rw [Fin.sum_univ_eq_sum_range
    (fun prior : ℕ => if eligible prior (runPrefix (first + prior + 1) program world).run then (1 : ℕ) else 0) offset]

theorem rankedContinuation_of_offset_lt {A : Type} (program : Program A) (first cap : ℕ)
    (eligible : ℕ → Packet (Program A) A → Prop) (offset : ℕ) (world : World)
    (within : offset < cap) (selected : eligible offset (runPrefix (first + offset + 1) program world).run) :
    rankedContinuation program first cap eligible offset (runPrefix (first + offset + 1) program world).run := by
  classical
  rw [rankedContinuation_at_prefix]
  refine ⟨selected, lt_of_le_of_lt ?_ within⟩
  calc
    _ ≤ ∑ _ ∈ Finset.range offset, (1 : ℕ) := Finset.sum_le_sum fun i _ => by split <;> omega
    _ = offset := by simp

theorem rankedContinuation_budget {A : Type} (program : Program A) (first cap : ℕ)
    (eligible : ℕ → Packet (Program A) A → Prop) (world : World) :
    (∑' offset, {other | rankedContinuation program first cap eligible offset
      (runPrefix (first + offset + 1) program other).run}.indicator
      (fun _ => (1 : ENNReal)) world) ≤ cap := by
  classical
  let qualifies := fun offset => eligible offset (runPrefix (first + offset + 1) program world).run
  let count := fun n => ∑ offset ∈ Finset.range n, (if qualifies offset then 1 else 0 : ℕ)
  have countNext (n : ℕ) : count (n + 1) = count n + (if qualifies n then 1 else 0) :=
    Finset.sum_range_succ _ _
  have partialCount (n : ℕ) :
      (∑ offset ∈ Finset.range n, (if qualifies offset ∧ count offset < cap then 1 else 0 : ℕ)) =
        min (count n) cap := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, countNext]
      by_cases good : qualifies n
      · by_cases remaining : count n < cap
        · simp only [good, remaining, and_self, ite_true]
          omega
        · simp only [good, true_and, ite_eq_right remaining, ite_true, Nat.add_zero]
          omega
      · simp [good]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, rankedContinuation_at_prefix]
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  have bound := (partialCount n).trans_le (min_le_right _ _)
  have castBound : (((∑ offset ∈ Finset.range n,
      (if qualifies offset ∧ count offset < cap then 1 else 0 : ℕ)) : ℕ) : ENNReal) ≤ cap :=
    Nat.cast_le.mpr bound
  simpa only [Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero] using castBound

/-- For two reads in a single attacker program, an execution-wise cap
on eligible continuations of each first read gives a linear byte charge. -/
theorem attacker_pair_product_bytes_with_request_floor {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (left right cap minimum : ℕ) (positive : 0 < minimum)
    (eligible : ℕ → ℕ → Packet (Program A) A → Prop)
    (bounded : ∀ first current, (∑' offset,
      {other | eligible first offset (runPrefix (first + offset + 1) program other).run}.indicator
        (fun _ => (1 : ENNReal)) current) ≤ cap) :
    law {world | ∃ first offset, eligible first offset (runPrefix (first + offset + 1) program world).run ∧
      minimum ≤ ScalarEquationWork.selectedBytes OracleProgramMachine.step (runPrefix first program world).run ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step (runPrefix first program world).run world ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step
        (runPrefix (first + offset + 1) program world).run world} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) *
        ((cap : ENNReal) * (rate left * rate right / minimum)) ∂law := by
  let trace := fun position world => (runPrefix position program world).run
  let tested := fun first world => ∃ offset, eligible first offset (trace (first + offset + 1) world) ∧
    minimum ≤ ScalarEquationWork.selectedBytes OracleProgramMachine.step (trace first world) ∧
    NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step (trace first world) world ∧
    NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step (trace (first + offset + 1) world) world
  let loss : ENNReal := (cap : ENNReal) * (rate left * rate right)
  let coefficient : ENNReal := (cap : ENNReal) * (rate left * rate right / minimum)
  let charge := fun (packet : Packet (Program A) A) =>
    if minimum ≤ ScalarEquationWork.selectedBytes OracleProgramMachine.step packet then loss else 0
  have localBound (first : ℕ) (world : World) :
      (law[|{other | trace first other = trace first world}]) {other | tested first other} ≤ charge (trace first world) := by
    by_cases long : minimum ≤ ScalarEquationWork.selectedBytes OracleProgramMachine.step (trace first world)
    · rw [show charge (trace first world) = loss from ite_eq_left long]
      refine (measure_mono ?_).trans
        (NativeFinalNoNearbyColumns.ordered_pair_product_budget program dummy ctx primitive size quota
          first left right cap (eligible first) (bounded first) world)
      rintro other ⟨offset, chosen, _, leftTest, rightTest⟩
      exact ⟨offset, chosen, leftTest, rightTest⟩
    · rw [show charge (trace first world) = 0 from ite_eq_right long]
      rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay first program) world
        (tested first) (fun _ => False)]
      · simp
      · intro other same
        refine ⟨?_, False.elim⟩
        rintro ⟨_, _, paid, _, _⟩
        change trace first other = trace first world at same
        exact long (same ▸ paid)
  have charge_le (first : ℕ) (world : World) : charge (trace first world) ≤
      (ScalarEquationWork.selectedBytes OracleProgramMachine.step (trace first world) : ENNReal) * coefficient := by
    by_cases long : minimum ≤ ScalarEquationWork.selectedBytes OracleProgramMachine.step (trace first world)
    · rw [show charge (trace first world) = loss from ite_eq_left long]
      have nonzero : (minimum : ENNReal) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
      rw [show loss = (minimum : ENNReal) * coefficient by
        dsimp only [loss, coefficient]
        calc
          _ = (cap : ENNReal) * (rate left * rate right / minimum * minimum) := by
            rw [ENNReal.div_mul_cancel nonzero (ENNReal.natCast_ne_top minimum)]
          _ = _ := by ac_rfl]
      exact mul_le_mul' (Nat.cast_le.mpr long) le_rfl
    · rw [show charge (trace first world) = 0 from ite_eq_right long]
      exact zero_le
  change law {world | ∃ first, tested first world} ≤ _
  rw [show {world | ∃ first, tested first world} = ⋃ first, {world | tested first world} by ext world; simp]
  calc
    _ ≤ ∑' first, law {world | tested first world} := measure_iUnion_le _
    _ ≤ ∑' first, ∫⁻ world, charge (trace first world) ∂law :=
      ENNReal.tsum_le_tsum fun first => OracleFiberOuterBound.score_bound
        (OracleProgram.prefix_replay first program) _ charge (localBound first)
    _ = ∫⁻ world, ∑' first, charge (trace first world) ∂law :=
      (lintegral_tsum fun first => (OracleExecutionLaw.score_measurable
        (OracleProgram.prefix_replay first program) charge).aemeasurable).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro world
      have counted := ENNReal.tsum_le_tsum fun first => charge_le first world
      rw [ENNReal.tsum_mul_right, ← ScalarEquationWork.totalBytes] at counted
      exact counted.trans (mul_le_mul' (ScalarLogWork.program_bytes program world) le_rfl)

theorem attacker_pair_product_bytes {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (left right cap : ℕ)
    (eligible : ℕ → ℕ → Packet (Program A) A → Prop)
    (bounded : ∀ first current, (∑' offset,
      {other | eligible first offset (runPrefix (first + offset + 1) program other).run}.indicator
        (fun _ => (1 : ENNReal)) current) ≤ cap) :
    law {world | ∃ first offset, eligible first offset (runPrefix (first + offset + 1) program world).run ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step (runPrefix first program world).run world ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step
        (runPrefix (first + offset + 1) program world).run world} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) *
        ((cap : ENNReal) * (rate left * rate right / 256)) ∂law := by
  refine (measure_mono ?_).trans (attacker_pair_product_bytes_with_request_floor program dummy ctx primitive
    size quota left right cap 256 (by decide) eligible bounded)
  rintro world ⟨first, offset, chosen, firstTest, secondTest⟩
  refine ⟨first, offset, chosen, ?_, firstTest, secondTest⟩
  cases selected : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step
      (runPrefix first program world).run with
  | none => simp only [NativeFinalNoNearbyColumns.event, selected] at firstTest
  | some decoded =>
    obtain ⟨input, firstRead, parsed, _, _, _, _, _⟩ :=
      SingleOpeningProfileColumnExposure.selected_link ctx OracleProgramMachine.step _ decoded selected
    simpa only [ScalarEquationWork.selectedBytes, firstRead] using key_length input decoded parsed

theorem attacker_pair_bytes {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (left right cap : ℕ) (total : left + right ≤ 39)
    (eligible : ℕ → ℕ → Packet (Program A) A → Prop)
    (bounded : ∀ first current, (∑' offset,
      {other | eligible first offset (runPrefix (first + offset + 1) program other).run}.indicator
        (fun _ => (1 : ENNReal)) current) ≤ cap) :
    law {world | ∃ first offset, eligible first offset (runPrefix (first + offset + 1) program world).run ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step (runPrefix first program world).run world ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step
        (runPrefix (first + offset + 1) program world).run world} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) *
        ((cap : ENNReal) * ((1 : ENNReal) / 2^191)) ∂law := by
  apply (attacker_pair_product_bytes program dummy ctx primitive size quota left right cap eligible bounded).trans
  apply lintegral_mono
  intro world
  apply mul_le_mul' le_rfl
  have scaled := ENNReal.div_le_div_right
    (mul_le_mul' (le_rfl (a := (cap : ENNReal))) (FinalSourceNoNearbyPair.confined_pair_rate left right total)) (256 : ENNReal)
  rw [paired_byte_rate cap, mul_comm (256 : ENNReal),
    ENNReal.mul_div_cancel_right (by norm_num : (256 : ENNReal) ≠ 0) (by finiteness : (256 : ENNReal) ≠ ⊤)] at scaled
  simpa only [rate, div_eq_mul_inv, mul_assoc] using scaled

def MarkedContinuation {A : Type} (program : Program A) (marker : TranscriptFrame.Frame)
    (first offset : ℕ) (packet : Packet (Program A) A) : Prop :=
  ∃ world early late,
    (runPrefix (first + offset + 1) program world).run = packet ∧
      CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix first program world).run = some early ∧
      CausalStreamExposure.firstRead OracleProgramMachine.step packet = some late ∧
      NativeFirstIndexSelector.selectMarked marker late = some early

def AttackerMarkedPair {A B : Type} (attacker : Program A) (verify : A → Program B)
    (marker : TranscriptFrame.Frame) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (left right : ℕ) (world : World) : Prop :=
  let combined := OracleProgram.bind attacker verify
  ∃ (first later : ℕ) (early late : Input), first < later ∧ later < (run attacker world).run.2.length ∧
    CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix first combined world).run = some early ∧
    CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix later combined world).run = some late ∧
    NativeFirstIndexSelector.selectMarked marker late = some early ∧
    NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step (runPrefix first combined world).run world ∧
    NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step (runPrefix later combined world).run world

theorem attacker_marked_pair_bytes {A B : Type} (attacker : Program A) (verify : A → Program B)
    (marker : TranscriptFrame.Frame) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (left right cap : ℕ) (total : left + right ≤ 39)
    (bounded : ∀ first current, (∑' offset,
      {other | MarkedContinuation attacker marker first offset (runPrefix (first + offset + 1) attacker other).run}.indicator
        (fun _ => (1 : ENNReal)) current) ≤ cap) :
    law {world | AttackerMarkedPair attacker verify marker dummy ctx primitive left right world} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run attacker world).run.2 : ENNReal) *
        ((cap : ENNReal) * ((1 : ENNReal) / 2^191)) ∂law := by
  apply (measure_mono ?_).trans
    (attacker_pair_bytes attacker dummy ctx primitive size quota left right cap total (MarkedContinuation attacker marker) bounded)
  rintro world ⟨first, later, early, late, ordered, before, firstKey, secondKey, marked, firstTest, secondTest⟩
  have firstBefore := ordered.trans before
  let offset := later - (first + 1)
  have position : first + offset + 1 = later := by dsimp only [offset]; omega
  have firstRead := (first_read_before_handoff attacker verify world first early firstBefore firstKey).1
  have secondRead := (first_read_before_handoff attacker verify world later late before secondKey).1
  refine ⟨first, offset, ⟨world, early, late, rfl, firstRead, ?_, marked⟩,
    event_before_handoff attacker verify world dummy ctx primitive left first firstBefore firstTest, ?_⟩
  · rwa [position]
  · rw [position]
    exact event_before_handoff attacker verify world dummy ctx primitive right later before secondTest

/-- A later packet identifies its marked predecessor by the observation
recorded at the earlier ordinal. Count only later requests eligible for the
confined-column test and carrying a short earlier key. -/
def ShortMarkedContinuation {A : Type} (ctx : Context) (marker : TranscriptFrame.Frame) (dummy : Digest)
    (maxBytes first : ℕ) (packet : Packet (Program A) A)
    (keyCheck : Option (List NativeTranscript.Observation → Input → Input → Prop) := none) : Prop :=
  ∃ (early late : Input) (offset : ℕ) (raw : Input),
    packet.2[first]? = some (NativeTranscript.Observation.output early offset raw) ∧
    0 < raw.length ∧ CausalStreamExposure.seen (packet.2.take first) early = false ∧
    early.length < maxBytes ∧
    CausalStreamExposure.firstRead OracleProgramMachine.step packet = some late ∧
    (match keyCheck with
     | none => NativeFirstIndexSelector.selectMarked marker late = some early
     | some check => NativeFirstIndexSelector.selectMarked marker late = some early ∧ check packet.2 early late) ∧
    ∃ view, SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet = some view ∧
      (SingleOpeningFirstFieldSource.recover dummy packet.2 view.field).isSome

private theorem shortMarked_packet_congr {A B : Type} (ctx : Context) (marker : TranscriptFrame.Frame)
    (dummy : Digest) (maxBytes first : ℕ) (p : Packet (Program A) A) (q : Packet (Program B) B)
    (read : CausalStreamExposure.firstRead OracleProgramMachine.step p =
      CausalStreamExposure.firstRead OracleProgramMachine.step q) (log : p.2 = q.2) (keyCheck : Option (List NativeTranscript.Observation → Input → Input → Prop)) :
    ShortMarkedContinuation ctx marker dummy maxBytes first p keyCheck ↔
      ShortMarkedContinuation ctx marker dummy maxBytes first q keyCheck := by
  unfold ShortMarkedContinuation SingleOpeningProfileColumnExposure.select
  rw [read, log]

theorem shortMarked_before_bind {A B : Type} (program : Program A) (next : A → Program B)
    (world : World) (ctx : Context) (marker : TranscriptFrame.Frame) (dummy : Digest)
    (maxBytes first position : ℕ) (before : position < (run program world).run.2.length)
    (keyCheck : Option (List NativeTranscript.Observation → Input → Input → Prop) := none) :
    ShortMarkedContinuation ctx marker dummy maxBytes first (runPrefix position program world).run keyCheck ↔
      ShortMarkedContinuation ctx marker dummy maxBytes first
        (runPrefix position (OracleProgram.bind program next) world).run keyCheck := by
  constructor
  · intro eligible
    have witness := eligible
    obtain ⟨_, late, _, _, _, _, _, _, selected, _, _⟩ := witness
    obtain ⟨original, atPosition⟩ := ProgramStreamReadCoverage.first program world position late selected
    have after := (ProgramContinuationPrefix.first original next).selected
    change CausalStreamExposure.firstRead OracleProgramMachine.step
      (runPrefix original.position (OracleProgram.bind program next) world).run = some late at after
    rw [atPosition] at after
    have log := congrArg Prod.snd (ProgramContinuationPrefix.active_bind program next original.position world _ original.active)
    rw [atPosition] at log
    exact (shortMarked_packet_congr ctx marker dummy maxBytes first _ _ (selected.trans after.symm) log.symm keyCheck).mp eligible
  · intro eligible
    have witness := eligible
    obtain ⟨_, late, _, _, _, _, _, _, selected, _, _⟩ := witness
    obtain ⟨old, log⟩ := first_read_before_handoff program next world position late before selected
    exact (shortMarked_packet_congr ctx marker dummy maxBytes first _ _ (old.trans selected.symm) log keyCheck).mpr eligible

/-- The literal keys name the same parameter context and source root. -/
def SameFrozenSourceKeys (early late : Input) : Prop :=
  ∃ left right : SingleOpeningChallengeLink.View,
    SingleOpeningChallengeLink.parse early = some left ∧
    SingleOpeningChallengeLink.parse late = some right ∧
    left.field.data.context = right.field.data.context ∧ left.field.data.root = right.field.data.root

/-- Both source names and the response bytes already observed must agree. -/
def SameFrozenSourceQuote (history : List NativeTranscript.Observation) (early late : Input) : Prop :=
  SameFrozenSourceKeys early late ∧ NativeFinalBackwardQuote.ObservedRawQuote history early late

/-- A compatible same-source quote backed by enough previously observed bytes for this limit. -/
def NearlyKnownSourceQuote (limit : ℕ) (history : List NativeTranscript.Observation) (early late : Input) : Prop :=
  SameFrozenSourceQuote history early late ∧
    1025 - (limit - 15) ≤ (NativeFinalBackwardQuote.knownOffsets history early 1024).card

theorem shortMarked_with_key_check {A : Type} (ctx : Context) (marker : TranscriptFrame.Frame)
    (dummy : Digest) (maxBytes first : ℕ) (packet : Packet (Program A) A)
    (early late : Input) (check : List NativeTranscript.Observation → Input → Input → Prop)
    (eligible : ShortMarkedContinuation ctx marker dummy maxBytes first packet)
    (laterRead : CausalStreamExposure.firstRead OracleProgramMachine.step packet = some late)
    (earlierName : NativeFirstIndexSelector.selectMarked marker late = some early)
    (verified : check packet.2 early late) :
    ShortMarkedContinuation ctx marker dummy maxBytes first packet (some check) := by
  obtain ⟨oldEarly, oldLate, offset, raw, recorded, positive, fresh, short, read, marked, fits⟩ := eligible
  have lateEq := Option.some.inj (read.symm.trans laterRead)
  subst oldLate
  have earlyEq := Option.some.inj (marked.symm.trans earlierName)
  subst oldEarly
  exact ⟨early, late, offset, raw, recorded, positive, fresh, short, read, ⟨marked, verified⟩, fits⟩

/-- A selected continuation keeps its admission when the rank counts only keys passing a stronger test. -/
theorem shortMarked_ranked_with_key_check {A : Type} (program : Program A) (world : World)
    (ctx : Context) (marker : TranscriptFrame.Frame) (dummy : Digest) (maxBytes first cap offset : ℕ)
    (check : List NativeTranscript.Observation → Input → Input → Prop)
    (ranked : rankedContinuation program first cap (fun _ => ShortMarkedContinuation ctx marker dummy maxBytes first)
      offset (runPrefix (first + offset + 1) program world).run)
    (selected : ShortMarkedContinuation ctx marker dummy maxBytes first
      (runPrefix (first + offset + 1) program world).run (some check)) :
    rankedContinuation program first cap
      (fun _ packet => ShortMarkedContinuation ctx marker dummy maxBytes first packet (some check))
      offset (runPrefix (first + offset + 1) program world).run := by
  classical
  rw [rankedContinuation_at_prefix] at ranked ⊢
  refine ⟨selected, lt_of_le_of_lt ?_ ranked.2⟩
  apply Finset.sum_le_sum
  intro prior _
  split
  next qualifies =>
    have broad : ShortMarkedContinuation ctx marker dummy maxBytes first
        (runPrefix (first + prior + 1) program world).run := by
      obtain ⟨early, late, start, raw, recorded, positive, fresh, short, read, ⟨marked, _⟩, fits⟩ := qualifies
      exact ⟨early, late, start, raw, recorded, positive, fresh, short, read, marked, fits⟩
    rw [ite_eq_left broad]
  next => exact Nat.zero_le _

private theorem shortMarked_ordinal_le (log : List NativeTranscript.Observation)
    (input raw : Input) (i j offset : ℕ)
    (recorded : log[i]? = some (NativeTranscript.Observation.output input offset raw))
    (positive : 0 < raw.length)
    (fresh : CausalStreamExposure.seen (log.take j) input = false) :
    j ≤ i := by
  by_contra notLe
  have earlier : i < j := Nat.lt_of_not_ge notLe
  have inPrefix : (log.take j)[i]? = some (NativeTranscript.Observation.output input offset raw) := by
    rw [List.getElem?_take, ite_eq_left earlier, recorded]
  have present := List.mem_of_getElem? inPrefix
  have touched : CausalStreamExposure.seen (log.take j) input = true := by
    apply List.any_eq_true.mpr
    exact ⟨_, present, by simp [CausalStreamExposure.touches, positive]⟩
  rw [fresh] at touched
  contradiction

/-- A later eligible request can be charged to at most one earlier ordinal. -/
theorem ShortMarkedContinuation.first_unique {A : Type} {ctx : Context}
    {marker : TranscriptFrame.Frame} {dummy : Digest} {maxBytes first other : ℕ}
    {packet : Packet (Program A) A}
    (left : ShortMarkedContinuation ctx marker dummy maxBytes first packet)
    (right : ShortMarkedContinuation ctx marker dummy maxBytes other packet) :
    first = other := by
  obtain ⟨early, late, offset, raw, atFirst, positive, fresh, _, read, marked, _⟩ := left
  obtain ⟨early', late', offset', raw', atOther, positive', fresh', _, read', marked', _⟩ := right
  have sameLate : late = late' := Option.some.inj (read.symm.trans read')
  subst late'
  have sameEarly : early = early' := Option.some.inj (marked.symm.trans marked')
  subst early'
  exact Nat.le_antisymm (shortMarked_ordinal_le _ _ _ _ _ _ atOther positive' fresh)
    (shortMarked_ordinal_le _ _ _ _ _ _ atFirst positive fresh')

/-- Counting short marked continuations by their later ordinal gives at
most one eligible pair per observation. Each pair also pays for its
later request in the byte model. -/
theorem short_marked_pair_count_budget {A : Type} (program : Program A) (world : World)
    (ctx : Context) (marker : TranscriptFrame.Frame) (dummy : Digest) (maxBytes : ℕ) :
    let pairs := ∑' later : ℕ, ∑' first : ℕ,
      {j | ShortMarkedContinuation ctx marker dummy maxBytes j (runPrefix later program world).run}.indicator
        (fun _ => (1 : ENNReal)) first
    pairs ≤ ((run program world).run.2.length : ENNReal) ∧
      pairs * 256 ≤ (ScalarLogWork.bytes (run program world).run.2 : ENNReal) := by
  classical
  let score := fun (packet : Packet (Program A) A) =>
    if ∃ first, ShortMarkedContinuation ctx marker dummy maxBytes first packet then (1 : ENNReal) else 0
  have count (packet : Packet (Program A) A) :
      (∑' first : ℕ, {j | ShortMarkedContinuation ctx marker dummy maxBytes j packet}.indicator
        (fun _ => (1 : ENNReal)) first) = score packet := by
    by_cases existsFirst : ∃ first, ShortMarkedContinuation ctx marker dummy maxBytes first packet
    · rw [show score packet = 1 from ite_eq_left existsFirst]
      obtain ⟨first, selected⟩ := existsFirst
      rw [tsum_eq_sum (s := {first})]
      · simp [selected]
      · intro other outside
        apply Set.indicator_of_notMem
        intro present
        exact outside (Finset.mem_singleton.mpr (ShortMarkedContinuation.first_unique present selected))
    · rw [show score packet = 0 from ite_eq_right existsFirst]
      have absent (j : ℕ) : ¬ ShortMarkedContinuation ctx marker dummy maxBytes j packet :=
        fun selected => existsFirst ⟨j, selected⟩
      simp [absent]
  dsimp only
  simp_rw [count]
  constructor
  · simpa only [mul_one] using ProgramObservationClock.score_sum program world score 1
      (fun packet => by dsimp only [score]; split <;> simp)
      (fun packet finished => by
        have absent : ¬ ∃ first, ShortMarkedContinuation ctx marker dummy maxBytes first packet := by
          rintro ⟨_, _, late, _, _, _, _, _, _, read, _, _⟩
          simp only [CausalStreamExposure.firstRead, finished] at read
          cases read
        exact ite_eq_right absent)

  · have paid (packet : Packet (Program A) A) :
        score packet * 256 ≤ (ScalarEquationWork.selectedBytes OracleProgramMachine.step packet : ENNReal) := by
      by_cases possible : ∃ first, ShortMarkedContinuation ctx marker dummy maxBytes first packet
      · rw [show score packet = 1 from ite_eq_left possible]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, view, chosen, _⟩ := possible
        obtain ⟨input, first, parsed, _, _, _, _, _⟩ :=
          SingleOpeningProfileColumnExposure.selected_link ctx OracleProgramMachine.step packet view chosen
        simp only [ScalarEquationWork.selectedBytes, first, one_mul]
        exact_mod_cast key_length input view parsed
      · rw [show score packet = 0 from ite_eq_right possible]
        rw [zero_mul]
        exact zero_le
    have total := ENNReal.tsum_le_tsum (fun later => paid (runPrefix later program world).run)
    rw [ENNReal.tsum_mul_right, ← ScalarEquationWork.totalBytes] at total
    exact total.trans (by exact_mod_cast ScalarLogWork.program_bytes program world)

/-- An eligible draw beyond the rank limit has already incurred the
request cost of at least that many earlier eligible draws. -/
private theorem before_index_prefix (frames frontFrames : List TranscriptFrame.Frame)
    (selected : NativeFirstIndexSelector.beforeIndex frames = some frontFrames) :
    ∃ suffix, frames = frontFrames ++ suffix := by
  induction frames generalizing frontFrames with
  | nil => simp [NativeFirstIndexSelector.beforeIndex] at selected
  | cons hd tl ih =>
    by_cases index : hd.kind = 2
    · simp only [NativeFirstIndexSelector.beforeIndex, index, ite_true, Option.some.injEq] at selected
      subst frontFrames
      exact ⟨tl, rfl⟩
    · cases found : NativeFirstIndexSelector.beforeIndex tl with
      | none => simp [NativeFirstIndexSelector.beforeIndex, index, found] at selected
      | some front =>
        simp only [NativeFirstIndexSelector.beforeIndex, index, ite_false, found, Option.map_some,
          Option.some.injEq] at selected
        subst frontFrames
        obtain ⟨suffix, rfl⟩ := ih front found
        exact ⟨suffix, rfl⟩

/-- A marked continuation contains the literal earlier key as a prefix. -/
theorem marked_key_length_le (marker : TranscriptFrame.Frame) (early late : Input)
    (selected : NativeFirstIndexSelector.selectMarked marker late = some early) :
    early.length ≤ late.length := by
  unfold NativeFirstIndexSelector.selectMarked at selected
  cases entry : NativeFirstIndexSelector.markedEntry marker late with
  | none => simp [entry] at selected
  | some base =>
    simp only [entry, Option.bind_some] at selected
    unfold NativeFirstIndexSelector.select at selected
    cases parsedBase : TranscriptFrame.decodeAll base with
    | none => simp [parsedBase] at selected
    | some before =>
      cases parsedLate : TranscriptFrame.decodeAll late with
      | none => simp [parsedBase, parsedLate] at selected
      | some frames =>
        simp only [parsedBase, parsedLate, Option.bind_eq_bind, Option.bind_some] at selected
        split at selected
        next fills =>
          cases found : NativeFirstIndexSelector.beforeIndex (frames.drop before.length) with
          | none => simp [found] at selected
          | some frontFrames =>
            simp only [found, Option.map_some, Option.some.injEq] at selected
            obtain ⟨suffix, suffixEq⟩ := before_index_prefix _ _ found
            have allFrames : frames = (before ++ frontFrames) ++ suffix := calc
              frames = frames.take before.length ++ frames.drop before.length :=
                (List.take_append_drop _ _).symm
              _ = before ++ frames.drop before.length :=
                congrArg (fun head => head ++ frames.drop before.length) fills
              _ = (before ++ frontFrames) ++ suffix := by rw [suffixEq, List.append_assoc]
            rw [(TranscriptFrame.decodeAll_sound _ _ parsedLate).2, allFrames,
              SingleOpeningExposure.encodeMany_append, ← selected, List.length_append]
            exact Nat.le_add_right _ _
        next => simp at selected

theorem prefix_segment_selected_bytes_le {A : Type} (program : Program A) (world : World)
    (first count : ℕ) :
    ScalarLogWork.bytes (runPrefix first program world).run.2 +
        (∑ index ∈ Finset.range count, ScalarEquationWork.selectedBytes OracleProgramMachine.step
          (runPrefix (first + index) program world).run) ≤
      ScalarLogWork.bytes (runPrefix (first + count) program world).run.2 := by
  induction count with
  | zero => simp
  | succ count previous =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    have step :
        ScalarLogWork.bytes (runPrefix (first + count) program world).run.2 +
            ScalarEquationWork.selectedBytes OracleProgramMachine.step (runPrefix (first + count) program world).run ≤
          ScalarLogWork.bytes (runPrefix (first + count + 1) program world).run.2 := by
      rw [← OracleProgramMachine.take_run (first + count + 1),
        OracleMachine.take_resume OracleProgramMachine.step (first + count) 1,
        OracleProgram.run_bind, ObservationReplay.run_bind, ScalarLogWork.bytes_append,
        OracleProgramMachine.take_run]
      exact Nat.add_le_add_left (ScalarLogWork.next_bytes _ _ world) _
    exact (Nat.add_le_add_right previous _).trans step

theorem shortRankExceeded_prefix_bytes_of_charge {A : Type} (program : Program A) (world : World)
    (ctx : Context) (marker : TranscriptFrame.Frame) (dummy : Digest)
    (maxBytes first offset cap minBytes : ℕ)
    {keyCheck : Option (List NativeTranscript.Observation → Input → Input → Prop)}
    (paid : ∀ position, ShortMarkedContinuation ctx marker dummy maxBytes first
      (runPrefix position program world).run keyCheck →
      minBytes ≤ ScalarEquationWork.selectedBytes OracleProgramMachine.step
        (runPrefix position program world).run)
    (selected : ShortMarkedContinuation ctx marker dummy maxBytes first
      (runPrefix (first + offset + 1) program world).run keyCheck)
    (beyond : ¬ rankedContinuation program first cap
      (fun _ packet => ShortMarkedContinuation ctx marker dummy maxBytes first packet keyCheck) offset
      (runPrefix (first + offset + 1) program world).run) :
    ScalarLogWork.bytes (runPrefix (first + 1) program world).run.2 + cap * minBytes ≤
      ScalarLogWork.bytes (runPrefix (first + offset + 1) program world).run.2 := by
  classical
  let eligible := fun j : ℕ => ShortMarkedContinuation ctx marker dummy maxBytes first
    (runPrefix (first + 1 + j) program world).run keyCheck
  let count := fun j : ℕ => if eligible j then (1 : ℕ) else 0
  have enough : cap ≤ ∑ prior ∈ Finset.range offset, count prior := by
    apply Nat.le_of_not_gt
    intro fewer
    apply beyond
    rw [rankedContinuation_at_prefix]
    refine ⟨selected, ?_⟩
    simpa only [count, eligible, Nat.add_right_comm first 1] using fewer
  have charged : cap * minBytes ≤ ∑ prior ∈ Finset.range offset,
      ScalarEquationWork.selectedBytes OracleProgramMachine.step
        (runPrefix (first + 1 + prior) program world).run := by
    calc
      _ ≤ (∑ prior ∈ Finset.range offset, count prior) * minBytes :=
        Nat.mul_le_mul_right _ enough
      _ = ∑ prior ∈ Finset.range offset, count prior * minBytes := Finset.sum_mul _ _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro prior _
        by_cases hit : eligible prior
        · simpa only [count, ite_eq_left hit, one_mul] using paid (first + 1 + prior) hit
        · simp only [count, ite_eq_right hit, zero_mul, Nat.zero_le]
  have segment := prefix_segment_selected_bytes_le program world (first + 1) offset
  rw [Nat.add_right_comm first 1 offset] at segment
  exact (Nat.add_le_add_left charged _).trans segment

theorem shortRankExceeded_bytes_of_charge {A : Type} (program : Program A) (world : World)
    (ctx : Context) (marker : TranscriptFrame.Frame) (dummy : Digest)
    (maxBytes first offset cap minBytes : ℕ)
    {keyCheck : Option (List NativeTranscript.Observation → Input → Input → Prop)}
    (paid : ∀ position, ShortMarkedContinuation ctx marker dummy maxBytes first
      (runPrefix position program world).run keyCheck →
      minBytes ≤ ScalarEquationWork.selectedBytes OracleProgramMachine.step
        (runPrefix position program world).run)
    (selected : ShortMarkedContinuation ctx marker dummy maxBytes first
      (runPrefix (first + offset + 1) program world).run keyCheck)
    (beyond : ¬ rankedContinuation program first cap
      (fun _ packet => ShortMarkedContinuation ctx marker dummy maxBytes first packet keyCheck) offset
      (runPrefix (first + offset + 1) program world).run) :
    cap * minBytes ≤ ScalarLogWork.bytes (run program world).run.2 := by
  have localWork := shortRankExceeded_prefix_bytes_of_charge program world ctx marker dummy
    maxBytes first offset cap minBytes paid selected beyond
  have included := ScalarLogWork.bytes_mono
    (OracleProgramMachine.log_prefix_run (first + offset + 1) program world)
  rw [OracleProgramMachine.take_run] at included
  exact (Nat.le_add_left _ _).trans (localWork.trans included)

theorem shortRankExceeded_bytes {A : Type} (program : Program A) (world : World)
    (ctx : Context) (marker : TranscriptFrame.Frame) (dummy : Digest)
    (maxBytes first offset cap : ℕ)
    (selected : ShortMarkedContinuation ctx marker dummy maxBytes first
      (runPrefix (first + offset + 1) program world).run)
    (beyond : ¬ rankedContinuation program first cap
      (fun _ => ShortMarkedContinuation ctx marker dummy maxBytes first) offset
      (runPrefix (first + offset + 1) program world).run) :
    cap * 256 ≤ ScalarLogWork.bytes (run program world).run.2 := by
  refine shortRankExceeded_bytes_of_charge program world ctx marker dummy maxBytes first offset cap 256 ?_
    selected beyond
  intro position witness
  obtain ⟨_, _, _, _, _, _, _, _, _, _, view, chosen, _⟩ := witness
  obtain ⟨input, read, parsed, _, _, _, _, _⟩ :=
    SingleOpeningProfileColumnExposure.selected_link ctx OracleProgramMachine.step _ view chosen
  simpa only [ScalarEquationWork.selectedBytes, read] using key_length input view parsed

/-- Every counted continuation pays at least the length of its marked predecessor key. -/
theorem shortRankExceeded_predecessor_bytes {A : Type} (program : Program A) (world : World)
    (ctx : Context) (marker : TranscriptFrame.Frame) (dummy : Digest)
    (maxBytes first offset cap : ℕ) (earlier : Input)
    (selected : ShortMarkedContinuation ctx marker dummy maxBytes first
      (runPrefix (first + offset + 1) program world).run)
    (beyond : ¬ rankedContinuation program first cap
      (fun _ => ShortMarkedContinuation ctx marker dummy maxBytes first) offset
      (runPrefix (first + offset + 1) program world).run)
    (named : ∃ start raw, (run program world).run.2[first]? = some (.output earlier start raw)) :
    cap * earlier.length ≤ ScalarLogWork.bytes (run program world).run.2 := by
  refine shortRankExceeded_bytes_of_charge program world ctx marker dummy maxBytes first offset cap earlier.length ?_
    selected beyond
  intro position witness
  obtain ⟨early, late, start, raw, atFirst, _, _, _, read, marked, _, _, _⟩ := witness
  obtain ⟨tail, logEq⟩ := OracleProgramMachine.log_prefix_run position program world
  rw [OracleProgramMachine.take_run] at logEq
  have inside : first < (runPrefix position program world).run.2.length :=
    List.getElem?_eq_some_iff.mp atFirst |>.1
  obtain ⟨oldStart, oldRaw, oldAt⟩ := named
  rw [← logEq, List.getElem?_append_left inside, atFirst] at oldAt
  have same : early = earlier := by injection oldAt with eq; injection eq
  subst early
  simpa only [ScalarEquationWork.selectedBytes, read] using marked_key_length_le marker earlier late marked

/-- Each counted, compatible quote contains the full 1024-byte literal response. -/
theorem nearly_known_rank_bytes {A : Type} (program : Program A) (world : World)
    (ctx : Context) (marker : TranscriptFrame.Frame) (dummy : Digest)
    (maxBytes first offset cap limit : ℕ)
    (selected : ShortMarkedContinuation ctx marker dummy maxBytes first
      (runPrefix (first + offset + 1) program world).run (some (NearlyKnownSourceQuote limit)))
    (beyond : ¬ rankedContinuation program first cap
      (fun _ packet => ShortMarkedContinuation ctx marker dummy maxBytes first packet (some (NearlyKnownSourceQuote limit)))
      offset (runPrefix (first + offset + 1) program world).run) :
    cap * 1024 ≤ ScalarLogWork.bytes (run program world).run.2 := by
  refine shortRankExceeded_bytes_of_charge program world ctx marker dummy maxBytes first offset cap 1024 ?_
    selected beyond
  intro position witness
  obtain ⟨early, late, _, _, _, _, _, _, read, ⟨_, checked⟩, _⟩ := witness
  obtain ⟨frame, size, response, _⟩ := checked.1.2
  rw [ScalarEquationWork.selectedBytes, read]
  exact size ▸ NativeFinalBackwardQuote.response_message_le_key early late frame response

/-- A successful quote occupies bytes after the encoded predecessor. -/
theorem predecessor_add_quote_length (earlier later : Input) (frame : TranscriptFrame.Frame)
    (quoted : NativeIndexQuoteView.response earlier later = some frame) :
    earlier.length + frame.message.length ≤ later.length := by
  unfold NativeIndexQuoteView.response at quoted
  obtain ⟨firstFrames, firstParsed, rest⟩ := Option.bind_eq_some_iff.mp quoted
  obtain ⟨laterFrames, laterParsed, rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  next prefixEq =>
    have framesEq : firstFrames ++ laterFrames.drop firstFrames.length = laterFrames := by
      calc
        firstFrames ++ laterFrames.drop firstFrames.length =
            laterFrames.take firstFrames.length ++ laterFrames.drop firstFrames.length :=
          congrArg (fun frames => frames ++ laterFrames.drop firstFrames.length) prefixEq.symm
        _ = laterFrames := List.take_append_drop _ _
    rw [(TranscriptFrame.decodeAll_sound earlier firstFrames firstParsed).2,
      (TranscriptFrame.decodeAll_sound later laterFrames laterParsed).2, ← framesEq,
      SingleOpeningExposure.encodeMany_append, List.length_append]
    apply Nat.add_le_add_left
    generalize laterFrames.drop firstFrames.length = suffix at rest ⊢
    cases suffix with
    | nil => contradiction
    | cons head tail =>
      simp only [List.head?_cons, Option.some.injEq] at rest
      subst head
      simp only [TranscriptFrame.encodeMany, List.length_append, TranscriptFrame.encode_length]
      omega
  · contradiction

/-- Charge the predecessor and its full quoted response in each counted key. -/
theorem nearly_known_rank_predecessor_and_quote_prefix_bytes {A : Type} (program : Program A) (world : World)
    (ctx : Context) (marker : TranscriptFrame.Frame) (dummy : Digest)
    (maxBytes first offset cap limit : ℕ) (earlier : Input)
    (selected : ShortMarkedContinuation ctx marker dummy maxBytes first
      (runPrefix (first + offset + 1) program world).run (some (NearlyKnownSourceQuote limit)))
    (beyond : ¬ rankedContinuation program first cap
      (fun _ packet => ShortMarkedContinuation ctx marker dummy maxBytes first packet (some (NearlyKnownSourceQuote limit)))
      offset (runPrefix (first + offset + 1) program world).run)
    (named : ∃ start raw, (run program world).run.2[first]? = some (.output earlier start raw)) :
    ScalarLogWork.bytes (runPrefix (first + 1) program world).run.2 + cap * (earlier.length + 1024) ≤
      ScalarLogWork.bytes (runPrefix (first + offset + 1) program world).run.2 := by
  refine shortRankExceeded_prefix_bytes_of_charge program world ctx marker dummy maxBytes first offset cap
    (earlier.length + 1024) ?_ selected beyond
  intro position witness
  obtain ⟨early, late, _, _, atFirst, _, _, _, read, ⟨_, checked⟩, _⟩ := witness
  obtain ⟨tail, logEq⟩ := OracleProgramMachine.log_prefix_run position program world
  rw [OracleProgramMachine.take_run] at logEq
  have inside : first < (runPrefix position program world).run.2.length :=
    List.getElem?_eq_some_iff.mp atFirst |>.1
  obtain ⟨oldStart, oldRaw, oldAt⟩ := named
  rw [← logEq, List.getElem?_append_left inside, atFirst] at oldAt
  have same : early = earlier := by injection oldAt with eq; injection eq
  subst early
  obtain ⟨frame, size, response, _⟩ := checked.1.2
  rw [ScalarEquationWork.selectedBytes, read]
  exact size ▸ predecessor_add_quote_length earlier late frame response

theorem nearly_known_rank_predecessor_and_quote_bytes {A : Type} (program : Program A) (world : World)
    (ctx : Context) (marker : TranscriptFrame.Frame) (dummy : Digest)
    (maxBytes first offset cap limit : ℕ) (earlier : Input)
    (selected : ShortMarkedContinuation ctx marker dummy maxBytes first
      (runPrefix (first + offset + 1) program world).run (some (NearlyKnownSourceQuote limit)))
    (beyond : ¬ rankedContinuation program first cap
      (fun _ packet => ShortMarkedContinuation ctx marker dummy maxBytes first packet (some (NearlyKnownSourceQuote limit)))
      offset (runPrefix (first + offset + 1) program world).run)
    (named : ∃ start raw, (run program world).run.2[first]? = some (.output earlier start raw)) :
    cap * (earlier.length + 1024) ≤ ScalarLogWork.bytes (run program world).run.2 := by
  have localWork := nearly_known_rank_predecessor_and_quote_prefix_bytes program world ctx marker
    dummy maxBytes first offset cap limit earlier selected beyond named
  have included := ScalarLogWork.bytes_mono
    (OracleProgramMachine.log_prefix_run (first + offset + 1) program world)
  rw [OracleProgramMachine.take_run] at included
  exact (Nat.le_add_left _ _).trans (localWork.trans included)

/-- Charge eligible later draws on their selecting prefixes. The earlier
draw may already be known when the later request is chosen. -/
theorem short_marked_later_draw_bytes {A : Type} (program : Program A)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (marker : TranscriptFrame.Frame) (maxBytes limit : ℕ)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (coefficient : ENNReal) (calibrated : rate limit ≤ 256 * coefficient) :
    law {world | ∃ later first,
      let packet := (runPrefix later program world).run
      ShortMarkedContinuation ctx marker dummy maxBytes first packet ∧
        NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step packet world} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * coefficient ∂law := by
  classical
  let trace := fun later world => (runPrefix later program world).run
  let eligible := fun packet : Packet (Program A) A =>
    ∃ first, ShortMarkedContinuation ctx marker dummy maxBytes first packet
  let tested := fun later world =>
    NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step (trace later world) world
  let sliced := fun later => {world | eligible (trace later world) ∧ tested later world}
  let charge := fun packet => if eligible packet then rate limit else 0
  have conditional (later : ℕ) (world : World) :
      (law[|{other | trace later other = trace later world}]) (sliced later) ≤ charge (trace later world) := by
    by_cases chosen : eligible (trace later world)
    · rw [show charge (trace later world) = rate limit from ite_eq_left chosen]
      refine (measure_mono (fun _ member => member.2)).trans
        ((NativeFinalNoNearbyColumns.conditional_score program dummy ctx primitive limit size quota later world).trans ?_)
      change score ctx limit (trace later world) ≤ rate limit
      cases selected : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step (trace later world) <;>
        simp only [score, selected, Option.elim_none, Option.elim_some, zero_le, le_rfl]
    · rw [show charge (trace later world) = 0 from ite_eq_right chosen]
      have empty : (law[|{other | trace later other = trace later world}]) (sliced later) =
          (law[|{other | trace later other = trace later world}]) ∅ := by
        apply NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay later program) world
        intro other same
        change (eligible (trace later other) ∧ tested later other) ↔ False
        refine ⟨?_, False.elim⟩
        intro passed
        apply chosen
        have packetEq : trace later other = trace later world := same
        rw [← packetEq]
        exact passed.1
      rw [empty, measure_empty]
  have included : {world | ∃ later first, ShortMarkedContinuation ctx marker dummy maxBytes first (trace later world) ∧
      tested later world} ⊆ ⋃ later, sliced later := by
    rintro world ⟨later, first, marked, hit⟩
    exact Set.mem_iUnion.mpr ⟨later, ⟨first, marked⟩, hit⟩
  apply (measure_mono included).trans
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum (fun later => OracleFiberOuterBound.score_bound
    (OracleProgram.prefix_replay later program) _ charge (conditional later))).trans
  rw [← lintegral_tsum (fun later =>
    (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay later program) charge).aemeasurable)]
  apply lintegral_mono
  intro world
  have paid (packet : Packet (Program A) A) :
      charge packet ≤ (ScalarEquationWork.selectedBytes OracleProgramMachine.step packet : ENNReal) * coefficient := by
    by_cases possible : eligible packet
    · rw [show charge packet = rate limit from ite_eq_left possible]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, view, selected, _⟩ := possible
      obtain ⟨key, first, parsed, _, _, _, _, _⟩ :=
        SingleOpeningProfileColumnExposure.selected_link ctx OracleProgramMachine.step packet view selected
      simp only [ScalarEquationWork.selectedBytes, first]
      exact calibrated.trans (mul_le_mul' (by exact_mod_cast key_length key view parsed) le_rfl)
    · rw [show charge packet = 0 from ite_eq_right possible]
      exact zero_le
  have total := ENNReal.tsum_le_tsum (fun later => paid (trace later world))
  rw [ENNReal.tsum_mul_right, ← ScalarEquationWork.totalBytes] at total
  exact total.trans (mul_le_mul' (ScalarLogWork.program_bytes program world) le_rfl)

def ShortAttackerMarkedPair {A B : Type} (attacker : Program A) (verify : A → Program B)
    (marker : TranscriptFrame.Frame) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (left right maxBytes : ℕ) (world : World) : Prop :=
      let combined := OracleProgram.bind attacker verify
      ∃ (first later : ℕ) (early late : Input), first < later ∧ later < (run attacker world).run.2.length ∧
        CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix first combined world).run = some early ∧
        CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix later combined world).run = some late ∧
        NativeFirstIndexSelector.selectMarked marker late = some early ∧ early.length < maxBytes ∧
        NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step
          (runPrefix first combined world).run world ∧
        NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step
          (runPrefix later combined world).run world

theorem short_attacker_pair_at_cuts {A B : Type} (attacker : Program A) (verify : A → Program B)
    (marker : TranscriptFrame.Frame) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (left right maxBytes : ℕ) (world : World)
    (first later : ℕ) (early late : Input) (ordered : first < later)
    (before : later < (run attacker world).run.2.length)
    (firstKey : CausalStreamExposure.firstRead OracleProgramMachine.step
      (runPrefix first (OracleProgram.bind attacker verify) world).run = some early)
    (secondKey : CausalStreamExposure.firstRead OracleProgramMachine.step
      (runPrefix later (OracleProgram.bind attacker verify) world).run = some late)
    (marked : NativeFirstIndexSelector.selectMarked marker late = some early)
    (short : early.length < maxBytes)
    (firstTest : NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step
      (runPrefix first (OracleProgram.bind attacker verify) world).run world)
    (secondTest : NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step
      (runPrefix later (OracleProgram.bind attacker verify) world).run world) :
    ShortMarkedContinuation ctx marker dummy maxBytes first (runPrefix later attacker world).run ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step
        (runPrefix first attacker world).run world ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step
        (runPrefix later attacker world).run world := by
  have firstBefore := ordered.trans before
  have firstRead := (first_read_before_handoff attacker verify world first early firstBefore firstKey).1
  have secondRead := (first_read_before_handoff attacker verify world later late before secondKey).1
  obtain ⟨earlyRead, earlyAt⟩ := ProgramStreamReadCoverage.first attacker world first early firstRead
  obtain ⟨lateRead, lateAt⟩ := ProgramStreamReadCoverage.first attacker world later late secondRead
  have recorded : (runPrefix later attacker world).run.2[first]? =
      some (NativeTranscript.Observation.output early earlyRead.offset
        (InputIndexedOracle.bytes world early earlyRead.offset earlyRead.count)) := by
    rw [← lateAt, lateRead.history, lateAt, List.getElem?_take, ite_eq_left ordered, ← earlyAt]
    exact earlyRead.outputAt
  have fresh : CausalStreamExposure.seen ((runPrefix later attacker world).run.2.take first) early = false := by
    rw [← lateAt, lateRead.history, lateAt, List.take_take, Nat.min_eq_left ordered.le, ← earlyAt, ← earlyRead.history]
    exact earlyRead.fresh
  have positive : 0 < (InputIndexedOracle.bytes world early earlyRead.offset earlyRead.count).length := by
    rw [InputIndexedOracle.bytes_length]
    exact earlyRead.positive
  have testedLater := event_before_handoff attacker verify world dummy ctx primitive right later before secondTest
  have eligible : ∃ view, SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step
      (runPrefix later attacker world).run = some view ∧
      (SingleOpeningFirstFieldSource.recover dummy (runPrefix later attacker world).run.2 view.field).isSome := by
    cases chosen : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step
        (runPrefix later attacker world).run with
    | none => simp only [NativeFinalNoNearbyColumns.event, chosen] at testedLater
    | some view =>
      cases source : SingleOpeningFirstFieldSource.recover dummy (runPrefix later attacker world).run.2 view.field with
      | none => simp only [NativeFinalNoNearbyColumns.event, chosen, source] at testedLater
      | some src => exact ⟨view, rfl, by rw [source]; rfl⟩
  exact ⟨⟨early, late, earlyRead.offset, _, recorded, positive, fresh, short,
    secondRead, marked, eligible⟩,
    event_before_handoff attacker verify world dummy ctx primitive left first firstBefore firstTest, testedLater⟩

private theorem short_attacker_pair_reached {A B : Type} (attacker : Program A) (verify : A → Program B)
    (marker : TranscriptFrame.Frame) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (left right maxBytes : ℕ) (world : World)
    (pair : ShortAttackerMarkedPair attacker verify marker dummy ctx primitive left right maxBytes world) :
    ∃ first later : ℕ, first < later ∧
      ShortMarkedContinuation ctx marker dummy maxBytes first (runPrefix later attacker world).run ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step
        (runPrefix first attacker world).run world ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step
        (runPrefix later attacker world).run world := by
  obtain ⟨first, later, early, late, ordered, before, firstKey, secondKey, marked, short, firstTest, secondTest⟩ := pair
  exact ⟨first, later, ordered, short_attacker_pair_at_cuts attacker verify marker dummy ctx primitive left right
    maxBytes world first later early late ordered before firstKey secondKey marked short firstTest secondTest⟩

def ShortRankedPair {A : Type} (program : Program A) (marker : TranscriptFrame.Frame) (dummy : Digest)
    (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (left right cap maxBytes : ℕ) (world : World) (keyCheck : Option (List NativeTranscript.Observation → Input → Input → Prop) := none) : Prop :=
  ∃ first offset,
    rankedContinuation program first cap (fun _ packet => ShortMarkedContinuation ctx marker dummy maxBytes first packet keyCheck)
      offset (runPrefix (first + offset + 1) program world).run ∧
    NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step
      (runPrefix first program world).run world ∧
    NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step
      (runPrefix (first + offset + 1) program world).run world

theorem ShortRankedPair.bind {A B : Type} {program : Program A} (next : A → Program B)
    {marker : TranscriptFrame.Frame} {dummy : Digest} {ctx : Context}
    {primitive : GoldCommonSourceTable.Primitive ctx.parameters}
    {left right cap maxBytes : ℕ} {world : World}
    {keyCheck : Option (List NativeTranscript.Observation → Input → Input → Prop)}
    (pair : ShortRankedPair program marker dummy ctx primitive left right cap maxBytes world keyCheck) :
    ShortRankedPair (OracleProgram.bind program next) marker dummy ctx primitive left right cap maxBytes world keyCheck := by
  classical
  obtain ⟨first, offset, ranked, a, b⟩ := pair
  rw [rankedContinuation_at_prefix] at ranked
  have before : first + offset + 1 < (run program world).run.2.length := by
    obtain ⟨_, late, _, _, _, _, _, _, selected, _, _⟩ := ranked.1
    obtain ⟨read, pos⟩ := ProgramStreamReadCoverage.first program world (first + offset + 1) late selected
    exact pos ▸ (List.getElem?_eq_some_iff.mp read.outputAt).1
  have same (prior : ℕ) (bound : prior ≤ offset) :=
    shortMarked_before_bind program next world ctx marker dummy maxBytes first (first + prior + 1) (by omega) keyCheck
  refine ⟨first, offset, ?_,
    (event_bind_with_request_length program next world dummy ctx primitive left first a).1,
    (event_bind_with_request_length program next world dummy ctx primitive right (first + offset + 1) b).1⟩
  rw [rankedContinuation_at_prefix]
  refine ⟨(same offset le_rfl).mp ranked.1, ?_⟩
  convert ranked.2 using 1
  apply Finset.sum_congr rfl
  intro prior member
  rw [← same prior (Finset.mem_range.mp member).le]

/-- Charge the first eligible marked continuations of each draw, however
many unrelated observations occur between their selecting prefixes. -/
theorem short_ranked_pair_bytes {A : Type} (program : Program A)
    (marker : TranscriptFrame.Frame) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (left right cap maxBytes : ℕ) (total : left + right ≤ 39) :
    law {world | ShortRankedPair program marker dummy ctx primitive left right cap maxBytes world} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) *
        ((cap : ENNReal) * ((1 : ENNReal)/2^191)) ∂law := by
  exact attacker_pair_bytes program dummy ctx primitive size quota left right cap total
    (fun first => rankedContinuation program first cap (fun _ => ShortMarkedContinuation ctx marker dummy maxBytes first))
    (fun first => rankedContinuation_budget program first cap _)

/-- The short attacker-pair charge needs a cap only for eligible later
requests that quote the short key at the earlier observation ordinal. -/
theorem attacker_short_marked_pair_bytes {A B : Type} (attacker : Program A) (verify : A → Program B)
    (marker : TranscriptFrame.Frame) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (left right cap maxBytes : ℕ) (total : left + right ≤ 39)
    (bounded : ∀ first current, (∑' offset,
      {other | ShortMarkedContinuation ctx marker dummy maxBytes first
        (runPrefix (first + offset + 1) attacker other).run}.indicator
        (fun _ => (1 : ENNReal)) current) ≤ cap) :
    law {world | ShortAttackerMarkedPair attacker verify marker dummy ctx primitive left right maxBytes world} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run attacker world).run.2 : ENNReal) *
        ((cap : ENNReal) * ((1 : ENNReal) / 2^191)) ∂law := by
  apply (measure_mono ?_).trans
    (attacker_pair_bytes attacker dummy ctx primitive size quota left right cap total
      (fun first _ => ShortMarkedContinuation ctx marker dummy maxBytes first) bounded)
  intro world pair
  obtain ⟨first, later, ordered, eligible, early, late⟩ :=
    short_attacker_pair_reached attacker verify marker dummy ctx primitive left right maxBytes world pair
  let offset := later - (first + 1)
  have position : first + offset + 1 = later := by dsimp only [offset]; omega
  exact ⟨first, offset, by rwa [position], early, by rwa [position]⟩

/-- A cap-free byte bound for short attacker pairs using the later draw rate. -/
theorem attacker_short_marked_pair_later_bytes {A B : Type} (attacker : Program A) (verify : A → Program B)
    (marker : TranscriptFrame.Frame) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (left right maxBytes : ℕ) (coefficient : ENNReal) (calibrated : rate right ≤ 256 * coefficient) :
    law {world | ShortAttackerMarkedPair attacker verify marker dummy ctx primitive left right maxBytes world} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run attacker world).run.2 : ENNReal) * coefficient ∂law := by
  apply (measure_mono ?_).trans
    (short_marked_later_draw_bytes attacker dummy ctx primitive marker maxBytes right size quota coefficient calibrated)
  intro world pair
  obtain ⟨first, later, _, eligible, _, tested⟩ :=
    short_attacker_pair_reached attacker verify marker dummy ctx primitive left right maxBytes world pair
  exact ⟨later, first, eligible, tested⟩

def AttackerVerifierPair {A B : Type} (attacker : Program A) (verify : A → Program B)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (left right : ℕ) (world : World) : Prop :=
  let combined := OracleProgram.bind attacker verify
  ∃ first < (run attacker world).run.2.length,
    ∃ later ∈ verifierColumnPositions attacker verify ctx world, first < later ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step
        (runPrefix first combined world).run world ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step
        (runPrefix later combined world).run world

theorem attacker_verifier_pair_bytes {A B : Type} (program : Program A) (next : A → Program B)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (left right cap : ℕ) (total : left + right ≤ 39)
    (bounded : ∀ current, (verifierColumnPositions program next ctx current).card ≤ cap) :
    law {world | AttackerVerifierPair program next dummy ctx primitive left right world} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) *
        ((cap : ENNReal) * ((1 : ENNReal)/2^191)) ∂law := by
  classical
  let combined := OracleProgram.bind program next
  let trace := fun first world => (runPrefix first combined world).run
  let early := fun first world => first < (run program world).run.2.length
  let tail := fun first world => ∃ later ∈ verifierColumnPositions program next ctx world, first < later ∧
    NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step (trace first world) world ∧
    NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step (trace later world) world
  let sliced := fun first => {world | early first world ∧ tail first world}
  let loss : ENNReal := (cap : ENNReal) * (1 / 2^183)
  let coefficient : ENNReal := (cap : ENNReal) * (1 / 2^191)
  let charge := fun first (packet : Packet (Program B) B) =>
    if ∃ world, trace first world = packet ∧ early first world then
      (SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet).elim 0 (fun _ => loss)
    else 0
  have early_transfer (first : ℕ) (other world : World) (same : trace first other = trace first world)
      (earlier : early first other) : early first world := by
    by_contra late
    have equal := handoff_fiber program next world other first same (Nat.le_of_not_gt late)
    exact late (by simpa only [early, equal] using earlier)
  have charge_eq (first : ℕ) (world : World) :
      charge first (trace first world) = if early first world then
        (SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step (trace first world)).elim 0
          (fun _ => loss) else 0 := by
    have iffEarly : (∃ other, trace first other = trace first world ∧ early first other) ↔ early first world :=
      ⟨fun ⟨other, same, earlier⟩ => early_transfer first other world same earlier, fun earlier => ⟨world, rfl, earlier⟩⟩
    simp only [charge, iffEarly]
  have localBound (first : ℕ) (world : World) :
      (law[|{other | trace first other = trace first world}]) (sliced first) ≤ charge first (trace first world) := by
    rw [charge_eq]
    by_cases active : early first world
    · cases chosen : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step (trace first world) with
      | some view =>
        simp only [active, ite_true, Option.elim_some]
        exact (measure_mono (fun _ member => member.2)).trans
          (verifier_ordered_pair_budget program next dummy ctx primitive size quota first left right cap total bounded world)
      | none =>
        simp only [active, ite_true, Option.elim_none]
        rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay first combined) world
          (fun other => early first other ∧ tail first other) (fun _ => False)]
        · simp
        · intro other same
          refine ⟨?_, False.elim⟩
          rintro ⟨_, later, _, _, tested, _⟩
          change trace first other = trace first world at same
          change NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step (trace first other) other at tested
          simp only [same, NativeFinalNoNearbyColumns.event, chosen] at tested
    · simp only [active, ite_false]
      rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay first combined) world
        (fun other => early first other ∧ tail first other) (fun _ => False)]
      · simp
      · intro other same
        exact ⟨fun present => active (early_transfer first other world same present.1), False.elim⟩
  have calibrated : loss = (256 : ENNReal) * coefficient := paired_byte_rate cap
  have work (first : ℕ) (world : World) : charge first (trace first world) ≤
      (ScalarEquationWork.selectedBytes OracleProgramMachine.step (runPrefix first program world).run : ENNReal) *
        coefficient := by
    rw [charge_eq]
    by_cases active : early first world
    · cases chosen : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step (trace first world) with
      | none => simp [active]
      | some view =>
        obtain ⟨input, selected, parsed, _, _, _, _, _⟩ :=
          SingleOpeningProfileColumnExposure.selected_link ctx OracleProgramMachine.step _ view chosen
        obtain ⟨original, _⟩ := first_read_before_handoff program next world first input active selected
        simp only [active, ite_true, Option.elim_some, ScalarEquationWork.selectedBytes, original]
        rw [calibrated]
        exact mul_le_mul' (by exact_mod_cast key_length input view parsed) le_rfl
    · simp [active]
  change law {world | ∃ first, early first world ∧ tail first world} ≤ _
  rw [show {world | ∃ first, early first world ∧ tail first world} = ⋃ first, sliced first by ext world; simp [sliced]]
  calc
    _ ≤ ∑' first, law (sliced first) := measure_iUnion_le _
    _ ≤ ∑' first, ∫⁻ world, charge first (trace first world) ∂law :=
      ENNReal.tsum_le_tsum fun first => OracleFiberOuterBound.score_bound
        (OracleProgram.prefix_replay first combined) _ _ (localBound first)
    _ = ∫⁻ world, ∑' first, charge first (trace first world) ∂law :=
      (lintegral_tsum (fun first => (OracleExecutionLaw.score_measurable
        (OracleProgram.prefix_replay first combined) (charge first)).aemeasurable)).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro world
      have counted := ENNReal.tsum_le_tsum (fun first => work first world)
      rw [ENNReal.tsum_mul_right, ← ScalarEquationWork.totalBytes] at counted
      exact counted.trans (mul_le_mul' (ScalarLogWork.program_bytes program world) le_rfl)

section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

private theorem accepted_verifier_position {A B Memory : Type} (attacker : Program A) (verify : A → Program B)
    (world : World) (dummy : Digest) (allocated : Context) {ctx : Context} {key : Input}
    (cut : NativeFinalPairedAvailability.AtCut (OracleProgram.bind attacker verify) dummy world ctx key)
    (receipt : NativeFinalPairedAvailability.AcceptedReceipt (Memory := Memory)
      (OracleProgram.bind attacker verify) world ctx key)
    (parameters : ctx.parameters = allocated.parameters) (limit : ℕ)
    (fits : (NativeFinalNoNearbyColumns.nativeHits dummy ctx receipt.origin.primitive cut.decoded cut.source
      receipt.receipt.state).card ≤ limit)
    (after : (run attacker world).run.2.length ≤ cut.read.position)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy (run (OracleProgram.bind attacker verify) world).run.2)) :
    cut.read.position ∈ verifierColumnPositions attacker verify allocated world := by
  let packet := (runPrefix cut.read.position (OracleProgram.bind attacker verify) world).run
  have selected := (NativeFinalNoNearbyColumns.accepted_matching_witness cut receipt limit fits safe).1
  have selects : SingleOpeningProfileColumnExposure.select allocated OracleProgramMachine.step packet =
      SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet := by
    cases ctx
    cases allocated
    simp only at parameters
    cases parameters
    rfl
  have inRange := (List.getElem?_eq_some_iff.mp cut.read.outputAt).1
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_Ico.mpr ⟨after, inRange⟩, by rw [selects, selected]; rfl⟩

theorem accepted_pair_at_handoff {A B LeftMemory RightMemory : Type}
    (attacker : Program A) (verify : A → Program B) (world : World) (dummy : Digest)
    (allocated : Context) (primitive : GoldCommonSourceTable.Primitive allocated.parameters)
    {left right : Context} {early late : Input}
    (first : NativeFinalPairedAvailability.AtCut (OracleProgram.bind attacker verify) dummy world left early)
    (second : NativeFinalPairedAvailability.AtCut (OracleProgram.bind attacker verify) dummy world right late)
    (a : NativeFinalPairedAvailability.AcceptedReceipt (Memory := LeftMemory)
      (OracleProgram.bind attacker verify) world left early)
    (b : NativeFinalPairedAvailability.AcceptedReceipt (Memory := RightMemory)
      (OracleProgram.bind attacker verify) world right late)
    (leftParameters : left.parameters = allocated.parameters)
    (rightParameters : right.parameters = allocated.parameters)
    (leftLimit rightLimit : ℕ)
    (leftFits : (NativeFinalNoNearbyColumns.nativeHits dummy left a.origin.primitive first.decoded first.source
      a.receipt.state).card ≤ leftLimit)
    (rightFits : (NativeFinalNoNearbyColumns.nativeHits dummy right b.origin.primitive second.decoded second.source
      b.receipt.state).card ≤ rightLimit)
    (before : first.read.position < (run attacker world).run.2.length)
    (after : (run attacker world).run.2.length ≤ second.read.position)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy (run (OracleProgram.bind attacker verify) world).run.2)) :
    AttackerVerifierPair attacker verify dummy allocated primitive leftLimit rightLimit world := by
  refine ⟨first.read.position, before, second.read.position,
    accepted_verifier_position attacker verify world dummy allocated second b rightParameters rightLimit rightFits after safe, by omega, ?_, ?_⟩
  · exact (NativeFinalNoNearbyColumns.event_congr _ world dummy left allocated leftParameters
      a.origin.primitive primitive leftLimit).mp (NativeFinalNoNearbyColumns.accepted_matching_event first a leftLimit leftFits safe)
  · exact (NativeFinalNoNearbyColumns.event_congr _ world dummy right allocated rightParameters
      b.origin.primitive primitive rightLimit).mp (NativeFinalNoNearbyColumns.accepted_matching_event second b rightLimit rightFits safe)

theorem tested_verifier_position {A B : Type} (attacker : Program A) (verify : A → Program B)
    (world : World) (dummy : Digest) (allocated : Context)
    (primitive : GoldCommonSourceTable.Primitive allocated.parameters) {key : Input}
      (read : ProgramFirstStreamRead.First (OracleProgram.bind attacker verify) world key)
      (limit : ℕ) (after : (run attacker world).run.2.length ≤ read.position)
      (tested : NativeFinalNoNearbyColumns.event dummy allocated primitive limit OracleProgramMachine.step
        (runPrefix read.position (OracleProgram.bind attacker verify) world).run world) :
      read.position ∈ verifierColumnPositions attacker verify allocated world := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨after, (List.getElem?_eq_some_iff.mp read.outputAt).1⟩, ?_⟩
  cases selected : SingleOpeningProfileColumnExposure.select allocated OracleProgramMachine.step
      (runPrefix read.position (OracleProgram.bind attacker verify) world).run with
  | some decoded => simp only [Option.isSome_some]
  | none => simp only [NativeFinalNoNearbyColumns.event, selected] at tested

/-- The first-read witnesses and confinement tests suffice to classify a
marked pair at handoff, independently of how its receipts were obtained. -/
theorem marked_pair_at_handoff {A B : Type} (attacker : Program A) (verify : A → Program B)
    (world : World) (dummy : Digest) (marker : TranscriptFrame.Frame)
    (allocated : Context) (primitive : GoldCommonSourceTable.Primitive allocated.parameters)
    {early late : Input}
    (first : ProgramFirstStreamRead.First (OracleProgram.bind attacker verify) world early)
    (second : ProgramFirstStreamRead.First (OracleProgram.bind attacker verify) world late)
    (leftLimit rightLimit : ℕ) (ordered : first.position < second.position)
    (marked : NativeFirstIndexSelector.selectMarked marker late = some early)
    (firstTest : NativeFinalNoNearbyColumns.event dummy allocated primitive leftLimit OracleProgramMachine.step
      (runPrefix first.position (OracleProgram.bind attacker verify) world).run world)
    (secondTest : NativeFinalNoNearbyColumns.event dummy allocated primitive rightLimit OracleProgramMachine.step
      (runPrefix second.position (OracleProgram.bind attacker verify) world).run world) :
    AttackerMarkedPair attacker verify marker dummy allocated primitive leftLimit rightLimit world ∨
      AttackerVerifierPair attacker verify dummy allocated primitive leftLimit rightLimit world ∨
      VerifierPair attacker verify dummy allocated primitive leftLimit rightLimit world := by
  by_cases beforeSecond : second.position < (run attacker world).run.2.length
  · exact Or.inl ⟨first.position, second.position, early, late, ordered, beforeSecond,
      first.selected, second.selected, marked, firstTest, secondTest⟩
  have secondMember := tested_verifier_position attacker verify world dummy allocated primitive second rightLimit (Nat.le_of_not_gt beforeSecond) secondTest
  by_cases beforeFirst : first.position < (run attacker world).run.2.length
  · exact Or.inr (Or.inl ⟨first.position, beforeFirst, second.position, secondMember, ordered, firstTest, secondTest⟩)
  have firstMember := tested_verifier_position attacker verify world dummy allocated primitive first leftLimit (Nat.le_of_not_gt beforeFirst) firstTest
  exact Or.inr (Or.inr ⟨first.position, firstMember, second.position, secondMember, ordered, firstTest, secondTest⟩)

theorem accepted_marked_pair_cases {A B LeftMemory RightMemory : Type}
    (attacker : Program A) (verify : A → Program B) (world : World) (dummy : Digest)
    (marker : TranscriptFrame.Frame) (allocated : Context) (primitive : GoldCommonSourceTable.Primitive allocated.parameters)
    {left right : Context} {early late : Input}
    (first : NativeFinalPairedAvailability.AtCut (OracleProgram.bind attacker verify) dummy world left early)
    (second : NativeFinalPairedAvailability.AtCut (OracleProgram.bind attacker verify) dummy world right late)
    (a : NativeFinalPairedAvailability.AcceptedReceipt (Memory := LeftMemory)
      (OracleProgram.bind attacker verify) world left early)
    (b : NativeFinalPairedAvailability.AcceptedReceipt (Memory := RightMemory)
      (OracleProgram.bind attacker verify) world right late)
    (leftParameters : left.parameters = allocated.parameters)
    (rightParameters : right.parameters = allocated.parameters)
    (leftLimit rightLimit : ℕ)
    (leftFits : (NativeFinalNoNearbyColumns.nativeHits dummy left a.origin.primitive first.decoded first.source
      a.receipt.state).card ≤ leftLimit)
    (rightFits : (NativeFinalNoNearbyColumns.nativeHits dummy right b.origin.primitive second.decoded second.source
      b.receipt.state).card ≤ rightLimit)
    (ordered : first.read.position < second.read.position)
    (marked : NativeFirstIndexSelector.selectMarked marker late = some early)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy (run (OracleProgram.bind attacker verify) world).run.2)) :
    AttackerMarkedPair attacker verify marker dummy allocated primitive leftLimit rightLimit world ∨
      AttackerVerifierPair attacker verify dummy allocated primitive leftLimit rightLimit world ∨
      VerifierPair attacker verify dummy allocated primitive leftLimit rightLimit world := by
  have firstTest := (NativeFinalNoNearbyColumns.event_congr _ world dummy left allocated leftParameters
    a.origin.primitive primitive leftLimit).mp (NativeFinalNoNearbyColumns.accepted_matching_event first a leftLimit leftFits safe)
  have secondTest := (NativeFinalNoNearbyColumns.event_congr _ world dummy right allocated rightParameters
    b.origin.primitive primitive rightLimit).mp (NativeFinalNoNearbyColumns.accepted_matching_event second b rightLimit rightFits safe)
  exact marked_pair_at_handoff attacker verify world dummy marker allocated primitive first.read second.read
    leftLimit rightLimit ordered marked firstTest secondTest


end

theorem private_prefix_pair_work {B : Type} (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input) (tape : PrivateCoinReplay.Tape)
    (fuel : ℕ) (state : PrivateCoinByteMachine.State) (verify : PrivateCoinByteMachine.State → Program B)
    (left right cap : ℕ) (total : left + right ≤ 39)
    (bounded : ∀ world,
      (verifierColumnPositions (PrivateCoinByteMachine.take code publicData tape fuel state) verify ctx world).card ≤ cap) :
    let attacker := PrivateCoinByteMachine.take code publicData tape fuel state
    law {world | AttackerVerifierPair attacker verify dummy ctx primitive left right world} ≤
      ∫⁻ world, ((run attacker world).run.1.work : ENNReal) * ((cap : ENNReal) * ((1 : ENNReal)/2^191)) ∂law := by
  dsimp only
  apply (attacker_verifier_pair_bytes _ verify dummy ctx primitive size quota left right cap total bounded).trans
  apply lintegral_mono
  intro world
  exact mul_le_mul' (Nat.cast_le.mpr (ByteScalarLogWork.private_prefix_bytes code publicData tape fuel state world)) le_rfl

theorem private_pair_prefix_expected {B : Type} (coins : Measure PrivateCoinReplay.Tape)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (fuel : ℕ)
    (verify : PrivateCoinByteMachine.State → Program B) (left right cap : ℕ) (total : left + right ≤ 39)
    (bounded : ∀ tape world, (verifierColumnPositions
      (InterpreterScalarLifetime.privateProgram code publicData tape privateData fuel) verify ctx world).card ≤ cap) :
    (coins.prod law) {execution | AttackerVerifierPair
      (InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel)
      verify dummy ctx primitive left right execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * ((cap : ENNReal) * ((1 : ENNReal)/2^191)) := by
  let coefficient : ENNReal := (cap : ENNReal) * ((1 : ENNReal)/2^191)
  let attacker := fun tape => InterpreterScalarLifetime.privateProgram code publicData tape privateData fuel
  let sectionEvent := fun values : Fin fuel → InputIndexedOracle.Byte => {world |
    AttackerVerifierPair (attacker (PrivateCoinProgramPrefix.restore fuel values)) verify dummy ctx primitive left right world}
  have same (tape : PrivateCoinReplay.Tape) :
      attacker (PrivateCoinProgramPrefix.restore fuel (PrivateCoinProgramPrefix.select fuel tape)) = attacker tape :=
    PrivateCoinProgramPrefix.selected_program code publicData privateData fuel tape
  change (coins.prod law) {execution | AttackerVerifierPair (attacker execution.1) verify dummy ctx primitive left right execution.2} ≤ _
  rw [show {execution : PrivateCoinReplay.Tape × World | AttackerVerifierPair (attacker execution.1)
      verify dummy ctx primitive left right execution.2} =
      {execution | execution.2 ∈ sectionEvent (PrivateCoinProgramPrefix.select fuel execution.1)} by
    ext execution
    simp only [sectionEvent, Set.mem_ofPred_eq, same]]
  apply (CountableCoinOuterBound.bound coins _ (PrivateCoinProgramPrefix.select_measurable fuel) sectionEvent
    (fun tape => ∫⁻ world, PrivateCoinByteWork.lifetimeWork code publicData privateData (tape, world) * coefficient ∂law) ?_).trans
  · calc
      _ = ∫⁻ execution, PrivateCoinByteWork.lifetimeWork code publicData privateData execution * coefficient ∂coins.prod law :=
        (lintegral_prod _ ((PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData).mul_const _).aemeasurable).symm
      _ = _ := lintegral_mul_const _ (PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData)
      _ ≤ _ := le_rfl
  · intro tape
    dsimp only [sectionEvent]
    rw [same]
    apply (private_prefix_pair_work dummy ctx primitive size quota code publicData tape fuel
      (PrivateCoinByteMachine.initialise code privateData) verify left right cap total (bounded tape)).trans
    apply lintegral_mono
    intro world
    apply mul_le_mul' ?_ le_rfl
    exact le_iSup (fun index => PrivateCoinByteWork.prefixWork code publicData privateData index (tape, world)) fuel

theorem private_pair_stopped_expected {B : Type} (coins : Measure PrivateCoinReplay.Tape)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (verify : PrivateCoinByteMachine.State → Program B)
    (left right cap : ℕ) (total : left + right ≤ 39)
    (bounded : ∀ fuel tape world, (verifierColumnPositions
      (InterpreterScalarLifetime.privateProgram code publicData tape privateData fuel) verify ctx world).card ≤ cap) :
    (coins.prod law) {execution | ∃ fuel stop,
      let attacker := InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel
      (run attacker execution.2).run.1.machine.stopped = some stop ∧
        AttackerVerifierPair attacker verify dummy ctx primitive left right execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * ((cap : ENNReal) * ((1 : ENNReal)/2^191)) := by
  let attacker := fun fuel tape => InterpreterScalarLifetime.privateProgram code publicData tape privateData fuel
  let events := fun fuel => {execution : PrivateCoinReplay.Tape × World | ∃ stop,
    (run (attacker fuel execution.1) execution.2).run.1.machine.stopped = some stop ∧
      AttackerVerifierPair (attacker fuel execution.1) verify dummy ctx primitive left right execution.2}
  have growing : Monotone events := by
    intro first later ordered execution occurred
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le ordered
    obtain ⟨stop, halted, paired⟩ := occurred
    let early := attacker first execution.1
    let finish := PrivateCoinByteMachine.take code publicData execution.1 extra
    let final := attacker (first + extra) execution.1
    have extended : final = OracleProgram.bind early finish :=
      PrivateCoinByteMachine.take_resume code publicData execution.1 first extra _
    have stopped : finish (run early execution.2).run.1 = .pure (run early execution.2).run.1 :=
      PrivateCoinByteMachine.stopped_take code publicData execution.1 extra _ stop halted
    have full : (run final execution.2).run = (run early execution.2).run := by
      rw [extended, OracleProgram.run_bind, ObservationReplay.run_bind, stopped]
      simp only [run, CanonicalTranscriptSampler.run_pure, List.append_nil]
      rfl
    refine ⟨stop, ?_, ?_⟩
    · change (run final execution.2).run.1.machine.stopped = some stop
      rw [full]
      exact halted
    · let oldCombined := OracleProgram.bind early verify
      let newCombined := OracleProgram.bind final verify
      have combined : newCombined = OracleProgram.bind early (fun state => OracleProgram.bind (finish state) verify) := by
        unfold newCombined
        rw [extended, NativeProgramComposition.bind_assoc]
      have sameLog : (run newCombined execution.2).run.2 = (run oldCombined execution.2).run.2 := by
        simp only [newCombined, oldCombined, OracleProgram.run_bind, ObservationReplay.run_bind, full]
      have observed (position : ℕ) : ProgramContinuationPrefix.observed newCombined execution.2 position =
          ProgramContinuationPrefix.observed oldCombined execution.2 position := by
        rw [combined]
        apply ProgramContinuationPrefix.observed_bind_congr
        rw [stopped]
        rfl
      have log (position : ℕ) : (runPrefix position newCombined execution.2).run.2 =
          (runPrefix position oldCombined execution.2).run.2 := by
        have same := congrArg Prod.snd (observed position)
        exact same
      have select (position : ℕ) : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step
          (runPrefix position newCombined execution.2).run =
          SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step
            (runPrefix position oldCombined execution.2).run := by
        unfold SingleOpeningProfileColumnExposure.select
        rw [ProgramContinuationPrefix.firstRead_observed _ _ _ _ (observed position)]
      have positions : verifierColumnPositions final verify ctx execution.2 =
          verifierColumnPositions early verify ctx execution.2 := by
        unfold verifierColumnPositions
        change (Finset.Ico (run final execution.2).run.2.length (run newCombined execution.2).run.2.length).filter
            (fun position => (SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step
              (runPrefix position newCombined execution.2).run).isSome = true) =
          (Finset.Ico (run early execution.2).run.2.length (run oldCombined execution.2).run.2.length).filter
            (fun position => (SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step
              (runPrefix position oldCombined execution.2).run).isSome = true)
        simp only [full, sameLog, select]
      obtain ⟨firstRead, before, laterRead, member, orderedReads, firstTest, secondTest⟩ := paired
      change AttackerVerifierPair final verify dummy ctx primitive left right execution.2
      refine ⟨firstRead, ?_, laterRead, ?_, orderedReads, ?_, ?_⟩
      · simpa only [full] using before
      · simpa only [positions] using member
      · change NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step
          (runPrefix firstRead newCombined execution.2).run execution.2
        simpa only [NativeFinalNoNearbyColumns.event, select, log] using firstTest
      · change NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step
          (runPrefix laterRead newCombined execution.2).run execution.2
        simpa only [NativeFinalNoNearbyColumns.event, select, log] using secondTest
  have union : {execution : PrivateCoinReplay.Tape × World | ∃ fuel stop,
      (run (attacker fuel execution.1) execution.2).run.1.machine.stopped = some stop ∧
        AttackerVerifierPair (attacker fuel execution.1) verify dummy ctx primitive left right execution.2} =
      ⋃ fuel, events fuel := by ext execution; simp [events]
  change (coins.prod law) {execution | ∃ fuel stop,
    (run (attacker fuel execution.1) execution.2).run.1.machine.stopped = some stop ∧
      AttackerVerifierPair (attacker fuel execution.1) verify dummy ctx primitive left right execution.2} ≤ _
  rw [union, growing.measure_iUnion]
  apply iSup_le
  intro fuel
  refine (measure_mono (s := events fuel) ?_).trans
    (private_pair_prefix_expected coins dummy ctx primitive size quota code publicData privateData fuel
      verify left right cap total (bounded fuel))
  rintro execution ⟨_, _, paired⟩
  exact paired

theorem verifierColumnPositions_card_le {A B : Type} (program : Program A) (next : A → Program B)
    (ctx : Context) (world : World) (keys : Finset Input)
    (covered : ∀ position input offset bytes,
      position ∈ verifierColumnPositions program next ctx world →
      CausalStreamExposure.firstRead OracleProgramMachine.step
        (runPrefix position (OracleProgram.bind program next) world).run = some input →
      NativeTranscript.Observation.output input offset bytes ∈
        (run (next (run program world).run.1) world).run.2 → input ∈ keys) :
    (verifierColumnPositions program next ctx world).card ≤ keys.card := by
  classical
  let combined := OracleProgram.bind program next
  let key := fun position =>
    (CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position combined world).run).getD []
  refine Finset.card_le_card_of_injOn key ?_ ?_
  · intro position member
    obtain ⟨input, first, _, _⟩ := verifierColumnPositions_key program next ctx world member
    obtain ⟨read, readAt⟩ := ProgramStreamReadCoverage.first combined world position input first
    have range := (Finset.mem_Ico.mp (Finset.mem_filter.mp member).1).1
    have observed := read.outputAt
    change (run combined world).run.2[read.position]? = _ at observed
    rw [readAt, OracleProgram.run_bind, ObservationReplay.run_bind, List.getElem?_append_right range] at observed
    have listed := covered position input read.offset _ member first (List.mem_of_getElem? observed)
    change CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position combined world).run =
      some input at first
    change key position ∈ keys
    simpa only [key, first, Option.getD_some] using listed
  · intro left leftMem right rightMem equal
    obtain ⟨input, leftRead, _, unique⟩ := verifierColumnPositions_key program next ctx world leftMem
    obtain ⟨other, rightRead, _, _⟩ := verifierColumnPositions_key program next ctx world rightMem
    change CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix left combined world).run =
      some input at leftRead
    change CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix right combined world).run =
      some other at rightRead
    have same : input = other := by simpa only [key, leftRead, rightRead, Option.getD_some] using equal
    exact (unique right (same ▸ rightRead)).symm

theorem verifierColumnPositions_eq_empty {A B : Type} (program : Program A) (next : A → Program B)
    (ctx : Context) (world : World)
    (quiet : ∀ input offset bytes, NativeTranscript.Observation.output input offset bytes ∉
      (run (next (run program world).run.1) world).run.2) :
    verifierColumnPositions program next ctx world = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro position member
  obtain ⟨input, first, _, _⟩ := verifierColumnPositions_key program next ctx world member
  obtain ⟨read, readAt⟩ := ProgramStreamReadCoverage.first (OracleProgram.bind program next) world position input first
  have range := (Finset.mem_Ico.mp (Finset.mem_filter.mp member).1).1
  have observed := read.outputAt
  rw [readAt, OracleProgram.run_bind, ObservationReplay.run_bind, List.getElem?_append_right range] at observed
  exact quiet input read.offset _ (List.mem_of_getElem? observed)

theorem verifierColumnPositions_worker_pool {A Memory : Type} {count : ℕ}
    (program : Program A) (ctx : Context) (world : World)
    (choose : A → HashWorkerPool.Workers Input Digest count → Memory →
      Program (Option (Fin count) × Memory))
    (quiet : ∀ state workers memory current input offset bytes,
      NativeTranscript.Observation.output input offset bytes ∉ (run (choose state workers memory) current).run.2)
    (fuel : ℕ) (workers : A → HashWorkerPool.Workers Input Digest count) (memory : A → Memory) :
    verifierColumnPositions program
      (fun state => CausalHashWorkerPool.program (choose state) fuel (workers state) (memory state)) ctx world = ∅ := by
  apply verifierColumnPositions_eq_empty
  exact CausalHashWorkerPool.output_free _ (quiet (run program world).run.1) fuel _ _ world

theorem verifier_first_columns {A B : Type} (program : Program A) (next : A → Program B)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (limit : ℕ) (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (quota : ctx.parameters.queries.val = 128) :
    law {world | ∃ position, (run program world).run.2.length ≤ position ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step
        (runPrefix position (OracleProgram.bind program next) world).run world} ≤
      ∫⁻ world, ((verifierColumnPositions program next ctx world).card : ENNReal) * rate limit ∂law := by
  apply (verifier_first_lifetime program next dummy ctx primitive limit size quota).trans
  apply lintegral_mono
  intro world
  let combined := OracleProgram.bind program next
  let first := (run program world).run.2.length
  let last := (run combined world).run.2.length
  let charge := fun position => if first ≤ position then score ctx limit (runPrefix position combined world).run else 0
  change (∑' position, charge position) ≤ _
  have absent (position : ℕ) (outside : position ∉ Finset.Ico first last) : charge position = 0 := by
    by_cases after : first ≤ position
    · have finished : last ≤ position := Nat.le_of_not_gt fun earlier =>
        outside (Finset.mem_Ico.mpr ⟨after, earlier⟩)
      have none := ProgramObservationClock.request_after_length combined world position finished
      simp [charge, after, score, SingleOpeningProfileColumnExposure.select, CausalStreamExposure.firstRead, none]
    · simp [charge, after]
  rw [tsum_eq_sum (s := Finset.Ico first last) absent]
  calc
    _ = ∑ position ∈ Finset.Ico first last,
        if (SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step
          (runPrefix position combined world).run).isSome = true then rate limit else 0 := by
      apply Finset.sum_congr rfl
      intro position inside
      have after := (Finset.mem_Ico.mp inside).1
      simp only [charge, after, ite_true]
      unfold score
      cases SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step
        (runPrefix position combined world).run <;> simp
    _ ≤ _ := by
      rw [← Finset.sum_filter]
      simp [verifierColumnPositions, first, last, combined, nsmul_eq_mul]

theorem verifier_first_covered {A B : Type} (program : Program A) (next : A → Program B)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (limit : ℕ) (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (quota : ctx.parameters.queries.val = 128) (keys : World → Finset Input)
    (covered : ∀ world position input offset bytes,
      position ∈ verifierColumnPositions program next ctx world →
      CausalStreamExposure.firstRead OracleProgramMachine.step
        (runPrefix position (OracleProgram.bind program next) world).run = some input →
      NativeTranscript.Observation.output input offset bytes ∈
        (run (next (run program world).run.1) world).run.2 → input ∈ keys world) :
    law {world | ∃ position, (run program world).run.2.length ≤ position ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step
        (runPrefix position (OracleProgram.bind program next) world).run world} ≤
      ∫⁻ world, ((keys world).card : ENNReal) * rate limit ∂law := by
  apply (verifier_first_columns program next dummy ctx primitive limit size quota).trans
  apply lintegral_mono
  intro world
  exact mul_le_mul' (by exact_mod_cast
    verifierColumnPositions_card_le program next ctx world (keys world) (covered world)) le_rfl

theorem index_key_bound_bind {A B : Type} (program : Program A) (next : A → Program B)
    (world : World) (first later : ℕ) (before : IndexKeyBound program world first)
    (after : IndexKeyBound (next (run program world).run.1) world later) :
    IndexKeyBound (OracleProgram.bind program next) world (first + later) := by
  obtain ⟨left, leftBound, coveredLeft⟩ := before
  obtain ⟨right, rightBound, coveredRight⟩ := after
  refine ⟨left ∪ right, (Finset.card_union_le left right).trans (Nat.add_le_add leftBound rightBound), ?_⟩
  intro key offset bytes parsed observed
  rw [OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append] at observed
  exact Finset.mem_union.mpr (observed.imp (coveredLeft key offset bytes parsed) (coveredRight key offset bytes parsed))

theorem single_relation_loop_index_bound {Memory : Type}
    (tables : NativeGoldBlockCode.Tables) (query : NativeGoldPcsWire.Query) (fieldFuel : ℕ)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (workerFuel : ℕ) (world : World)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (choose work workers state) current).run.2)
    (invariant : NativeTranscript.Transcript → Prop)
    (items : List NativeGoldRelationOpenings.Item)
    (framed : ∀ item ∈ items, ∀ index parent, invariant parent →
      let call : NativeGoldRelationOpenings.Call := ⟨index, item.1.1, query, item.1.2, item.2⟩
      let ctx := call.context tables fieldFuel parent
      ∀ bound, (run (NativeGoldPcsBinding.protocol NativeGoldBlockCode.description.row
        ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed) world).run.1 = some bound →
        NativeTranscriptFraming.Framed (NativePrimeRequest.prepare bound .vector))
    (preserved : ∀ item ∈ items, ∀ index (before after : NativeGoldRelationOpenings.Progress Memory),
      invariant before.parent →
      let call : NativeGoldRelationOpenings.Call := ⟨index, item.1.1, query, item.1.2, item.2⟩
      let checked := NativeGoldPcsProgram.program (call.context tables fieldFuel before.parent)
        choose workerFuel before.memory
      NativeGoldRelationOpenings.advance before call (run checked world).run.1 = some after →
      invariant after.parent)
    (index : ℕ) (before : NativeGoldRelationOpenings.Progress Memory) (valid : invariant before.parent) :
    IndexKeyBound (NativeGoldRelationOpenings.loop tables query fieldFuel choose workerFuel index items before)
      world items.length := by
  induction items generalizing index before with
  | nil => exact index_key_bound_pure _ _ _
  | cons item rest ih =>
    let call : NativeGoldRelationOpenings.Call := ⟨index, item.1.1, query, item.1.2, item.2⟩
    let checked := NativeGoldPcsProgram.program (call.context tables fieldFuel before.parent)
      choose workerFuel before.memory
    have head := single_opening_index_keys (call.context tables fieldFuel before.parent) world
      choose workerFuel before.memory quiet (framed item List.mem_cons_self index before.parent valid)
    rw [List.length_cons, Nat.add_comm]
    change IndexKeyBound (OracleProgram.bind checked (fun outcome =>
      match NativeGoldRelationOpenings.advance before call outcome with
      | none => .pure (.stopped before call outcome)
      | some after => NativeGoldRelationOpenings.loop tables query fieldFuel choose workerFuel (index + 1) rest after))
      world (1 + rest.length)
    apply index_key_bound_bind _ _ world 1 rest.length head
    cases advanced : NativeGoldRelationOpenings.advance before call (run checked world).run.1 with
    | none =>
      exact index_key_bound_pure _ _ _
    | some after =>
      exact ih (fun item member => framed item (List.mem_cons_of_mem _ member))
        (fun item member => preserved item (List.mem_cons_of_mem _ member))
        (index + 1) after (preserved item List.mem_cons_self index before after valid advanced)

theorem batch_relation_loop_index_bound {Memory : Type}
    (tables : NativeGoldBlockCode.Tables) (query : NativePrefixCodec.Vector NativeGoldPcsWire.Query) (fieldFuel : ℕ)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (workerFuel : ℕ) (world : World)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (choose work workers state) current).run.2)
    (invariant : NativeTranscript.Transcript → Prop)
    (items : List NativeGoldNttRelationOpenings.Item)
    (framed : ∀ item ∈ items, ∀ index parent, invariant parent →
      let call : NativeGoldNttRelationOpenings.Call := ⟨index, item.1.1, query, item.1.2, item.2⟩
      let ctx := call.context tables fieldFuel parent
      ∀ bound, (run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
        ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 = some bound →
        NativeTranscriptFraming.Framed (NativePrimeRequest.prepare bound.parent .vector))
    (preserved : ∀ item ∈ items, ∀ index (before after : NativeGoldNttRelationOpenings.Progress Memory),
      invariant before.parent →
      let call : NativeGoldNttRelationOpenings.Call := ⟨index, item.1.1, query, item.1.2, item.2⟩
      let checked := NativeGoldBatchPcsProgram.program (call.context tables fieldFuel before.parent)
        choose workerFuel before.memory
      NativeGoldNttRelationOpenings.advance before call (run checked world).run.1 = some after →
      invariant after.parent)
    (index : ℕ) (before : NativeGoldNttRelationOpenings.Progress Memory) (valid : invariant before.parent) :
    IndexKeyBound (NativeGoldNttRelationOpenings.loop tables query fieldFuel choose workerFuel index items before)
      world items.length := by
  induction items generalizing index before with
  | nil => exact index_key_bound_pure _ _ _
  | cons item rest ih =>
    let call : NativeGoldNttRelationOpenings.Call := ⟨index, item.1.1, query, item.1.2, item.2⟩
    let checked := NativeGoldBatchPcsProgram.program (call.context tables fieldFuel before.parent)
      choose workerFuel before.memory
    have head := batch_opening_index_keys (call.context tables fieldFuel before.parent) world
      choose workerFuel before.memory quiet (framed item List.mem_cons_self index before.parent valid)
    rw [List.length_cons, Nat.add_comm]
    change IndexKeyBound (OracleProgram.bind checked (fun outcome =>
      match NativeGoldNttRelationOpenings.advance before call outcome with
      | none => .pure (.stopped before call outcome)
      | some after => NativeGoldNttRelationOpenings.loop tables query fieldFuel choose workerFuel (index + 1) rest after))
      world (1 + rest.length)
    apply index_key_bound_bind _ _ world 1 rest.length head
    cases advanced : NativeGoldNttRelationOpenings.advance before call (run checked world).run.1 with
    | none =>
      exact index_key_bound_pure _ _ _
    | some after =>
      exact ih (fun item member => framed item (List.mem_cons_of_mem _ member))
        (fun item member => preserved item (List.mem_cons_of_mem _ member))
        (index + 1) after (preserved item List.mem_cons_self index before after valid advanced)

theorem key_switch_extraction_index_bound {Memory : Type}
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (quiet : ∀ prepared workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (choose prepared workers state) current).run.2)
    (framed : let call : NativeGoldRelationOpenings.Call :=
        ⟨0, work.terminal.source, work.terminal.query, ctx.input.proof.extraction.value,
          ctx.input.proof.extraction.opening⟩
      let pcs := call.context ctx.tables ctx.fieldFuel work.machine.inner.state.transcript
      ∀ bound, (run (NativeGoldPcsBinding.protocol NativeGoldBlockCode.description.row
        pcs.parameters pcs.transcript pcs.root pcs.query pcs.claimed) world).run.1 = some bound →
        NativeTranscriptFraming.Framed (NativePrimeRequest.prepare bound .vector)) :
    IndexKeyBound (NativeGoldKeySwitchExtraction.openings ctx work choose memory) world 1 := by
  let call : NativeGoldRelationOpenings.Call :=
    ⟨0, work.terminal.source, work.terminal.query, ctx.input.proof.extraction.value, ctx.input.proof.extraction.opening⟩
  let before : NativeGoldRelationOpenings.Progress Memory := ⟨work.machine.inner.state.transcript, memory, []⟩
  let pcs := call.context ctx.tables ctx.fieldFuel before.parent
  let checked := NativeGoldPcsProgram.program pcs choose ctx.workerFuel memory
  have head := single_opening_index_keys pcs world choose ctx.workerFuel memory quiet framed
  change IndexKeyBound (OracleProgram.bind checked (fun outcome =>
    match NativeGoldRelationOpenings.advance before call outcome with
    | none => .pure (NativeGoldRelationOpenings.Result.stopped before call outcome)
    | some after => .pure (NativeGoldRelationOpenings.Result.done after))) world (1 + 0)
  apply index_key_bound_bind _ _ world 1 0 head
  cases NativeGoldRelationOpenings.advance before call (run checked world).run.1 <;>
    exact index_key_bound_pure _ _ _

theorem field_request_index_free (prime fuel : ℕ) (parent : NativeTranscript.Transcript)
    (mode : TypedFieldRequest.Kind) (label : Input) (count : NativeUsizeMessage.Usize)
    (fits : label.length < TranscriptFrame.lengthLimit)
    (world : World) (framed : NativeTranscriptFraming.Framed (NativePrimeRequest.prepare parent mode)) :
    IndexKeyBound (NativePrimeRequest.request prime fuel parent mode label count) world 0 := by
  refine ⟨∅, by simp, ?_⟩
  intro key offset raw parsed observed
  rw [NativePrimeRequest.request_eq_collector] at observed
  rcases NativeFieldObservationScope.request_output_key _ _ _ _ _ world key raw offset observed with
    pending | ⟨consumed, receipt⟩
  · obtain ⟨before, encoded, frames⟩ := framed
    rw [pending, NativeIndexInputView.field_parse_none _ before encoded frames label fits _ _] at parsed
    cases parsed
  · rw [receipt, NativeIndexInputView.receipt_parse_none consumed] at parsed
    cases parsed

theorem ntt_compression_index_free (shape : NativeGoldNttRelationWire.Shape) (fuel count : ℕ)
    (world : World) (before : NativeGoldNttRelationSampling.Compression)
    (framed : NativeTranscriptFraming.Framed before.parent) :
    IndexKeyBound (NativeGoldNttRelationSampling.compress shape fuel count before) world 0 := by
  induction count generalizing before with
  | zero => exact index_key_bound_pure _ _ _
  | succ remaining ih =>
    let request := NativeGoldNttRelationSampling.compressionRequest shape before.parent
    let sample := NativeGoldNttRelationSampling.sample fuel request
    have fits : request.label.length < TranscriptFrame.lengthLimit := by
      change (NativeTranscript.utf8 "packed NTT coefficient compression").length < TranscriptFrame.lengthLimit
      decide +kernel
    have prepared := NativeTranscriptFraming.of_extension framed
      (NativePrimeIndexExtension.prime_prepare before.parent .vector)
    have head : IndexKeyBound sample world 0 :=
      field_request_index_free _ fuel before.parent .vector request.label request.count fits world prepared
    change IndexKeyBound (OracleProgram.bind sample _) world (0 + 0)
    apply index_key_bound_bind _ _ world 0 0 head
    cases stepped : NativeGoldNttRelationSampling.step before request (run sample world).run.1 with
    | suspended state => exact index_key_bound_pure _ _ _
    | invalid draw => exact index_key_bound_pure _ _ _
    | next after =>
      obtain ⟨state, parent, pair, status, _, same⟩ :=
        NativeGoldNttRelationSampling.step_spec before after request (run sample world).run.1 stepped
      apply ih
      rw [same]
      exact NativeTranscriptFraming.of_extension framed
        (NativePrimeIndexExtension.prime_finished _ fuel before.parent .vector request.label request.count
          world fits state parent status)

theorem brakedown_context_index_free {Code : Type} (row : NativeBrakedownContext.RowDescription Code)
    (parameters : NativeBrakedownContext.Parameters Code) (world : World) :
    IndexKeyBound (NativeBrakedownContext.context row parameters) world 0 := by
  refine ⟨∅, by simp, ?_⟩
  intro key offset raw _ observed
  cases encoded : NativeBrakedownContext.input row parameters with
  | none =>
    rw [NativeBrakedownContext.context_failure _ _ encoded] at observed
    cases observed
  | some bytes =>
    rw [NativeBrakedownContext.context_success _ _ bytes encoded] at observed
    simp at observed

theorem shared_contexts_index_free {Code : Type} (row : NativeBrakedownContext.RowDescription Code)
    (sources : List (NativeSharedLookupParent.Oracle Code)) (world : World) :
    IndexKeyBound (NativeSharedLookupParent.contexts row sources) world 0 := by
  induction sources with
  | nil => exact index_key_bound_pure _ _ _
  | cons source rest ih =>
    unfold NativeSharedLookupParent.contexts
    apply index_key_bound_bind _ _ world 0 0 (brakedown_context_index_free row source.parameters world)
    cases (run (NativeBrakedownContext.context row source.parameters) world).run.1 with
    | none => exact index_key_bound_pure _ _ _
    | some digest =>
      exact index_key_bound_bind _ _ world 0 0 ih (index_key_bound_pure _ _ _)

theorem ntt_sampling_index_free (ctx : NativeGoldNttRelationProgram.Context) (world : World)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (width : ctx.shape.width.val ≤ 4) (polynomial : ctx.shape.polynomialSize.val ≤ 1024) :
    IndexKeyBound (NativeGoldNttRelationProgram.sampling ctx) world 0 := by
  let binding := NativeGoldNttRelationWire.binding ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations
  have prelude : IndexKeyBound binding world 0 := by
    unfold binding NativeGoldNttRelationWire.binding
    split
    · split
      · exact index_key_bound_pure _ _ _
      · apply index_key_bound_bind _ _ world 0 0 (brakedown_context_index_free NativeGoldBlockCode.description.row ctx.coefficients.parameters world)
        cases (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row ctx.coefficients.parameters) world).run.1
        · exact index_key_bound_pure _ _ _
        · apply index_key_bound_bind _ _ world 0 0 (brakedown_context_index_free NativeGoldBlockCode.description.row ctx.evaluations.parameters world)
          cases (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row ctx.evaluations.parameters) world).run.1 <;>
            exact index_key_bound_pure _ _ _
    · exact index_key_bound_pure _ _ _
  change IndexKeyBound (OracleProgram.bind binding _) world (0 + 0)
  apply index_key_bound_bind _ _ world 0 0 prelude
  cases boundAt : (run binding world).run.1 with
  | none => exact index_key_bound_pure _ _ _
  | some bound =>
    change IndexKeyBound (match NativeGoldNttRelationSampling.rowRequest ctx.shape bound with
      | none => .pure (NativeGoldNttRelationSampling.Outcome.countUnavailable bound)
      | some request => OracleProgram.bind (NativeGoldNttRelationSampling.sample ctx.fieldFuel request)
          (NativeGoldNttRelationSampling.afterRows ctx.tables ctx.shape ctx.proof ctx.fieldFuel bound request)) world 0
    cases named : NativeGoldNttRelationSampling.rowRequest ctx.shape bound with
    | none => exact index_key_bound_pure _ _ _
    | some request =>
      let sample := NativeGoldNttRelationSampling.sample ctx.fieldFuel request
      obtain ⟨before, label, _⟩ := NativeGoldNttRelationSampling.rowRequest_spec ctx.shape bound request named
      have fits : request.label.length < TranscriptFrame.lengthLimit := by rw [label]; decide +kernel
      have parent := NativeTranscriptFraming.of_extension framed
        (NativeGoldNttTranscriptExtension.binding ctx.tables ctx.parent ctx.shape ctx.coefficients
          ctx.evaluations world bound boundAt)
      have requestFramed : NativeTranscriptFraming.Framed (NativePrimeRequest.prepare request.before .vector) := by
        rw [before]
        exact NativeTranscriptFraming.of_extension parent (NativePrimeIndexExtension.prime_prepare bound.parent .vector)
      have head : IndexKeyBound sample world 0 :=
        field_request_index_free _ ctx.fieldFuel request.before .vector request.label request.count fits world requestFramed
      change IndexKeyBound (OracleProgram.bind sample _) world (0 + 0)
      apply index_key_bound_bind _ _ world 0 0 head
      cases sampled : (run sample world).run.1 with
      | suspended state => exact index_key_bound_pure _ _ _
      | finished state next =>
        let draw : NativeGoldNttRelationSampling.Draw := ⟨request, state, next⟩
        unfold NativeGoldNttRelationSampling.afterRows
        cases points : NativeGoldNttRelationData.rowPoints ctx.shape draw.values with
        | none =>
          simp only [← show draw = ⟨request, state, next⟩ from rfl, points]
          exact index_key_bound_pure _ _ _
        | some values =>
          by_cases checked : NativeGoldNttRelationData.check ctx.tables ctx.shape ctx.proof = true
          · simp only [← show draw = ⟨request, state, next⟩ from rfl, points, checked, ite_true]
            have rows := NativePrimeIndexExtension.prime_finished _ ctx.fieldFuel request.before .vector
              request.label request.count world fits state next sampled
            rw [before] at rows
            have folded := NativeGoldNttTranscriptExtension.folded next ctx.shape ctx.proof
              (NativeGoldNttRelationData.check_spec ctx.tables ctx.shape ctx.proof checked).1 width polynomial
            exact index_key_bound_bind _ _ world 0 0
              (ntt_compression_index_free ctx.shape ctx.fieldFuel _ world _
                (NativeTranscriptFraming.of_extension parent (rows.trans folded)))
              (index_key_bound_pure _ _ _)
          · simp only [← show draw = ⟨request, state, next⟩ from rfl, points, checked]
            exact index_key_bound_pure _ _ _

theorem ntt_relation_openings_index_bound {Memory : Type}
    (ctx : NativeGoldNttRelationProgram.Context) (work : NativeGoldNttRelationSampling.Prepared)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (quiet : ∀ prepared workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (choose prepared workers state) current).run.2)
    (invariant : NativeTranscript.Transcript → Prop)
    (framed : ∀ item ∈ NativeGoldNttRelationProgram.items ctx work, ∀ index parent, invariant parent →
      let call : NativeGoldNttRelationOpenings.Call :=
        ⟨index, item.1.1, work.obligations.queries, item.1.2, item.2⟩
      let pcs := call.context ctx.tables ctx.fieldFuel parent
      ∀ bound, (run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
        pcs.parameters pcs.parent pcs.root pcs.queries pcs.values) world).run.1 = some bound →
        NativeTranscriptFraming.Framed (NativePrimeRequest.prepare bound.parent .vector))
    (preserved : ∀ item ∈ NativeGoldNttRelationProgram.items ctx work,
      ∀ index (before after : NativeGoldNttRelationOpenings.Progress Memory), invariant before.parent →
      let call : NativeGoldNttRelationOpenings.Call :=
        ⟨index, item.1.1, work.obligations.queries, item.1.2, item.2⟩
      let checked := NativeGoldBatchPcsProgram.program (call.context ctx.tables ctx.fieldFuel before.parent)
        choose ctx.workerFuel before.memory
      NativeGoldNttRelationOpenings.advance before call (run checked world).run.1 = some after →
      invariant after.parent)
    (valid : invariant work.compression.parent) :
    IndexKeyBound (NativeGoldNttRelationProgram.openings ctx work choose memory) world 2 := by
  exact batch_relation_loop_index_bound ctx.tables work.obligations.queries ctx.fieldFuel choose
    ctx.workerFuel world quiet invariant (NativeGoldNttRelationProgram.items ctx work) framed preserved
    0 ⟨work.compression.parent, memory, []⟩ valid

theorem ntt_relation_program_index_bound {Memory : Type}
    (ctx : NativeGoldNttRelationProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (width : ctx.shape.width.val ≤ 4) (polynomial : ctx.shape.polynomialSize.val ≤ 1024)
    (openings : ∀ work, (run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work →
      IndexKeyBound (NativeGoldNttRelationProgram.openings ctx work choose memory) world 2) :
    IndexKeyBound (NativeGoldNttRelationProgram.program ctx choose memory) world 2 := by
  change IndexKeyBound (OracleProgram.bind (NativeGoldNttRelationProgram.sampling ctx) _) world (0 + 2)
  apply index_key_bound_bind _ _ world 0 2 (ntt_sampling_index_free ctx world framed width polynomial)
  cases reached : (run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 with
  | prepared work =>
    exact index_key_bound_bind _ _ world 2 0 (openings work reached)
      (index_key_bound_pure _ _ _)
  | _ => exact index_key_bound_pure _ _ _

theorem checked_ntt_relation_index_bound {Memory : Type}
    (ctx : NativeGoldNttRelationProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (quiet : ∀ prepared workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (choose prepared workers state) current).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (width : ctx.shape.width.val ≤ 4) (polynomial : ctx.shape.polynomialSize.val ≤ 1024)
    (coefficients : ctx.coefficients.parameters.width.val ≤ 4 ∧ ctx.coefficients.parameters.numVariables.val ≤ 21)
    (evaluations : ctx.evaluations.parameters.width.val ≤ 4 ∧ ctx.evaluations.parameters.numVariables.val ≤ 21) :
    IndexKeyBound (NativeGoldNttRelationProgram.program ctx choose memory) world 2 := by
  apply ntt_relation_program_index_bound ctx choose memory world framed width polynomial
  intro work sampled
  have origin := NativeGoldNttRelationSampling.program_origin ctx.tables ctx.parent ctx.shape
    ctx.coefficients ctx.evaluations ctx.proof ctx.fieldFuel world work sampled
  have rows := NativeGoldNttRelationData.rowPoints_spec ctx.shape work.rows.values work.points origin.2.2.2.1
  have obligations := NativeGoldNttRelationData.prepare_spec ctx.shape ctx.proof work.points
    work.compression.pairs work.obligations origin.2.2.2.2.2.2
  have count : work.obligations.queries.val.length ≤ 2^21 :=
    (obligations.1.length_eq.symm.trans rows.2.2).le.trans (width.trans (by decide +kernel : 4 ≤ 2^21))
  have small (item : NativeGoldNttRelationOpenings.Item)
      (member : item ∈ NativeGoldNttRelationProgram.items ctx work) :
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    simp only [NativeGoldNttRelationProgram.items, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact coefficients
    · exact evaluations
  refine ntt_relation_openings_index_bound ctx work choose memory world quiet NativeTranscriptFraming.Framed ?_ ?_ ?_
  · intro item member index parent valid
    dsimp only
    intro bound boundAt
    let call : NativeGoldNttRelationOpenings.Call := ⟨index, item.1.1, work.obligations.queries, item.1.2, item.2⟩
    let pcs := call.context ctx.tables ctx.fieldFuel parent
    obtain ⟨checked, digest, _, boundEq, _⟩ := NativeGoldBatchBinding.bound_origin
      NativeGoldBlockCode.description.row pcs.parameters pcs.parent pcs.root pcs.queries pcs.values world bound boundAt
    have limits := small item member
    have size := NativeGoldBatchCheckedFrames.metadata_length pcs limits.1 (limits.2.trans_lt (by decide)) checked
    have fits : 128 + (NativeGoldBatchBinding.queriesCodec.encode pcs.queries).length +
        (NativeGoldBatchBinding.valuesCodec.encode pcs.values).length < TranscriptFrame.lengthLimit :=
      size.trans_lt ((Nat.add_le_add_left (Nat.mul_le_mul_left 20466 count) 146).trans_lt
        (by decide +kernel : 146 + 20466 * 2^21 < TranscriptFrame.lengthLimit))
    rw [boundEq]
    exact NativeTranscriptFraming.of_extension valid
      ((NativeGoldBatchTranscriptExtension.bind_many pcs.parent digest pcs.root pcs.queries pcs.values fits).trans
        (NativePrimeIndexExtension.prime_prepare _ .vector))
  · intro item member index before after valid
    dsimp only
    intro advanced
    let call : NativeGoldNttRelationOpenings.Call := ⟨index, item.1.1, work.obligations.queries, item.1.2, item.2⟩
    let pcs := call.context ctx.tables ctx.fieldFuel before.parent
    let checked := NativeGoldBatchPcsProgram.program pcs choose ctx.workerFuel before.memory
    obtain ⟨prepared, completion, next, completed, accepted, same⟩ :=
      NativeGoldNttRelationOpenings.advance_spec before call (run checked world).run.1 after advanced
    have limits := small item member
    have extension := NativeGoldBatchCheckedFrames.accepted_extension pcs choose ctx.workerFuel before.memory world
      prepared completion completed next accepted limits.1 limits.2 count
    rw [same]
    exact NativeTranscriptFraming.of_extension valid extension
  · exact NativeTranscriptFraming.of_extension framed
      (NativeGoldNttTranscriptExtension.prepared ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations
        ctx.proof ctx.fieldFuel world work sampled width polynomial)

theorem pbs_ntt_loop_index_bound {Memory : Type}
    (tables : NativeGoldBlockCode.Tables) (shape : NativeGoldNttRelationWire.Shape)
    (fieldFuel : ℕ) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (workerFuel : ℕ)
    (world : World) (invariant : NativeTranscript.Transcript → Prop) (items : List NativeGoldPbsNttLoop.Item)
    (child : ∀ item ∈ items, ∀ index (before : NativeGoldPbsNttLoop.Progress Memory), invariant before.parent →
      let call : NativeGoldPbsNttLoop.Call := ⟨index, item.1.1, item.1.2, item.2⟩
      IndexKeyBound (NativeGoldNttRelationProgram.program
        (call.context tables shape fieldFuel workerFuel before.parent) choose before.memory) world 2)
    (preserved : ∀ item ∈ items, ∀ index (before after : NativeGoldPbsNttLoop.Progress Memory), invariant before.parent →
      let call : NativeGoldPbsNttLoop.Call := ⟨index, item.1.1, item.1.2, item.2⟩
      let checked := NativeGoldNttRelationProgram.program
        (call.context tables shape fieldFuel workerFuel before.parent) choose before.memory
      NativeGoldPbsNttLoop.advance before call (run checked world).run.1 = some after → invariant after.parent)
    (index : ℕ) (before : NativeGoldPbsNttLoop.Progress Memory) (valid : invariant before.parent) :
    IndexKeyBound (NativeGoldPbsNttLoop.loop tables shape fieldFuel choose workerFuel index items before)
      world (2 * items.length) := by
  induction items generalizing index before with
  | nil => exact index_key_bound_pure _ _ _
  | cons item rest ih =>
    let call : NativeGoldPbsNttLoop.Call := ⟨index, item.1.1, item.1.2, item.2⟩
    let checked := NativeGoldNttRelationProgram.program
      (call.context tables shape fieldFuel workerFuel before.parent) choose before.memory
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    change IndexKeyBound (OracleProgram.bind checked (fun outcome =>
      match NativeGoldPbsNttLoop.advance before call outcome with
      | none => .pure (.stopped before call outcome)
      | some after => NativeGoldPbsNttLoop.loop tables shape fieldFuel choose workerFuel (index + 1) rest after))
      world (2 + 2 * rest.length)
    apply index_key_bound_bind _ _ world 2 (2 * rest.length) (child item List.mem_cons_self index before valid)
    cases advanced : NativeGoldPbsNttLoop.advance before call (run checked world).run.1 with
    | none => exact index_key_bound_pure _ _ _
    | some after =>
      exact ih (fun item member => child item (List.mem_cons_of_mem _ member))
        (fun item member => preserved item (List.mem_cons_of_mem _ member))
        (index + 1) after (preserved item List.mem_cons_self index before after valid advanced)

theorem checked_pbs_ntt_loop_index_bound {Memory : Type}
    (tables : NativeGoldBlockCode.Tables) (shape : NativeGoldNttRelationWire.Shape)
    (fieldFuel : ℕ) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (workerFuel : ℕ)
    (world : World) (items : List NativeGoldPbsNttLoop.Item)
    (quiet : ∀ prepared workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (choose prepared workers state) current).run.2)
    (width : shape.width.val ≤ 4) (polynomial : shape.polynomialSize.val ≤ 1024)
    (small : ∀ item ∈ items,
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21))
    (index : ℕ) (before : NativeGoldPbsNttLoop.Progress Memory)
    (framed : NativeTranscriptFraming.Framed before.parent) :
    IndexKeyBound (NativeGoldPbsNttLoop.loop tables shape fieldFuel choose workerFuel index items before)
      world (2 * items.length) := by
  apply pbs_ntt_loop_index_bound tables shape fieldFuel choose workerFuel world
    NativeTranscriptFraming.Framed items ?_ ?_ index before framed
  · intro item member position current valid
    exact checked_ntt_relation_index_bound
      ((⟨position, item.1.1, item.1.2, item.2⟩ : NativeGoldPbsNttLoop.Call).context
        tables shape fieldFuel workerFuel current.parent) choose current.memory world quiet valid width polynomial
      (small item member).1 (small item member).2
  · intro item member position current after valid
    dsimp only
    intro advanced
    let call : NativeGoldPbsNttLoop.Call := ⟨position, item.1.1, item.1.2, item.2⟩
    let ctx := call.context tables shape fieldFuel workerFuel current.parent
    let checked := NativeGoldNttRelationProgram.program ctx choose current.memory
    obtain ⟨work, completion, completed, same⟩ :=
      NativeGoldPbsNttLoop.advance_spec current call (run checked world).run.1 after advanced
    have extension := NativeGoldNttFullExtension.program ctx choose current.memory world work completion completed
      width polynomial (small item member).1 (small item member).2
    rw [same]
    exact NativeTranscriptFraming.of_extension valid extension

theorem protocol_pbs_ntt_index_bound {Memory : Type}
    (bundle : NativeGoldRoleConstruction.Bundle)
    (proof : NativeGoldClassicalPbsEntry.Proof NativeGoldNttRelationWire.Proof NativeGoldRadixProgram.Proof)
    (runtime : NativeGoldClassicalPbsEntry.Runtime) (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (world : World)
    (shape : NativeGoldNttRelationWire.Shape) (before : NativeGoldPbsNttLoop.Progress Memory)
    (constructed : NativeGoldNttRelationWire.construct runtime.tables (NativeGoldPbsPrefixMarker.roles bundle 0) 1024 = some shape)
    (quiet : ∀ prepared workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (batch prepared workers state) current).run.2)
    (small : ∀ index : Fin 4, (bundle.specification.roles index).width.val ≤ 4 ∧
      (bundle.specification.roles index).numVariables.val ≤ 21)
    (framed : NativeTranscriptFraming.Framed before.parent) :
    IndexKeyBound (NativeGoldPbsNttLoop.loop runtime.tables shape runtime.fieldFuel batch runtime.workerFuel 0
      (NativeGoldPbsPrefixMarker.nttItems bundle proof) before) world (2 * proof.payload.ntt.val.length) := by
  let items := NativeGoldPbsPrefixMarker.nttItems bundle proof
  have native := NativeGoldNttRelationWire.construct_spec runtime.tables (NativeGoldPbsPrefixMarker.roles bundle 0)
    1024 shape constructed
  have itemBounds (item : NativeGoldPbsNttLoop.Item) (member : item ∈ items) :
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21) := by
    have pair := List.of_mem_zip (List.of_mem_zip member).1
    obtain ⟨first, _, firstAt⟩ := List.mem_map.mp pair.1
    obtain ⟨second, _, secondAt⟩ := List.mem_map.mp pair.2
    constructor
    · rw [← firstAt]
      exact NativeGoldPbsPrefixMarker.role_bounds bundle small 0
    · rw [← secondAt]
      exact NativeGoldPbsPrefixMarker.role_bounds bundle small 1
  obtain ⟨keys, size, covered⟩ := checked_pbs_ntt_loop_index_bound runtime.tables shape runtime.fieldFuel
    batch runtime.workerFuel world items quiet
    (by rw [native.2.1]; exact (NativeGoldPbsPrefixMarker.role_bounds bundle small 0).1)
    (by rw [native.1]; decide +kernel) itemBounds 0 before framed
  have count : items.length ≤ proof.payload.ntt.val.length := by
    change (NativeGoldPbsPrefixMarker.nttItems bundle proof).length ≤ _
    unfold NativeGoldPbsPrefixMarker.nttItems
    rw [List.length_zip]
    exact Nat.min_le_right _ _
  exact ⟨keys, size.trans (Nat.mul_le_mul_left 2 count), covered⟩

theorem protocol_pbs_ntt_index_bound_258 {Memory : Type}
    (bundle : NativeGoldRoleConstruction.Bundle)
    (proof : NativeGoldClassicalPbsEntry.Proof NativeGoldNttRelationWire.Proof NativeGoldRadixProgram.Proof)
    (runtime : NativeGoldClassicalPbsEntry.Runtime) (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (world : World)
    (shape : NativeGoldNttRelationWire.Shape) (before : NativeGoldPbsNttLoop.Progress Memory)
    (constructed : NativeGoldNttRelationWire.construct runtime.tables (NativeGoldPbsPrefixMarker.roles bundle 0) 1024 = some shape)
    (quiet : ∀ prepared workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (batch prepared workers state) current).run.2)
    (small : ∀ index : Fin 4, (bundle.specification.roles index).width.val ≤ 4 ∧
      (bundle.specification.roles index).numVariables.val ≤ 21)
    (framed : NativeTranscriptFraming.Framed before.parent)
    (config : NativeGoldPbsSetupWire.Config) (length digits : NativeUsizeMessage.Usize)
    (decomposition : NativeGoldPbsValidation.decomposition config = some (length, digits))
    (childCount : proof.payload.ntt.val.length = 2 * digits.val + 1) :
    IndexKeyBound (NativeGoldPbsNttLoop.loop runtime.tables shape runtime.fieldFuel batch runtime.workerFuel 0
      (NativeGoldPbsPrefixMarker.nttItems bundle proof) before) world 258 := by
  obtain ⟨keys, size, covered⟩ :=
    protocol_pbs_ntt_index_bound bundle proof runtime batch world shape before constructed quiet small framed
  have count := (NativeGoldPbsValidation.decomposition_spec config length digits decomposition).2
  obtain ⟨_, _, _, digitCap⟩ := NativeGoldPbsDigits.count_spec config.brBits length config.repetitions digits count
  exact ⟨keys, by omega, covered⟩

theorem radix_binding_index_free (parent : NativeTranscript.Transcript)
    (input : NativeGoldRadixBinding.Input) (world : World) :
    IndexKeyBound (NativeGoldRadixBinding.binding parent input) world 0 := by
  unfold NativeGoldRadixBinding.binding
  dsimp only
  split
  · exact index_key_bound_pure _ _ _
  · let row := NativeGoldBlockCode.description.row
    let sources := NativeGoldRadixBinding.originalSources input
    apply index_key_bound_bind _ _ world 0 0 (shared_contexts_index_free row sources world)
    cases (run (NativeSharedLookupParent.contexts row sources) world).run.1 with
    | none => exact index_key_bound_pure _ _ _
    | some keys =>
      dsimp only
      split
      · apply index_key_bound_bind _ _ world 0 0 (brakedown_context_index_free row input.borrow world)
        cases (run (NativeBrakedownContext.context row input.borrow) world).run.1 with
        | none => exact index_key_bound_pure _ _ _
        | some borrow =>
          apply index_key_bound_bind _ _ world 0 0 (brakedown_context_index_free row input.helper world)
          cases (run (NativeBrakedownContext.context row input.helper) world).run.1 <;>
            exact index_key_bound_pure _ _ _
      · exact index_key_bound_pure _ _ _

theorem lookup_source_claims_index_free {Memory : Type}
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (prepared : NativeGoldLookupVerification.Prepared Memory) (world : World) :
    IndexKeyBound (NativeGoldLookupVerification.sourceProgram ctx prepared) world 0 := by
  let row := NativeGoldBlockCode.description.row
  let claims := NativeSharedSourceClaims.loop row ctx.registry ctx.requests prepared.query ctx.proof.sources
  have bounded (slots : List (Fin ctx.registry.val.length)) (before : NativeSharedSourceClaims.Progress) :
      IndexKeyBound (claims slots before) world 0 := by
    induction slots generalizing before with
    | nil => exact index_key_bound_pure _ _ _
    | cons slot rest ih =>
      let step := NativeSharedSourceClaims.step row ctx.registry ctx.requests prepared.query ctx.proof.sources slot before
      have first : IndexKeyBound step world 0 := by
        unfold step NativeSharedSourceClaims.step
        split
        · exact index_key_bound_bind _ _ world 0 0
            (brakedown_context_index_free row (ctx.registry.val.get slot).parameters world)
            (index_key_bound_pure _ _ _)
        · exact index_key_bound_pure _ _ _
      change IndexKeyBound (OracleProgram.bind step _) world (0 + 0)
      apply index_key_bound_bind _ _ world 0 0 first
      cases (run step world).run.1 with
      | stopped => exact index_key_bound_pure _ _ _
      | done after => exact ih after
  exact bounded _ _

theorem field_drive_index_free (prime fuel : ℕ) (state : NativeFieldVector.State) (world : World)
    (pending : NativeIndexInputView.parse state.phase.pending.input = none) :
    IndexKeyBound (NativeFieldVector.drive prime fuel state) world 0 := by
  refine ⟨∅, by simp, ?_⟩
  intro key offset raw parsed observed
  rw [NativeFieldVector.run_drive, NativeFieldVector.driveExecute, List.mem_append] at observed
  rcases observed with trial | receipt
  · obtain ⟨_, _, same⟩ := NativeFieldObservationScope.execute_only prime fuel state world _ trial
    rw [(NativeTranscript.Observation.output.inj same).1, pending] at parsed
    cases parsed
  · unfold NativeFieldVector.finishExecute at receipt
    split at receipt
    · simp only [NativeTranscript.finishField, NativeTranscript.receipt, ObservationReplay.run_bind,
        NativeTranscript.query, WriterT.run_mk, CanonicalTranscriptSampler.run_pure, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at receipt
      rcases receipt with impossible | receipt
      · cases impossible
      rw [(NativeTranscript.Observation.output.inj receipt).1, NativeIndexInputView.receipt_parse_none] at parsed
      cases parsed
    · cases receipt

theorem scalar_prefix_index_free (state : NativeTranscript.Transcript)
    (statement : NativeScalarBatchWire.Statement) (proof : NativeScalarBatchPreflight.Proof)
    (fuel : ℕ) (world : World) (framed : NativeTranscriptFraming.Framed state)
    (statementFits : (NativeScalarBatchWire.statementCodec.encode statement).length < TranscriptFrame.lengthLimit)
    (domain : NativeScalarTranscriptExtension.RoundDomain proof) :
    IndexKeyBound (NativeScalarBatchVerifier.verifyPrefix fuel state statement proof) world 0 := by
  let Pending := fun (machine : NativeScalarBatchVerifier.Machine) =>
    match machine.control with
    | .sampling _ field => NativeIndexInputView.parse field.phase.pending.input = none
    | _ => True
  have steps (machine : NativeScalarBatchVerifier.Machine)
      (valid : NativeScalarTranscriptExtension.Preserves state machine) (pending : Pending machine) :
      IndexKeyBound (NativeScalarBatchVerifier.steps statement proof fuel machine) world 0 := by
    induction fuel generalizing machine with
    | zero => exact index_key_bound_pure _ _ _
    | succ fuel ih =>
      let tick := NativeScalarBatchVerifier.tick statement proof machine
      have nextValid : NativeScalarTranscriptExtension.Preserves state (run tick world).run.1 := by
        rw [NativeScalarBatchVerifier.run_tick]
        exact NativeScalarTranscriptExtension.tick state statement proof machine world domain valid
      have step : IndexKeyBound tick world 0 ∧ Pending (run tick world).run.1 := by
        cases control : machine.control with
        | finished claims | failed reason =>
          refine ⟨by simpa only [tick, NativeScalarBatchVerifier.tick, control] using index_key_bound_pure machine world 0, ?_⟩
          simpa only [tick, NativeScalarBatchVerifier.run_tick, NativeScalarBatchVerifier.tickExecute, control] using pending
        | ready =>
          have prepared := NativeScalarTranscriptExtension.prepare state statement proof machine domain valid
          cases trial : NativeScalarBatchVerifier.prepare statement proof machine with
          | inl stopped =>
            refine ⟨by simpa only [tick, NativeScalarBatchVerifier.tick, control, trial] using index_key_bound_pure stopped world 0, ?_⟩
            simpa only [tick, NativeScalarBatchVerifier.run_tick, NativeScalarBatchVerifier.tickExecute, control, trial, Pending]
              using (show Pending stopped from by
                unfold NativeScalarBatchVerifier.prepare at trial
                repeat' split at trial
                all_goals cases trial
                all_goals trivial)
          | inr pair =>
            obtain ⟨bound, packet⟩ := pair
            simp only [trial] at prepared
            have boundFramed := NativeTranscriptFraming.of_extension framed prepared.1
            have fieldFramed := NativeTranscriptFraming.of_extension boundFramed
              ((NativeTranscriptExtension.typed_prepare bound.state.transcript .scalar).trans
                (NativeTranscriptExtension.extension_prepare _ 3 7 (by decide +kernel)))
            obtain ⟨frames, encoded, framesValid⟩ := fieldFramed
            have field := NativeIndexInputView.field_parse_none _ frames encoded framesValid
              NativeScalarBatchWire.challengeLabel (by decide +kernel) NativeFields.goldilocksModulus 3
            constructor
            · refine ⟨∅, by simp, ?_⟩
              intro key offset raw _ observed
              rw [NativeScalarBatchVerifier.run_tick] at observed
              simp [NativeScalarBatchVerifier.tickExecute, control, trial, TypedFieldRequest.beginExecute] at observed
            · simpa only [tick, NativeScalarBatchVerifier.run_tick, NativeScalarBatchVerifier.tickExecute, control, trial, Pending]
                using (show NativeIndexInputView.parse
                  (TypedFieldRequest.beginExecute NativeFields.goldilocksModulus 3 7 bound.state.transcript
                    NativeScalarBatchWire.challengeLabel).1.phase.pending.input = none from field)
        | sampling packet field =>
          have clean : NativeIndexInputView.parse field.phase.pending.input = none := by simpa only [Pending, control] using pending
          constructor
          · unfold tick NativeScalarBatchVerifier.tick
            rw [control]
            exact index_key_bound_bind _ _ world 0 0 (field_drive_index_free _ 1 field world clean) (index_key_bound_pure _ _ _)
          · simp only [tick, NativeScalarBatchVerifier.run_tick, NativeScalarBatchVerifier.tickExecute, control,
              NativeFieldVector.driveExecute, NativeFieldVector.finishExecute]
            split
            · dsimp only
              unfold NativeScalarBatchVerifier.afterField
              split
              · trivial
              · split
                · trivial
                · dsimp only
                  split <;> trivial
            · simp only [NativeScalarBatchVerifier.afterField, Pending]
              rw [(NativeTranscriptExtension.execute_fields _ 1 field world).1]
              exact clean
      exact index_key_bound_bind _ _ world 0 0 step.1 (ih _ nextValid step.2)
  apply steps
  · exact NativeScalarTranscriptExtension.initial state statement proof statementFits
  · unfold Pending NativeScalarBatchVerifier.initial
    cases NativeScalarBatchPreflight.beginVerify state statement proof <;> trivial

theorem checked_scalar_prefix_index_free (state : NativeTranscript.Transcript)
    (statement : NativeScalarBatchWire.Statement) (proof : NativeScalarBatchPreflight.Proof)
    (fuel : ℕ) (world : World) (framed : NativeTranscriptFraming.Framed state)
    (small : NativeScalarCheckedFrameBounds.Small statement) :
    IndexKeyBound (NativeScalarBatchVerifier.verifyPrefix fuel state statement proof) world 0 := by
  cases checked : NativeScalarBatchPreflight.beginVerify state statement proof with
  | error reason =>
    let machine := NativeScalarBatchVerifier.initial state statement proof
    have terminal : ∃ error, machine.control = .failed error := by
      refine ⟨.reject reason, ?_⟩
      change (NativeScalarBatchVerifier.initial state statement proof).control = _
      rw [NativeScalarBatchVerifier.initial_failure _ _ _ _ checked]
    refine ⟨∅, by simp, ?_⟩
    intro key offset raw _ observed
    rw [NativeScalarBatchVerifier.verifyPrefix, NativeScalarBatchVerifier.run_steps,
      NativeScalarBatchVerifier.execute_terminal statement proof fuel machine world (Or.inr terminal)] at observed
    cases observed
  | ok bound =>
    have accepted := (NativeScalarBatchPreflight.beginVerify_ok_iff state bound statement proof).mp checked
    obtain ⟨_, _, counts, _⟩ := NativeScalarBatchPreflight.dimensions_success statement accepted.2.1
    exact scalar_prefix_index_free state statement proof fuel world framed
      ((NativeScalarCheckedFrameBounds.statement_size statement small counts).trans_lt
        (by decide +kernel : 18 + 30 * 2^21 < TranscriptFrame.lengthLimit))
      (NativeScalarCheckedFrameBounds.round_domain statement proof small accepted.1)

def LookupSelectionPendingClean {K : Type} (machine : NativeLookupChallenge.Machine K) : Prop :=
  match machine.control with
  | .compression field | .reciprocal _ _ _ field => NativeIndexInputView.parse field.phase.pending.input = none
  | .finished _ _ _ _ _ => True

theorem scalar_seed_pending_clean (prime degree w : ℕ) (parent : NativeTranscript.Transcript) (label : Input)
    (framed : NativeTranscriptFraming.Framed parent)
    (labelFits : label.length < TranscriptFrame.lengthLimit)
    (descriptorFits : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit) :
    NativeIndexInputView.parse (TypedFieldRequest.beginExecute prime degree w parent label).1.phase.pending.input = none := by
  obtain ⟨frames, encoded, valid⟩ := NativeTranscriptFraming.of_extension framed
    ((NativeTranscriptExtension.typed_prepare parent .scalar).trans
      (NativeTranscriptExtension.extension_prepare _ degree w descriptorFits))
  exact NativeIndexInputView.field_parse_none _ frames encoded valid label labelFits prime degree

theorem lookup_selection_tick_index_free {p degree : ℕ} {K : Type}
    [Field K] [Algebra (ZMod p) K] [DecidableEq K]
    (basis : Module.Basis (Fin degree) (ZMod p) K) (w width : ℕ) (rows : List (List (ZMod p)))
    (base : NativeTranscript.Transcript) (machine : NativeLookupChallenge.Machine K) (world : World)
    (framed : NativeTranscriptFraming.Framed base)
    (descriptor : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit)
    (valid : NativeLookupTranscriptExtension.Selection base machine)
    (pending : LookupSelectionPendingClean machine) :
    IndexKeyBound (NativeLookupChallenge.tick basis w width rows machine) world 0 ∧
      LookupSelectionPendingClean (NativeLookupChallenge.tickExecute basis w width rows machine world).1 := by
  have drive (field : NativeFieldVector.State) (clean : NativeIndexInputView.parse field.phase.pending.input = none) :
      IndexKeyBound (NativeFieldVector.drive p 1 field) world 0 :=
    field_drive_index_free p 1 field world clean
  have suspend (field next : NativeFieldVector.State)
      (clean : NativeIndexInputView.parse field.phase.pending.input = none)
      (status : (NativeFieldVector.driveExecute p 1 field world).1 = .suspended next) :
      NativeIndexInputView.parse next.phase.pending.input = none := by
    unfold NativeFieldVector.driveExecute NativeFieldVector.finishExecute at status
    by_cases complete : (NativeFieldVector.execute p 1 field world).1.remaining = 0
    · simp only [complete, ite_true] at status
      cases status
    · simp only [complete, ite_false] at status
      cases status
      rw [(NativeTranscriptExtension.execute_fields p 1 field world).1]
      exact clean
  have beginFree (transcript : NativeTranscript.Transcript) :
      IndexKeyBound (TypedFieldRequest.beginScalar p degree w transcript NativeLookupChallenge.reciprocalLabel) world 0 := by
    refine ⟨∅, by simp, ?_⟩
    intro key offset raw _ observed
    rw [TypedFieldRequest.run_beginScalar] at observed
    simp [TypedFieldRequest.beginExecute] at observed
  have restart (field next : NativeFieldVector.State) (transcript : NativeTranscript.Transcript)
      (active : NativeTranscriptExtension.StateExtends base field)
      (status : (NativeFieldVector.driveExecute p 1 field world).1 = .finished next transcript) :
      NativeIndexInputView.parse (TypedFieldRequest.beginExecute p degree w transcript
        NativeLookupChallenge.reciprocalLabel).1.phase.pending.input = none := by
    have updated := NativeTranscriptExtension.drive_status base p 1 field world active
    rw [status] at updated
    exact scalar_seed_pending_clean p degree w transcript _ (NativeTranscriptFraming.of_extension framed updated.2)
      (by decide +kernel) descriptor
  cases control : machine.control with
  | finished y r weights table transcript =>
    exact ⟨by simpa only [NativeLookupChallenge.tick, control] using index_key_bound_pure machine world 0, by
      simp only [NativeLookupChallenge.tickExecute, control, LookupSelectionPendingClean]⟩
  | compression field =>
    have clean : NativeIndexInputView.parse field.phase.pending.input = none := by
      simpa only [LookupSelectionPendingClean, control] using pending
    have active : NativeTranscriptExtension.StateExtends base field := by simpa only [control] using valid.1
    constructor
    · unfold NativeLookupChallenge.tick
      rw [control]
      apply index_key_bound_bind _ _ world 0 0 (drive field clean)
      rw [NativeFieldVector.run_drive]
      cases status : (NativeFieldVector.driveExecute p 1 field world).1 with
      | suspended => exact index_key_bound_pure _ _ _
      | finished next transcript =>
        exact index_key_bound_bind _ _ world 0 0 (beginFree transcript) (index_key_bound_pure _ _ _)
    · cases status : (NativeFieldVector.driveExecute p 1 field world).1 with
      | suspended next =>
        simpa only [NativeLookupChallenge.tickExecute, control, status, LookupSelectionPendingClean] using
          suspend field next clean status
      | finished next transcript =>
        simpa only [NativeLookupChallenge.tickExecute, control, status, LookupSelectionPendingClean] using
          restart field next transcript active status
  | reciprocal y weights table field =>
    have clean : NativeIndexInputView.parse field.phase.pending.input = none := by
      simpa only [LookupSelectionPendingClean, control] using pending
    have active : NativeTranscriptExtension.StateExtends base field := by simpa only [control] using valid.1
    constructor
    · unfold NativeLookupChallenge.tick
      rw [control]
      apply index_key_bound_bind _ _ world 0 0 (drive field clean)
      rw [NativeFieldVector.run_drive]
      cases status : (NativeFieldVector.driveExecute p 1 field world).1 with
      | suspended => exact index_key_bound_pure _ _ _
      | finished next transcript =>
        dsimp only
        split
        · exact index_key_bound_pure _ _ _
        · exact index_key_bound_bind _ _ world 0 0 (beginFree transcript) (index_key_bound_pure _ _ _)
    · cases status : (NativeFieldVector.driveExecute p 1 field world).1 with
      | suspended next =>
        simpa only [NativeLookupChallenge.tickExecute, control, status, LookupSelectionPendingClean] using
          suspend field next clean status
      | finished next transcript =>
        simp only [NativeLookupChallenge.tickExecute, control, status]
        split
        · exact True.intro
        · exact restart field next transcript active status

theorem lookup_batch_index_free {p degree : ℕ} {K : Type} [Field K] [Algebra (ZMod p) K]
    [DecidableEq K] (basis : Module.Basis (Fin degree) (ZMod p) K) (w fuel : ℕ)
    (actions : List (NativeLookupBatch.Action p)) (base : NativeTranscript.Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed base)
    (descriptor : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit) :
    IndexKeyBound (NativeLookupBatch.steps basis w fuel (NativeLookupBatch.initial actions base)) world 0 := by
  let Clean := fun (machine : NativeLookupBatch.Machine p K) =>
    match machine.control with
    | .sampling _ _ selection => LookupSelectionPendingClean selection
    | _ => True
  have bounded (machine : NativeLookupBatch.Machine p K)
      (valid : NativeLookupTranscriptExtension.Batch base machine) (pending : Clean machine) :
      IndexKeyBound (NativeLookupBatch.steps basis w fuel machine) world 0 := by
    induction fuel generalizing machine with
    | zero => exact index_key_bound_pure _ _ _
    | succ fuel ih =>
      let tick := NativeLookupBatch.tick basis w machine
      have nextValid : NativeLookupTranscriptExtension.Batch base (run tick world).run.1 := by
        rw [NativeLookupBatch.run_tick]
        exact NativeLookupTranscriptExtension.batch_tick base basis w machine world descriptor valid
      have step : IndexKeyBound tick world 0 ∧ Clean (run tick world).run.1 := by
        cases control : machine.control with
        | finished transcript =>
          constructor
          · simpa only [tick, NativeLookupBatch.tick, control] using index_key_bound_pure machine world 0
          · simpa only [tick, NativeLookupBatch.run_tick, NativeLookupBatch.tickExecute, control] using pending
        | ready todo transcript =>
          cases todo with
          | nil =>
            constructor
            · unfold tick NativeLookupBatch.tick
              rw [control]
              exact index_key_bound_pure _ _ _
            · simp only [tick, NativeLookupBatch.run_tick, NativeLookupBatch.tickExecute, control, Clean]
          | cons action rest =>
            cases action with
            | request ordinal =>
              constructor
              · unfold tick NativeLookupBatch.tick
                rw [control]
                exact index_key_bound_pure _ _ _
              · simp only [tick, NativeLookupBatch.run_tick, NativeLookupBatch.tickExecute, control, Clean]
            | sample job =>
              have extension : NativeTranscriptExtension.Extends base transcript := by simpa only [control] using valid.1
              constructor
              · refine ⟨∅, by simp, ?_⟩
                intro key offset raw _ observed
                change NativeTranscript.Observation.output key offset raw ∈ (run (NativeLookupBatch.tick basis w machine) world).run.2 at observed
                rw [NativeLookupBatch.run_tick] at observed
                simp [NativeLookupBatch.tickExecute, control, NativeLookupChallenge.initialExecute, TypedFieldRequest.beginExecute] at observed
              · simp only [tick, NativeLookupBatch.run_tick, NativeLookupBatch.tickExecute, control, Clean,
                  NativeLookupChallenge.initialExecute, LookupSelectionPendingClean]
                exact scalar_seed_pending_clean _ _ w transcript _
                  (NativeTranscriptFraming.of_extension framed extension) (by decide +kernel) descriptor
        | sampling job rest selection =>
          have selectionValid : NativeLookupTranscriptExtension.Selection base selection := by
            simpa only [control] using valid.1
          have selectionClean : LookupSelectionPendingClean selection := by simpa only [Clean, control] using pending
          have bound := lookup_selection_tick_index_free basis w job.request.width job.request.rows
            base selection world framed descriptor selectionValid selectionClean
          constructor
          · unfold tick NativeLookupBatch.tick
            rw [control]
            exact index_key_bound_bind _ _ world 0 0 bound.1 (index_key_bound_pure _ _ _)
          · rw [show tick = NativeLookupBatch.tick basis w machine from rfl, NativeLookupBatch.run_tick]
            simp only [NativeLookupBatch.tickExecute, control]
            let next := (NativeLookupChallenge.tickExecute basis w job.request.width job.request.rows selection world).1
            change Clean (NativeLookupBatch.afterSample machine job rest next)
            have nextClean : LookupSelectionPendingClean next := bound.2
            cases sampled : next.control with
            | compression field =>
              simpa only [Clean, NativeLookupBatch.afterSample, sampled, LookupSelectionPendingClean] using nextClean
            | reciprocal y weights table field =>
              simpa only [Clean, NativeLookupBatch.afterSample, sampled, LookupSelectionPendingClean] using nextClean
            | finished y r weights table transcript =>
              simp only [Clean, NativeLookupBatch.afterSample, sampled]
      exact index_key_bound_bind _ _ world 0 0 step.1 (ih _ nextValid step.2)
  exact bounded (NativeLookupBatch.initial actions base) (NativeLookupTranscriptExtension.batch_initial _ _) True.intro

theorem gold_lookup_batch_index_free (w fuel : ℕ) (actions : List NativeGoldLookupBatch.Action)
    (base : NativeTranscript.Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed base)
    (descriptor : (NativeExtensionDescriptor.descriptor 3 w).length < TranscriptFrame.lengthLimit) :
    IndexKeyBound (NativeGoldLookupBatch.steps w fuel (NativeGoldLookupBatch.initial actions base)) world 0 := by
  let basis := NativeExtensionFields.goldilocksBasis
  let initial := NativeGoldLookupBatch.initial actions base
  have bound : IndexKeyBound (NativeLookupBatch.steps basis w fuel (NativeGoldLookupBatch.project initial)) world 0 := by
    rw [NativeGoldLookupBatch.project_initial]
    exact lookup_batch_index_free basis w fuel (actions.map NativeGoldLookupBatch.projectAction) base world framed descriptor
  obtain ⟨keys, size, covered⟩ := bound
  refine ⟨keys, size, ?_⟩
  intro key offset raw parsed observed
  apply covered key offset raw parsed
  rw [NativeLookupBatch.run_steps]
  have same : (NativeGoldLookupBatch.execute w fuel initial world).2 =
      (NativeLookupBatch.execute basis w fuel (NativeGoldLookupBatch.project initial) world).2 :=
    congrArg Prod.snd (NativeGoldLookupBatch.project_execute w fuel initial world)
  rw [← same, ← NativeGoldLookupBatch.run_steps]
  exact observed

theorem lookup_equality_index_free {p degree count : ℕ} {K : Type} [Field K] [Algebra (ZMod p) K]
    (basis : Module.Basis (Fin degree) (ZMod p) K) (w fuel : ℕ)
    (parent : NativeTranscript.Transcript) (roots : List Digest) (fits : roots.length < 2^64)
    (world : World) (framed : NativeTranscriptFraming.Framed parent)
    (rootFits : (NativeRootMessage.encode roots fits).length < TranscriptFrame.lengthLimit)
    (descriptorFits : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit) :
    IndexKeyBound (NativeLookupEquality.request basis w count fuel parent roots fits) world 0 := by
  let Clean := fun (machine : NativeLookupEquality.Machine count K) =>
    ∀ field, machine.active = some field → NativeIndexInputView.parse field.phase.pending.input = none
  have bounded (machine : NativeLookupEquality.Machine count K)
      (valid : NativeLookupTranscriptExtension.Equality parent machine) (clean : Clean machine) :
      IndexKeyBound (NativeLookupEquality.steps basis w fuel machine) world 0 := by
    induction fuel generalizing machine with
    | zero => exact index_key_bound_pure _ _ _
    | succ fuel ih =>
      let tick := NativeLookupEquality.tick basis w machine
      have nextValid : NativeLookupTranscriptExtension.Equality parent (run tick world).run.1 := by
        rw [NativeLookupEquality.run_tick]
        exact NativeLookupTranscriptExtension.equality_tick parent basis w machine world descriptorFits valid
      have thisTick : IndexKeyBound tick world 0 ∧ Clean (run tick world).run.1 := by
        by_cases done : machine.remaining = 0
        · constructor
          · simpa only [tick, NativeLookupEquality.tick, done, ite_true] using index_key_bound_pure machine world 0
          · simpa only [tick, NativeLookupEquality.run_tick, NativeLookupEquality.tickExecute, done, ite_true] using clean
        · cases active : machine.active with
          | none =>
            have current := NativeTranscriptFraming.of_extension framed valid.1
            have fieldFramed := NativeTranscriptFraming.of_extension current
              ((NativeTranscriptExtension.typed_prepare machine.transcript .vector).trans
                (NativeTranscriptExtension.extension_prepare _ degree w descriptorFits))
            obtain ⟨frames, encoded, validFrames⟩ := fieldFramed
            have key := NativeIndexInputView.field_parse_none _ frames encoded validFrames
              NativeLookupEquality.pointLabel (by decide +kernel) p (count * degree)
            constructor
            · refine ⟨∅, by simp, ?_⟩
              intro key offset raw _ observed
              change NativeTranscript.Observation.output key offset raw ∈
                (run (NativeLookupEquality.tick basis w machine) world).run.2 at observed
              rw [NativeLookupEquality.run_tick] at observed
              simp [NativeLookupEquality.tickExecute, done, active, TypedFieldVector.beginExecute] at observed
            · intro field selected
              change (run (NativeLookupEquality.tick basis w machine) world).run.1.active = some field at selected
              rw [NativeLookupEquality.run_tick] at selected
              simp only [NativeLookupEquality.tickExecute, done, ite_false, active] at selected
              rw [← Option.some.inj selected]
              exact key
          | some field =>
            have pending := clean field active
            constructor
            · unfold tick NativeLookupEquality.tick
              rw [ite_eq_right done, active]
              refine index_key_bound_bind _ _ world 0 0 (field_drive_index_free p 1 field world pending) ?_
              cases (run (NativeFieldVector.drive p 1 field) world).run.1 <;> exact index_key_bound_pure _ _ _
            · intro next selected
              change (run (NativeLookupEquality.tick basis w machine) world).run.1.active = some next at selected
              rw [NativeLookupEquality.run_tick] at selected
              simp only [NativeLookupEquality.tickExecute, done, ite_false, active,
                NativeFieldVector.driveExecute, NativeFieldVector.finishExecute] at selected
              by_cases complete : (NativeFieldVector.execute p 1 field world).1.remaining = 0
              · simp only [complete, ite_true] at selected
                cases selected
              · simp only [complete, ite_false] at selected
                rw [← Option.some.inj selected, (NativeTranscriptExtension.execute_fields p 1 field world).1]
                exact pending
      exact index_key_bound_bind _ _ world 0 0 thisTick.1 (ih _ nextValid thisTick.2)
  apply bounded
  · exact NativeLookupTranscriptExtension.equality_initial parent roots fits rootFits
  · intro field impossible
    cases impossible

theorem lookup_prelude_index_free {count : ℕ}
    (fits : count ≤ 2^64) (requests : Fin count → NativeSharedLookupStatement.Request)
    (dimension : NativeUsizeMessage.Usize) (multiplicities : List (List NativeFieldRepresentation.GoldWord))
    (roots : List Digest) (rootFits : roots.length < 2^64) (w lookupFuel equalityFuel : ℕ)
    (transcript : NativeTranscript.Transcript) (world : World)
    (rootsFrame : (NativeRootMessage.encode roots rootFits).length < TranscriptFrame.lengthLimit)
    (descriptor : (NativeExtensionDescriptor.descriptor 3 w).length < TranscriptFrame.lengthLimit)
    (framed : NativeTranscriptFraming.Framed transcript) :
    IndexKeyBound (NativeSharedLookupPrelude.protocol fits requests dimension multiplicities roots rootFits
      w lookupFuel equalityFuel transcript) world 0 := by
  let initial := NativeGoldLookupBatch.initial (NativeGoldLookupBatch.schedule fits
    (fun i => ⟨(requests i).columns, (requests i).table, (requests i).repetitions⟩)) transcript
  have valid : NativeLookupTranscriptExtension.Batch transcript (NativeGoldLookupBatch.project initial) := by
    rw [show NativeGoldLookupBatch.project initial =
      NativeLookupBatch.initial _ transcript from NativeGoldLookupBatch.project_initial _ _]
    exact NativeLookupTranscriptExtension.batch_initial _ _
  have final := NativeLookupTranscriptExtension.batch_execute transcript NativeExtensionFields.goldilocksBasis
    w lookupFuel (NativeGoldLookupBatch.project initial) world descriptor valid
  have projected : NativeGoldLookupBatch.project (NativeGoldLookupBatch.execute w lookupFuel initial world).1 =
      (NativeLookupBatch.execute NativeExtensionFields.goldilocksBasis w lookupFuel (NativeGoldLookupBatch.project initial) world).1 :=
    congrArg Prod.fst (NativeGoldLookupBatch.project_execute w lookupFuel initial world)
  have finalFramed (state : NativeTranscript.Transcript)
      (completed : (NativeGoldLookupBatch.project (run (NativeGoldLookupBatch.steps w lookupFuel initial) world).run.1).control =
        .finished state) : NativeTranscriptFraming.Framed state := by
    rw [NativeGoldLookupBatch.run_steps, projected] at completed
    unfold NativeLookupTranscriptExtension.Batch at final
    have extension := final.1
    rw [completed] at extension
    exact NativeTranscriptFraming.of_extension framed extension
  unfold NativeSharedLookupPrelude.protocol
  apply index_key_bound_bind _ _ world 0 0 (gold_lookup_batch_index_free w lookupFuel _ transcript world framed descriptor)
  unfold NativeSharedLookupPrelude.compile
  split
  · rename_i state completed
    split
    · exact index_key_bound_pure _ _ _
    · split
      · exact index_key_bound_bind _ _ world 0 0
          (lookup_equality_index_free NativeExtensionFields.goldilocksBasis w equalityFuel state roots rootFits world
            (finalFramed state completed) rootsFrame descriptor)
          (index_key_bound_pure _ _ _)
      · exact index_key_bound_pure _ _ _
  · exact index_key_bound_pure _ _ _

theorem lookup_child_start_index_free (parent : NativeTranscript.Transcript)
    (packet : NativeLookupMultiplicityWire.Packet) (world : World)
    (framed : NativeTranscriptFraming.Framed (NativeSharedLookupChild.prepare parent packet)) :
    IndexKeyBound (NativeSharedLookupChild.start parent packet) world 0 := by
  let base := NativeSharedLookupChild.prepare parent packet
  let fork : TranscriptFrame.Frame := ⟨6, NativeSharedLookupChild.childLabel, NativeSharedLookupChild.childContext⟩
  let seedLabel := NativeTranscript.utf8 "classical child seed"
  let request : TranscriptFrame.Frame := ⟨2, seedLabel, TranscriptFrame.littleEndian 8 64⟩
  let seedKey := base.input ++ TranscriptFrame.encode fork ++ TranscriptFrame.encode request
  let seed := InputIndexedOracle.bytes world seedKey 0 64
  let response : TranscriptFrame.Frame := ⟨3, seedLabel, seed⟩
  let checkpoint : TranscriptFrame.Frame := ⟨8, NativeTranscript.utf8 "parent checkpoint", []⟩
  let checkpointKey := seedKey ++ TranscriptFrame.encode response ++ TranscriptFrame.encode checkpoint
  obtain ⟨before, encoded, valid⟩ := framed
  have forkValid : TranscriptFrame.Valid fork := by constructor <;> decide +kernel
  have requestValid : TranscriptFrame.Valid request := by
    constructor
    · decide +kernel
    · change (TranscriptFrame.littleEndian 8 64).length < _
      rw [TranscriptFrame.littleEndian_length]
      decide +kernel
  have responseValid : TranscriptFrame.Valid response := by
    constructor
    · change seedLabel.length < _
      decide +kernel
    · change (InputIndexedOracle.bytes world seedKey 0 64).length < _
      rw [InputIndexedOracle.bytes_length]
      decide +kernel
  have checkpointValid : TranscriptFrame.Valid checkpoint := by constructor <;> decide +kernel
  have seedClean : NativeIndexInputView.parse seedKey = none := by
    have validAll : ∀ frame ∈ before ++ [fork, request], TranscriptFrame.Valid frame := by
      intro frame member
      rcases List.mem_append.mp member with earlier | latest
      · exact valid frame earlier
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at latest
        rcases latest with rfl | rfl
        · exact forkValid
        · exact requestValid
    unfold seedKey
    rw [encoded, show TranscriptFrame.encodeMany before ++ TranscriptFrame.encode fork ++ TranscriptFrame.encode request =
      TranscriptFrame.encodeMany (before ++ [fork, request]) by
        simp only [SingleOpeningExposure.encodeMany_append, TranscriptFrame.encodeMany, List.append_nil, List.append_assoc]]
    rw [NativeIndexInputView.parse, TranscriptFrame.decodeAll_encodeMany _ validAll, Option.bind_some, List.reverse_append]
    change NativeIndexInputView.readFrames (request :: fork :: before.reverse) = none
    have apart : fork.kind ≠ 1 := by decide +kernel
    simp [NativeIndexInputView.readFrames, apart]
  have checkpointClean : NativeIndexInputView.parse checkpointKey = none := by
    unfold checkpointKey seedKey
    rw [encoded, show TranscriptFrame.encodeMany before ++ TranscriptFrame.encode fork ++ TranscriptFrame.encode request ++
        TranscriptFrame.encode response ++ TranscriptFrame.encode checkpoint =
        TranscriptFrame.encodeMany ((before ++ [fork, request, response]) ++ [checkpoint]) by
          simp only [SingleOpeningExposure.encodeMany_append, TranscriptFrame.encodeMany, List.append_nil, List.append_assoc]]
    apply NativeIndexInputView.parse_none_of_last_kind
    · intro frame member
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at member
      rcases member with earlier | rfl | rfl | rfl | rfl
      · exact valid frame earlier
      · exact forkValid
      · exact requestValid
      · exact responseValid
      · exact checkpointValid
    · decide +kernel
  refine ⟨∅, by simp, ?_⟩
  intro key offset raw parsed observed
  rw [NativeSharedLookupChild.run_start] at observed
  change NativeTranscript.Observation.output key offset raw ∈
    (NativeTranscript.query world seedKey 64).run.2 ++ (NativeTranscript.query world checkpointKey 64).run.2 ++
      ([.start _] ++ (NativeTranscript.query world (NativeTranscript.utf8 "HasteBoots consumed field bytes v1") 64).run.2) at observed
  simp only [NativeTranscript.query, WriterT.run_mk, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at observed
  rcases observed with earlier | middle | later
  · rw [(NativeTranscript.Observation.output.inj earlier).1, seedClean] at parsed
    cases parsed
  · rw [(NativeTranscript.Observation.output.inj middle).1, checkpointClean] at parsed
    cases parsed
  · have receipt := NativeIndexInputView.receipt_parse_none []
    rw [(NativeTranscript.Observation.output.inj later).1] at parsed
    rw [show NativeIndexInputView.parse (NativeTranscript.utf8 "HasteBoots consumed field bytes v1") = none from receipt] at parsed
    cases parsed

theorem lookup_child_launch_index_free {S B : Type} {count : ℕ}
    (fits : count ≤ 2^64) (requests : Fin count → NativeSharedLookupStatement.Request)
    (policy : NativeSharedLookupValues.Policy) (registry : List NativeLookupBindGeometry.Parameters)
    (geometry : NativeSharedLookupPreflight.Output) (proof : NativeSharedLookupProofData.Proof S B)
    (lookupFuel equalityFuel : ℕ) (parent : NativeTranscript.Transcript) (world : World)
    (framed : NativeSharedLookupValidated.checks policy registry (List.ofFn requests) geometry
        proof.helperOpenings.val.length proof.values = true →
      NativeTranscriptFraming.Framed (NativeSharedLookupChild.prepare parent proof.multiplicities))
    (rootFrame : NativeSharedLookupValidated.checks policy registry (List.ofFn requests) geometry
        proof.helperOpenings.val.length proof.values = true →
      (NativeRootMessage.encode proof.roots.val proof.roots.property).length < TranscriptFrame.lengthLimit) :
    IndexKeyBound (NativeSharedLookupChild.launch fits requests policy registry geometry proof lookupFuel equalityFuel parent)
      world 0 := by
  unfold NativeSharedLookupChild.launch NativeSharedLookupValidated.withChildState
  split
  · rename_i accepted
    apply index_key_bound_bind _ _ world 0 0 (lookup_child_start_index_free parent proof.multiplicities world (framed accepted))
    rcases started : (run (NativeSharedLookupChild.start parent proof.multiplicities) world).run.1 with ⟨state, child⟩
    have childFramed : NativeTranscriptFraming.Framed child := by
      have same : (NativeSharedLookupChild.startExecute world parent proof.multiplicities).1.2 = child := by
        have projected := congrArg Prod.snd started
        rw [NativeSharedLookupChild.run_start] at projected
        exact projected
      rw [← same]
      obtain ⟨suffix, valid, bytes⟩ := NativeForkAncestry.start_header world parent proof.multiplicities
      exact ⟨_, bytes, valid⟩
    have next := lookup_prelude_index_free fits requests geometry.geometry.1 proof.values.multiplicities
      proof.values.roots proof.roots.property 7 lookupFuel equalityFuel child world (rootFrame accepted)
      (by decide +kernel) childFramed
    exact index_key_bound_bind _ _ world 0 0 next (index_key_bound_pure _ _ _)
  · exact index_key_bound_pure _ _ _

theorem lookup_child_finish_index_free {S B : Type}
    (state : NativeSharedLookupChild.State) (proof : NativeSharedLookupProofData.Proof S B)
    (machine : NativeScalarBatchVerifier.Machine) (world : World)
    (parentFramed : NativeTranscriptFraming.Framed state.parent)
    (childFramed : NativeTranscriptFraming.Framed machine.state.transcript)
    (terminalFits : (NativeSharedLookupProofData.terminal proof).length < TranscriptFrame.lengthLimit) :
    IndexKeyBound (NativeSharedLookupBody.finish state proof machine) world 0 := by
  let child := NativeSharedLookupChild.bindTerminal machine.state.transcript proof
  let checkpoint := (NativeTranscript.absorb state.parent 8 (NativeTranscript.utf8 "parent checkpoint") []).input
  let finishKey := NativeTranscript.requestInput child (NativeTranscript.utf8 "classical child finish") 64
  have checkpointClean : NativeIndexInputView.parse checkpoint = none := by
    obtain ⟨frames, encoded, valid⟩ := parentFramed
    let last : TranscriptFrame.Frame := ⟨8, NativeTranscript.utf8 "parent checkpoint", []⟩
    change NativeIndexInputView.parse (state.parent.input ++ TranscriptFrame.encode last) = none
    rw [encoded, ← show TranscriptFrame.encodeMany (frames ++ [last]) =
      TranscriptFrame.encodeMany frames ++ TranscriptFrame.encode last from by
        simp only [SingleOpeningExposure.encodeMany_append, TranscriptFrame.encodeMany, List.append_nil]]
    apply NativeIndexInputView.parse_none_of_last_kind
    · intro frame member
      rcases List.mem_append.mp member with earlier | latest
      · exact valid frame earlier
      · cases List.mem_singleton.mp latest
        constructor <;> decide +kernel
    · decide +kernel
  have finishClean : NativeIndexInputView.parse finishKey = none := by
    obtain ⟨frames, encoded, valid⟩ := childFramed
    let terminal : TranscriptFrame.Frame := ⟨1, NativeSharedLookupChild.terminalLabel, NativeSharedLookupProofData.terminal proof⟩
    let request : TranscriptFrame.Frame := ⟨2, NativeTranscript.utf8 "classical child finish", TranscriptFrame.littleEndian 8 64⟩
    have terminalValid : TranscriptFrame.Valid terminal :=
      ⟨by change NativeSharedLookupChild.terminalLabel.length < TranscriptFrame.lengthLimit; decide +kernel, terminalFits⟩
    have requestValid : TranscriptFrame.Valid request :=
      ⟨by decide +kernel, by change (TranscriptFrame.littleEndian 8 64).length < _; simp only [TranscriptFrame.littleEndian_length]; decide +kernel⟩
    have validAll : ∀ frame ∈ frames ++ [terminal, request], TranscriptFrame.Valid frame := by
      intro frame member
      rcases List.mem_append.mp member with earlier | latest
      · exact valid frame earlier
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at latest
        rcases latest with rfl | rfl
        · exact terminalValid
        · exact requestValid
    change NativeIndexInputView.parse (machine.state.transcript.input ++ TranscriptFrame.encode terminal ++
      TranscriptFrame.encode request) = none
    rw [encoded, show TranscriptFrame.encodeMany frames ++ TranscriptFrame.encode terminal ++ TranscriptFrame.encode request =
      TranscriptFrame.encodeMany (frames ++ [terminal, request]) by
        simp only [SingleOpeningExposure.encodeMany_append, TranscriptFrame.encodeMany, List.append_nil, List.append_assoc]]
    rw [NativeIndexInputView.parse, TranscriptFrame.decodeAll_encodeMany _ validAll, Option.bind_some, List.reverse_append]
    change NativeIndexInputView.readFrames (request :: terminal :: frames.reverse) = none
    have apart : terminal.label ≠ NativeTranscript.utf8 "index domain" := by
      change NativeSharedLookupChild.terminalLabel ≠ NativeTranscript.utf8 "index domain"
      decide +kernel
    simp [NativeIndexInputView.readFrames, apart]
  refine ⟨∅, by simp, ?_⟩
  intro key offset raw parsed observed
  have queryKey (requested : Input)
      (seen : NativeTranscript.Observation.output key offset raw ∈ (NativeTranscript.query world requested 64).run.2) :
      key = requested := by
    simp only [NativeTranscript.query, WriterT.run_mk, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with impossible | output
    · cases impossible
    · exact (NativeTranscript.Observation.output.inj output).1
  unfold NativeSharedLookupBody.finish NativeSharedLookupChild.finish at observed
  rw [TypedTranscriptChild.run_finish] at observed
  simp only [TypedTranscriptChild.finishExecute] at observed
  split at observed
  · split at observed
    · split at observed
      · simp only [List.mem_append] at observed
        rcases observed with earlier | later
        · rw [queryKey checkpoint earlier, checkpointClean] at parsed
          cases parsed
        · rw [queryKey finishKey later, finishClean] at parsed
          cases parsed
      · rw [queryKey checkpoint observed, checkpointClean] at parsed
        cases parsed
    · cases observed
  · cases observed

theorem lookup_body_index_free {S B : Type} {count dimension : ℕ}
    (requests : Fin count → NativeSharedLookupStatement.Request)
    (registry : List NativeLookupBindGeometry.Parameters) (width : ℕ)
    (state : NativeSharedLookupChild.State) (ready : NativeSharedLookupPrelude.Ready dimension)
    (proof : NativeSharedLookupProofData.Proof S B) (fuel : ℕ) (world : World)
    (parentFramed : NativeTranscriptFraming.Framed state.parent)
    (scalarFramed : NativeTranscriptFraming.Framed ready.equality.transcript)
    (small : NativeScalarCheckedFrameBounds.Small ready.statement)
    (terminalFits : (NativeSharedLookupProofData.terminal proof).length < TranscriptFrame.lengthLimit) :
    IndexKeyBound (NativeSharedLookupBody.body requests registry width state ready proof fuel) world 0 := by
  let scalar := NativeScalarBatchVerifier.verifyPrefix fuel ready.equality.transcript ready.statement proof.algebra
  let machine := (run scalar world).run.1
  have scalarBound := checked_scalar_prefix_index_free ready.equality.transcript ready.statement proof.algebra fuel world
    scalarFramed small
  have lineage := NativeScalarCheckedFrameBounds.verify ready.equality.transcript ready.statement proof.algebra
    fuel world small
  have childFramed : NativeTranscriptFraming.Framed machine.state.transcript :=
    NativeTranscriptFraming.of_extension scalarFramed lineage.1
  unfold NativeSharedLookupBody.body
  apply index_key_bound_bind _ _ world 0 0 scalarBound
  change IndexKeyBound (NativeSharedLookupBody.afterScalar requests registry width state ready proof machine) world 0
  unfold NativeSharedLookupBody.afterScalar
  split
  · exact index_key_bound_pure _ _ _
  · exact index_key_bound_pure _ _ _
  · exact index_key_bound_pure _ _ _
  · split
    · exact index_key_bound_pure _ _ _
    · split
      · exact index_key_bound_pure _ _ _
      · apply index_key_bound_bind _ _ world 0 0
          (lookup_child_finish_index_free state proof machine world parentFramed childFramed terminalFits)
        split
        · exact index_key_bound_pure _ _ _
        · split <;> exact index_key_bound_pure _ _ _

theorem lookup_preflight_index_free {Code : Type} (row : NativeBrakedownContext.RowDescription Code)
    (registry : List (NativeSharedLookupParent.Oracle Code)) (helper : NativeBrakedownContext.Parameters Code)
    (parent : NativeTranscript.Transcript) (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (world : World) :
    IndexKeyBound (NativeSharedLookupParent.preflight row registry helper parent requests) world 0 := by
  have frameFree (selected : List (NativeSharedLookupParent.Oracle Code))
      (parent : NativeTranscript.Transcript) (request : NativeLookupRequestWire.Request) :
      IndexKeyBound (NativeSharedLookupParent.frame row helper selected parent request) world 0 := by
    unfold NativeSharedLookupParent.frame
    apply index_key_bound_bind _ _ world 0 0 (shared_contexts_index_free row selected world)
    cases (run (NativeSharedLookupParent.contexts row selected) world).run.1 with
    | none => exact index_key_bound_pure _ _ _
    | some sources =>
      apply index_key_bound_bind _ _ world 0 0 (brakedown_context_index_free row helper world)
      cases (run (NativeBrakedownContext.context row helper) world).run.1 with
      | none => exact index_key_bound_pure _ _ _
      | some value =>
        dsimp only
        split <;> exact index_key_bound_pure _ _ _
  have loopFree (items : List NativeLookupRequestWire.Request) (state : NativeSharedLookupPreflight.State)
      (parent : NativeTranscript.Transcript) :
      IndexKeyBound (NativeSharedLookupParent.loop row registry helper state parent items) world 0 := by
    induction items generalizing state parent with
    | nil => exact index_key_bound_pure _ _ _
    | cons request rest ih =>
      let step := NativeSharedLookupParent.step row registry helper state parent request
      have first : IndexKeyBound step world 0 := by
        unfold step NativeSharedLookupParent.step
        split
        · exact index_key_bound_pure _ _ _
        · rename_i selected _
          split
          · exact index_key_bound_pure _ _ _
          · apply index_key_bound_bind _ _ world 0 0 (frameFree selected parent request)
            cases (run (NativeSharedLookupParent.frame row helper selected parent request) world).run.1 with
            | none => exact index_key_bound_pure _ _ _
            | some next =>
              dsimp only
              split
              · split <;> exact index_key_bound_pure _ _ _
              · exact index_key_bound_pure _ _ _
      change IndexKeyBound (OracleProgram.bind step _) world (0 + 0)
      apply index_key_bound_bind _ _ world 0 0 first
      rcases (run step world).run.1 with ⟨next, result⟩
      cases result with
      | none => exact index_key_bound_pure _ _ _
      | some state => exact ih state next
  unfold NativeSharedLookupParent.preflight
  split
  · exact index_key_bound_bind _ _ world 0 0 (loopFree requests.val _ _)
      (by rcases _ : (run (NativeSharedLookupParent.loop row registry helper _ _ requests.val) world).run.1 with ⟨_, _⟩
          exact index_key_bound_pure _ _ _)
  · exact index_key_bound_pure _ _ _

theorem source_registry_index_free {Code : Type} (row : NativeBrakedownContext.RowDescription Code)
    (registry : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle Code)) (parent : NativeTranscript.Transcript)
    (world : World) :
    IndexKeyBound (NativeSourceRegistry.startRegistry row registry parent) world 0 := by
  unfold NativeSourceRegistry.startRegistry
  split
  · exact index_key_bound_pure _ _ _
  · apply index_key_bound_bind _ _ world 0 0 (shared_contexts_index_free row registry.val world)
    cases (run (NativeSharedLookupParent.contexts row registry.val) world).run.1 with
    | none => exact index_key_bound_pure _ _ _
    | some sources =>
      dsimp only
      split <;> exact index_key_bound_pure _ _ _

theorem registered_lookup_prepare_index_free {Code : Type} (row : NativeBrakedownContext.RowDescription Code)
    (registry : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle Code))
    (helper : NativeBrakedownContext.Parameters Code) (parent : NativeTranscript.Transcript)
    (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request) (world : World) :
    IndexKeyBound (NativeRegisteredLookup.prepare row registry helper parent requests) world 0 := by
  unfold NativeRegisteredLookup.prepare
  apply index_key_bound_bind _ _ world 0 0 (lookup_preflight_index_free row registry.val helper parent requests world)
  rcases (run (NativeSharedLookupParent.preflight row registry.val helper parent requests) world).run.1 with ⟨next, geometry⟩
  cases geometry with
  | none => exact index_key_bound_pure _ _ _
  | some geometry =>
    apply index_key_bound_bind _ _ world 0 0 (source_registry_index_free row registry next world)
    cases (run (NativeSourceRegistry.startRegistry row registry next) world).run.1 <;> exact index_key_bound_pure _ _ _

theorem registered_lookup_protocol_index_free {Code S B : Type}
    (row : NativeBrakedownContext.RowDescription Code)
    (registry : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle Code))
    (helper : NativeBrakedownContext.Parameters Code) (parent : NativeTranscript.Transcript)
    (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (proof : NativeSharedLookupProofData.Proof S B) (lookupFuel equalityFuel scalarFuel : ℕ) (world : World)
    (launch : ∀ next geometry metadata,
      (run (NativeRegisteredLookup.prepare row registry helper parent requests) world).run.1 =
        (next, some (geometry, metadata)) →
      IndexKeyBound (NativeSharedLookupChild.launch requests.property.le (NativeSharedLookupParent.models requests) .retain
        (registry.val.map NativeSharedLookupParent.Oracle.geometry) geometry proof lookupFuel equalityFuel next) world 0)
    (body : ∀ prepared metadata,
      (run (NativeRegisteredLookup.begin row registry helper parent requests proof lookupFuel equalityFuel) world).run.1 =
        (some prepared, metadata) →
      IndexKeyBound (NativeSharedLookupExecution.continueBody registry requests proof scalarFuel prepared) world 0) :
    IndexKeyBound (NativeRegisteredLookup.protocol row registry helper parent requests proof
      lookupFuel equalityFuel scalarFuel) world 0 := by
  have beginFree : IndexKeyBound (NativeRegisteredLookup.begin row registry helper parent requests proof
      lookupFuel equalityFuel) world 0 := by
    unfold NativeRegisteredLookup.begin
    apply index_key_bound_bind _ _ world 0 0 (registered_lookup_prepare_index_free row registry helper parent requests world)
    rcases prepared : (run (NativeRegisteredLookup.prepare row registry helper parent requests) world).run.1 with ⟨next, registration⟩
    cases registration with
    | none => exact index_key_bound_pure _ _ _
    | some value =>
      rcases value with ⟨geometry, metadata⟩
      exact index_key_bound_bind _ _ world 0 0 (launch next geometry metadata prepared) (index_key_bound_pure _ _ _)
  unfold NativeRegisteredLookup.protocol
  apply index_key_bound_bind _ _ world 0 0 beginFree
  rcases begun : (run (NativeRegisteredLookup.begin row registry helper parent requests proof lookupFuel equalityFuel) world).run.1 with
    ⟨prepared, metadata⟩
  cases prepared with
  | none => exact index_key_bound_pure _ _ _
  | some prepared =>
    exact index_key_bound_bind _ _ world 0 0 (body prepared metadata begun) (index_key_bound_pure _ _ _)

theorem checked_registered_lookup_launch_index_free {Code S B : Type}
    (row : NativeBrakedownContext.RowDescription Code)
    (registry : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle Code))
    (helper : NativeBrakedownContext.Parameters Code) (parent : NativeTranscript.Transcript)
    (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (proof : NativeSharedLookupProofData.Proof S B) (lookupFuel equalityFuel : ℕ) (world : World)
    (framed : NativeTranscriptFraming.Framed parent)
    (small : NativeLookupCheckedMessageBounds.Small requests) (count : registry.val.length ≤ 2^21)
    (budget : NativeLookupScalarCheckedFrames.repetitions requests ≤ 2^20)
    (next : NativeTranscript.Transcript) (geometry : NativeSharedLookupPreflight.Output)
    (metadata : NativeSourceRegistry.Initialized)
    (prepared : (run (NativeRegisteredLookup.prepare row registry helper parent requests) world).run.1 =
      (next, some (geometry, metadata))) :
    IndexKeyBound (NativeSharedLookupChild.launch requests.property.le (NativeSharedLookupParent.models requests) .retain
      (registry.val.map NativeSharedLookupParent.Oracle.geometry) geometry proof lookupFuel equalityFuel next) world 0 := by
  have origin := NativeRegisteredLookup.prepare_origin row registry helper parent requests world geometry metadata
    (congrArg Prod.snd prepared)
  have erased := congrArg (fun packet => packet.1.1)
    (NativeRegisteredLookup.prepare_erasure row registry helper parent requests world)
  have native : (run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.1.1 = next :=
    erased.symm.trans (congrArg Prod.fst prepared)
  have registryFits : 9 + 128 * registry.val.length < TranscriptFrame.lengthLimit :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 128 count) 9).trans_lt
      (by decide +kernel : 9 + 128 * 2^21 < TranscriptFrame.lengthLimit)
  have extension := NativeLookupParentFraming.prepared row registry helper parent requests world
    (NativeLookupCheckedMessageBounds.domain registry.val requests small) registryFits
  rw [native] at extension
  have nextFramed := NativeTranscriptFraming.of_extension framed extension
  have numeric := NativeSharedLookupParent.preflight_numeric row registry.val helper parent requests world geometry origin.2.2
  have limits := NativeSharedLookupPreflight.preflight_spec _ _ _ _ numeric
  have repetitions : geometry.repetitions.val = NativeLookupScalarCheckedFrames.repetitions requests := by
    simpa only [NativeLookupScalarCheckedFrames.repetitions, List.map_map, Function.comp_def,
      NativeLookupRequestWire.Request.toModel] using limits.repetitions
  have checkedShape (checked : NativeSharedLookupValidated.checks .retain (registry.val.map NativeSharedLookupParent.Oracle.geometry)
      (List.ofFn (NativeSharedLookupParent.models requests)) geometry proof.helperOpenings.val.length proof.values = true) :
      NativeSharedLookupProofShape.Accepted (registry.val.map NativeSharedLookupParent.Oracle.geometry)
        (requests.val.map NativeLookupRequestWire.Request.toModel) geometry proof.helperOpenings.val.length proof.values := by
    have accepted := NativeSharedLookupProofShape.check_spec _ _ _ _ _
      ((NativeSharedLookupValidated.checks_iff _ _ _ _ _ _).mp checked).1
    simpa only [NativeSharedLookupParent.models_list] using accepted
  apply lookup_child_launch_index_free _ _ _ _ _ _ _ _ _ _
  · intro checked
    exact NativeTranscriptFraming.of_extension nextFramed
      (NativeChildParentFraming.prepare next proof.multiplicities
        (NativeLookupCheckedMessageBounds.packet_domain _ requests geometry proof (checkedShape checked) small))
  · intro checked
    have rootCount : proof.roots.val.length = geometry.repetitions.val := (checkedShape checked).roots
    rw [NativeRootMessage.encode_length]
    have header := NativeUsizeMessage.encode_length (⟨proof.roots.val.length, proof.roots.property⟩ : NativeUsizeMessage.Usize)
    have cap : proof.roots.val.length ≤ 2^20 := by rw [rootCount, repetitions]; exact budget
    exact (show _ ≤ 9 + 64 * 2^20 by omega).trans_lt
      (by decide +kernel : 9 + 64 * 2^20 < TranscriptFrame.lengthLimit)

theorem checked_registered_lookup_body_index_free {Code S B : Type}
    (row : NativeBrakedownContext.RowDescription Code)
    (registry : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle Code))
    (helper : NativeBrakedownContext.Parameters Code) (parent : NativeTranscript.Transcript)
    (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (proof : NativeSharedLookupProofData.Proof S B) (lookupFuel equalityFuel scalarFuel : ℕ) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (small : NativeLookupCheckedMessageBounds.Small requests)
    (count : registry.val.length ≤ 2^21) (budget : NativeLookupScalarCheckedFrames.repetitions requests ≤ 2^20)
    (widths : ∀ source ∈ registry.val, source.parameters.width.val ≤ 4)
    (prepared : NativeSharedLookupExecution.Preparation)
    (selected : (run (NativeRegisteredLookup.begin row registry helper parent requests proof lookupFuel equalityFuel) world).run.1.1 =
      some prepared) :
    IndexKeyBound (NativeSharedLookupExecution.continueBody registry requests proof scalarFuel prepared) world 0 := by
  have erasure := congrArg Prod.fst
    (NativeRegisteredLookup.begin_erasure row registry helper parent requests proof lookupFuel equalityFuel world)
  obtain ⟨geometry, launched, rfl, _, numeric, executed⟩ := NativeSharedLookupParent.begin_spec row registry helper parent
    requests proof lookupFuel equalityFuel world prepared (erasure.symm.trans selected)
  let next := (run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.1.1
  have opened := NativeSharedLookupChild.launch_spec requests.property.le (NativeSharedLookupParent.models requests) .retain
    (registry.val.map NativeSharedLookupParent.Oracle.geometry) geometry proof lookupFuel equalityFuel next world
    launched.1 launched.2 executed
  have nativeShape : NativeSharedLookupProofShape.Accepted (registry.val.map NativeSharedLookupParent.Oracle.geometry)
      (requests.val.map NativeLookupRequestWire.Request.toModel) geometry proof.helperOpenings.val.length proof.values := by
    simpa only [NativeSharedLookupParent.models_list] using opened.2.1
  have numericList : NativeSharedLookupPreflight.preflight (registry.val.map NativeSharedLookupParent.Oracle.geometry)
      helper.geometry (requests.val.map NativeLookupRequestWire.Request.toModel) = some geometry := by
    simpa only [NativeSharedLookupParent.models_list] using numeric
  have limits := NativeSharedLookupPreflight.preflight_spec _ _ _ _ numericList
  have repetitions : geometry.repetitions.val = NativeLookupScalarCheckedFrames.repetitions requests := by
    simpa only [NativeLookupScalarCheckedFrames.repetitions, List.map_map, Function.comp_def,
      NativeLookupRequestWire.Request.toModel] using limits.repetitions
  have rootCount : proof.roots.val.length = geometry.repetitions.val := nativeShape.roots
  have rootsFit : (NativeRootMessage.encode proof.roots.val proof.roots.property).length < TranscriptFrame.lengthLimit := by
    rw [NativeRootMessage.encode_length]
    have header := NativeUsizeMessage.encode_length (⟨proof.roots.val.length, proof.roots.property⟩ : NativeUsizeMessage.Usize)
    have cap : proof.roots.val.length ≤ 2^20 := by rw [rootCount, repetitions]; exact budget
    exact (show _ ≤ 9 + 64 * 2^20 by omega).trans_lt
      (by decide +kernel : 9 + 64 * 2^20 < TranscriptFrame.lengthLimit)
  have registryFits : 9 + 128 * registry.val.length < TranscriptFrame.lengthLimit :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 128 count) 9).trans_lt
      (by decide +kernel : 9 + 128 * 2^21 < TranscriptFrame.lengthLimit)
  have nextExtension := NativeLookupParentFraming.prepared row registry helper parent requests world
    (NativeLookupCheckedMessageBounds.domain registry.val requests small) registryFits
  have parentFramed : NativeTranscriptFraming.Framed launched.1.parent := by
    rw [opened.1]
    exact NativeTranscriptFraming.of_extension framed (nextExtension.trans
      (NativeChildParentFraming.start_parent world next proof.multiplicities
        (NativeLookupCheckedMessageBounds.packet_domain _ requests geometry proof nativeShape small)))
  have scalarFramed : NativeTranscriptFraming.Framed launched.2.equality.transcript := by
    obtain ⟨suffix, valid, bytes⟩ := NativeForkAncestry.start_header world next proof.multiplicities
    exact NativeTranscriptFraming.of_extension ⟨_, bytes, valid⟩
      (NativeLookupTranscriptExtension.ready_extends requests.property.le (NativeSharedLookupParent.models requests)
        geometry.geometry.1 proof.values.multiplicities proof.values.roots proof.roots.property 7 lookupFuel equalityFuel
        _ world launched.2 opened.2.2.2 (by decide +kernel) rootsFit)
  have contract := NativeSharedLookupPrelude.protocol_contract requests.property.le (NativeSharedLookupParent.models requests)
    geometry.geometry.1 proof.values.multiplicities proof.values.roots proof.roots.property 7 lookupFuel equalityFuel
    (NativeSharedLookupChild.startExecute world next proof.multiplicities).1.2 world launched.2 opened.2.2.2
  have statementSmall : NativeScalarCheckedFrameBounds.Small launched.2.statement := by
    have spec := NativeSharedLookupStatement.build_spec _ _ _ _ _ contract.built
    have arity := (NativeSharedLookupPreflight.geometry_bounds _ _ _ _ numericList).1
    refine ⟨?_, ?_⟩
    · rw [contract.dimensions.1, contract.dimensions.2, ← contract.rootCount]
      change 2 * proof.roots.val.length ≤ 2^21
      omega
    · intro info member
      rw [spec.1] at member
      exact ⟨CheckedScalarStatementSize.infos_small _ _ info member, by
        rw [NativeSharedLookupStatement.infos_numVariables _ _ info member]
        exact arity⟩
  have width : geometry.geometry.2.val ≤ 4 := by
    obtain ⟨first, head, _, same, _⟩ := NativeSharedLookupPreflight.registry_geometry _ _ _ _ numericList
    have present : first ∈ registry.val.map NativeSharedLookupParent.Oracle.geometry := by
      cases values : registry.val.map NativeSharedLookupParent.Oracle.geometry with
      | nil => rw [values] at head; cases head
      | cons value rest => rw [values] at head; cases Option.some.inj head; exact List.mem_cons_self
    obtain ⟨source, member, equal⟩ := List.mem_map.mp present
    rw [same, ← equal]
    exact widths source member
  have terminalFits : (NativeSharedLookupProofData.terminal proof).length < TranscriptFrame.lengthLimit := by
    have sourceCount := nativeShape.sources
    change (proof.sources.val.map Subtype.val).length = (registry.val.map NativeSharedLookupParent.Oracle.geometry).length at sourceCount
    simp only [List.length_map] at sourceCount
    have sourceSize := NativeLookupCheckedMessageBounds.table_length proof.sources 4 (by
      intro row member
      exact (nativeShape.width row.val (List.mem_map_of_mem member)).le.trans width)
    have helperCount : proof.helpers.val.length = geometry.repetitions.val := nativeShape.helpers
    have helperSize := CheckedPcsMetadataSize.flatMap_length_le NativeFieldWire.goldExtension proof.helpers.val 28
      (fun value _ => CheckedScalarStatementSize.gold_length value)
    have header := NativeUsizeMessage.encode_length (⟨proof.helpers.val.length, proof.helpers.property⟩ : NativeUsizeMessage.Usize)
    rw [NativeSharedLookupProofData.terminal_encode]
    simp only [List.length_append]
    exact (show _ ≤ 18 + 45 * 2^21 + 28 * 2^20 by omega).trans_lt
      (by decide +kernel : 18 + 45 * 2^21 + 28 * 2^20 < TranscriptFrame.lengthLimit)
  exact lookup_body_index_free _ _ _ _ _ _ _ _ parentFramed scalarFramed statementSmall terminalFits

theorem checked_registered_lookup_index_free {Code S B : Type}
    (row : NativeBrakedownContext.RowDescription Code)
    (registry : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle Code))
    (helper : NativeBrakedownContext.Parameters Code) (parent : NativeTranscript.Transcript)
    (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (proof : NativeSharedLookupProofData.Proof S B) (lookupFuel equalityFuel scalarFuel : ℕ) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (small : NativeLookupCheckedMessageBounds.Small requests)
    (count : registry.val.length ≤ 2^21) (budget : NativeLookupScalarCheckedFrames.repetitions requests ≤ 2^20)
    (widths : ∀ source ∈ registry.val, source.parameters.width.val ≤ 4) :
    IndexKeyBound (NativeRegisteredLookup.protocol row registry helper parent requests proof
      lookupFuel equalityFuel scalarFuel) world 0 := by
  apply registered_lookup_protocol_index_free row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world
  · exact checked_registered_lookup_launch_index_free row registry helper parent requests proof lookupFuel equalityFuel world
      framed small count budget
  · intro prepared metadata reached
    exact checked_registered_lookup_body_index_free row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world
      framed small count budget widths prepared (congrArg Prod.fst reached)

theorem helper_loop_index_bound {Memory : Type}
    (tables : NativeGoldBlockCode.Tables) (parameters : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (fieldFuel : ℕ) (single : NativeGoldPcsProgram.Scheduler Memory) (workerFuel : ℕ) (world : World)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (width : parameters.width.val ≤ 4) (arity : parameters.numVariables.val ≤ 21)
    (calls : List (NativeSharedLookupHelpers.Call NativeGoldPcsOpening.Opening))
    (before : NativeGoldHelperVerification.Progress Memory) (framed : NativeTranscriptFraming.Framed before.lastAccepted) :
    IndexKeyBound (NativeGoldHelperVerification.loop tables parameters fieldFuel single workerFuel calls before)
      world calls.length := by
  induction calls generalizing before with
  | nil => exact index_key_bound_pure _ _ _
  | cons call rest ih =>
    let pcs := NativeGoldHelperVerification.context tables parameters fieldFuel before.lastAccepted call
    let checked := NativeGoldPcsProgram.program pcs single workerFuel before.memory
    have first : IndexKeyBound checked world 1 := by
      apply single_opening_index_keys pcs world single workerFuel before.memory quiet
      intro bound boundAt
      have valid := NativeGoldPcsBinding.bound_check NativeGoldBlockCode.description.row
        pcs.parameters pcs.transcript pcs.root pcs.query pcs.claimed world bound boundAt
      have size := CheckedPcsMetadataSize.opening_length pcs.parameters pcs.root pcs.query pcs.claimed
        width (arity.trans_lt (by decide)) valid
      have extension := NativeGoldPcsTranscriptExtension.binding_fits pcs world bound boundAt
        (size.trans_lt (by decide +kernel : 20530 < TranscriptFrame.lengthLimit))
      exact NativeTranscriptFraming.of_extension framed
        (extension.trans (NativePrimeIndexExtension.prime_prepare bound .vector))
    rw [List.length_cons, Nat.add_comm rest.length 1]
    change IndexKeyBound (OracleProgram.bind checked _) world (1 + rest.length)
    apply index_key_bound_bind _ _ world 1 rest.length first
    cases advanced : NativeGoldHelperVerification.advance before call (run checked world).run.1 with
    | none => exact index_key_bound_pure _ _ _
    | some after =>
      obtain ⟨work, completion, next, completed, accepted, same⟩ :=
        NativeGoldHelperVerification.advance_spec before call (run checked world).run.1 after advanced
      have extension := NativeGoldPcsCheckedFrames.accepted_extension pcs single workerFuel before.memory world
        work completion completed next accepted width arity
      apply ih
      rw [same]
      exact NativeTranscriptFraming.of_extension framed extension

theorem registered_helpers_index_bound {B Memory : Type}
    (ctx : NativeGoldHelperVerification.Context B)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (cap : ℕ)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (width : ctx.helper.width.val ≤ 4) (arity : ctx.helper.numVariables.val ≤ 21)
    (bodyBound : IndexKeyBound (NativeRegisteredLookup.protocol NativeGoldBlockCode.description.row
      ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world 0)
    (reached : ∀ result metadata,
      (run (NativeRegisteredLookup.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent
        ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = (some (.bound result), metadata) →
      NativeTranscriptFraming.Framed result.parent ∧ ctx.proof.roots.val.length ≤ cap) :
    IndexKeyBound (NativeRegisteredLookup.helpers ctx single memory) world cap := by
  unfold NativeRegisteredLookup.helpers
  rw [← Nat.zero_add cap]
  refine index_key_bound_bind _ _ world 0 cap bodyBound ?_
  generalize bodyAt : (run (NativeRegisteredLookup.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent
    ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = packet
  rcases packet with ⟨body, metadata⟩
  cases body with
  | none => exact index_key_bound_pure _ _ _
  | some body =>
    cases body <;> try exact index_key_bound_pure _ _ _
    rename_i result
    dsimp only
    cases planned : NativeSharedLookupHelpers.handoff ctx.helper.width ctx.proof (some (.bound result)) with
    | none => exact index_key_bound_pure _ _ _
    | some plan =>
      have facts := reached result metadata bodyAt
      have spec := NativeSharedLookupHelpers.build_spec ctx.helper.width result.terminal.point ctx.proof plan planned
      have count : plan.calls.length ≤ cap := by
        rw [spec.ordered, NativeSharedLookupHelpers.calls_length]
        exact ((Nat.min_le_left _ _).trans (Nat.min_le_left _ _)).trans facts.2
      obtain ⟨keys, size, covers⟩ := helper_loop_index_bound ctx.tables ctx.helper ctx.fieldFuel single
        ctx.workerFuel world quiet width arity plan.calls ⟨result.parent, memory, []⟩ facts.1
      exact index_key_bound_bind _ _ world cap 0 ⟨keys, size.trans count, covers⟩ (index_key_bound_pure _ _ _)

theorem checked_registered_helpers_index_bound {B Memory : Type}
    (ctx : NativeGoldHelperVerification.Context B)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (width : ctx.helper.width.val ≤ 4) (arity : ctx.helper.numVariables.val ≤ 21)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (small : NativeLookupCheckedMessageBounds.Small ctx.requests) (count : ctx.registry.val.length ≤ 2^21)
    (budget : NativeLookupScalarCheckedFrames.repetitions ctx.requests ≤ 2^20)
    (widths : ∀ source ∈ ctx.registry.val, source.parameters.width.val ≤ 4) :
    IndexKeyBound (NativeRegisteredLookup.helpers ctx single memory) world (NativeLookupScalarCheckedFrames.repetitions ctx.requests) := by
  have bodyBound := checked_registered_lookup_index_free NativeGoldBlockCode.description.row ctx.registry ctx.helper
    ctx.parent ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world framed small count budget widths
  apply registered_helpers_index_bound ctx single memory world _ quiet width arity bodyBound
  intro result metadata reached
  let row := NativeGoldBlockCode.description.row
  have erasure := congrArg Prod.fst (NativeRegisteredLookup.protocol_erasure row ctx.registry ctx.helper
    ctx.parent ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world)
  have executed : (run (NativeSharedLookupExecution.protocol row ctx.registry ctx.helper ctx.parent
      ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound result) :=
    erasure.symm.trans (congrArg Prod.fst reached)
  have extension := NativeGoldLookupParentExtension.protocol_parent row ctx.registry ctx.helper ctx.parent
    ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world result executed small count
  obtain ⟨origin⟩ := LookupExecutionOrigin.recover row ctx.registry ctx.helper ctx.parent
    ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world result executed
  have contract := NativeSharedLookupPrelude.protocol_contract ctx.requests.property.le
    (NativeSharedLookupParent.models ctx.requests) origin.geometry.geometry.1 ctx.proof.values.multiplicities
    ctx.proof.values.roots ctx.proof.roots.property 7 ctx.lookupFuel ctx.equalityFuel
    (LookupExecutionOrigin.childStart row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof world)
    world origin.ready origin.prepared
  exact ⟨NativeTranscriptFraming.of_extension framed extension,
    (contract.rootCount.trans (NativeLookupScalarCheckedFrames.job_count origin)).le⟩

theorem deferred_batch_loop_index_bound {Memory : Type}
    (ctx : NativeDeferredBatchVerification.Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (world : World)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (choose work workers state) current).run.2)
    (small : ∀ slot : Fin ctx.registry.val.length, (ctx.registry.val.get slot).parameters.width.val ≤ 4 ∧
      (ctx.registry.val.get slot).parameters.numVariables.val ≤ 21)
    (counts : ∀ group, (NativeDeferredOpeningBatch.groupClaims ctx.state group).length ≤ 2^21)
    (groups : List (Fin (NativeSourceRegistry.groupCount ctx.state.sources)))
    (openings : List NativeGoldBatchOpening.Opening) (before : NativeDeferredBatchVerification.Progress Memory)
    (framed : NativeTranscriptFraming.Framed before.parent) :
    IndexKeyBound (NativeDeferredBatchVerification.loop ctx.tables ctx.registry ctx.state ctx.fieldFuel choose
      ctx.workerFuel groups openings before) world groups.length := by
  induction groups generalizing openings before with
  | nil => cases openings <;> exact index_key_bound_pure _ _ _
  | cons group rest ih =>
    cases openings with
    | nil => exact index_key_bound_pure _ _ _
    | cons opening tail =>
      unfold NativeDeferredBatchVerification.loop
      cases planned : NativeDeferredBatchVerification.call ctx.registry ctx.state group opening with
      | none => exact index_key_bound_pure _ _ _
      | some call =>
        let pcs := call.context ctx.tables ctx.fieldFuel before.parent
        let checked := NativeGoldBatchPcsProgram.program pcs choose ctx.workerFuel before.memory
        have bounds := NativeDeferredBatchCheckedFrames.call_bounds ctx.registry small ctx.state group opening call planned
        have queries : pcs.queries.val.length ≤ 2^21 := by
          change call.queries.val.length ≤ _
          rw [(NativeDeferredBatchVerification.call_spec ctx.registry ctx.state group opening call planned).2.2.2.1]
          simpa only [NativeDeferredOpeningBatch.groupQueries, List.length_map] using counts group
        have first : IndexKeyBound checked world 1 := by
          apply batch_opening_index_keys pcs world choose ctx.workerFuel before.memory quiet
          intro bound boundAt
          obtain ⟨checked, digest, _, same, _⟩ := NativeGoldBatchBinding.bound_origin
            NativeGoldBlockCode.description.row pcs.parameters pcs.parent pcs.root pcs.queries pcs.values world bound boundAt
          have size := NativeGoldBatchCheckedFrames.metadata_length pcs bounds.1 (bounds.2.trans_lt (by decide)) checked
          have fits := size.trans_lt ((Nat.add_le_add_left (Nat.mul_le_mul_left 20466 queries) 146).trans_lt
            (by decide +kernel : 146 + 20466 * 2^21 < TranscriptFrame.lengthLimit))
          rw [same]
          exact NativeTranscriptFraming.of_extension framed
            ((NativeGoldBatchTranscriptExtension.bind_many pcs.parent digest pcs.root pcs.queries pcs.values fits).trans
              (NativePrimeIndexExtension.prime_prepare _ .vector))
        rw [List.length_cons, Nat.add_comm rest.length 1]
        change IndexKeyBound (OracleProgram.bind checked _) world (1 + rest.length)
        apply index_key_bound_bind _ _ world 1 rest.length first
        cases advanced : NativeDeferredBatchVerification.advance before call (run checked world).run.1 with
        | none => exact index_key_bound_pure _ _ _
        | some after =>
          obtain ⟨work, completion, next, completed, accepted, same⟩ :=
            NativeDeferredBatchVerification.advance_spec before call (run checked world).run.1 after advanced
          have extension := NativeGoldBatchCheckedFrames.accepted_extension pcs choose ctx.workerFuel before.memory
            world work completion completed next accepted bounds.1 bounds.2 queries
          apply ih
          rw [same]
          exact NativeTranscriptFraming.of_extension framed extension

theorem deferred_batch_program_index_bound {Memory : Type}
    (ctx : NativeDeferredBatchVerification.Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (choose work workers state) current).run.2)
    (small : ∀ slot : Fin ctx.registry.val.length, (ctx.registry.val.get slot).parameters.width.val ≤ 4 ∧
      (ctx.registry.val.get slot).parameters.numVariables.val ≤ 21)
    (counts : ∀ group, (NativeDeferredOpeningBatch.groupClaims ctx.state group).length ≤ 2^21)
    (framed : NativeTranscriptFraming.Framed ctx.state.parent) :
    IndexKeyBound (NativeDeferredBatchVerification.program ctx choose memory) world ctx.state.sources.val.length := by
  unfold NativeDeferredBatchVerification.program
  dsimp only
  split
  · exact index_key_bound_pure _ _ _
  · let groups := NativeDeferredOpeningBatch.usedGroups ctx.state
    let sealed := (NativeDeferredOpeningBatch.sealBatch ctx.state ctx.proof.val.length).1
    have extension := NativeDeferredBatchFraming.seal_extension ctx.state ctx.proof.val.length
    obtain ⟨keys, size, covers⟩ := deferred_batch_loop_index_bound ctx choose world quiet small counts groups
      ctx.proof.val ⟨sealed.parent, memory, []⟩ (NativeTranscriptFraming.of_extension framed extension)
    have cap : groups.length ≤ ctx.state.sources.val.length := by
      calc
        _ ≤ NativeSourceRegistry.groupCount ctx.state.sources := by
          unfold groups NativeDeferredOpeningBatch.usedGroups
          simpa only [List.length_finRange] using List.length_filter_le
            (fun group => !(NativeDeferredOpeningBatch.groupClaims ctx.state group).isEmpty)
            (List.finRange (NativeSourceRegistry.groupCount ctx.state.sources))
        _ ≤ _ := NativeDeferredOpeningBatch.groupCount_le ctx.state.sources
    exact index_key_bound_bind _ _ world ctx.state.sources.val.length 0
      ⟨keys, size.trans cap, covers⟩ (index_key_bound_pure _ _ _)

theorem lookup_verification_index_bound {Memory : Type}
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (helperCap batchCap : ℕ)
    (helpers : IndexKeyBound (NativeRegisteredLookup.helpers ctx single memory) world helperCap)
    (batches : ∀ prepared progress,
      NativeGoldLookupVerification.prepare (run (NativeRegisteredLookup.helpers ctx single memory) world).run.1 = some prepared →
      (run (NativeGoldLookupVerification.sourceProgram ctx prepared) world).run.1 = .done progress →
      IndexKeyBound (NativeDeferredBatchVerification.program (NativeGoldLookupVerification.batchContext ctx progress)
        batch prepared.helpers.memory) world batchCap) :
    IndexKeyBound (NativeGoldLookupVerification.program ctx single batch memory) world
      (helperCap + batchCap) := by
  unfold NativeGoldLookupVerification.program
  apply index_key_bound_bind _ _ world helperCap batchCap helpers
  unfold NativeGoldLookupVerification.continuation
  cases ready : NativeGoldLookupVerification.prepare (run (NativeRegisteredLookup.helpers ctx single memory) world).run.1 with
  | none => exact index_key_bound_pure _ _ _
  | some prepared =>
    rw [← Nat.zero_add batchCap]
    refine index_key_bound_bind _ _ world 0 batchCap (lookup_source_claims_index_free ctx prepared world) ?_
    cases collected : (run (NativeGoldLookupVerification.sourceProgram ctx prepared) world).run.1 with
    | stopped =>
      exact index_key_bound_bind _ _ world batchCap 0 (index_key_bound_pure _ _ _) (index_key_bound_pure _ _ _)
    | done progress =>
      refine index_key_bound_bind _ _ world batchCap 0 ?_ ?_
      · exact index_key_bound_bind _ _ world batchCap 0 (batches prepared progress ready collected)
          (index_key_bound_pure _ _ _)
      · exact index_key_bound_pure _ _ _

theorem checked_lookup_verification_index_bound {Memory : Type}
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World)
    (quietSingle : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (quietBatch : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (batch work workers state) current).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (small : NativeLookupCheckedMessageBounds.Small ctx.requests) (count : ctx.registry.val.length ≤ 2^21)
    (budget : NativeLookupScalarCheckedFrames.repetitions ctx.requests ≤ 2^20)
    (helper : ctx.helper.width.val ≤ 4 ∧ ctx.helper.numVariables.val ≤ 21)
    (registry : ∀ slot : Fin ctx.registry.val.length, (ctx.registry.val.get slot).parameters.width.val ≤ 4 ∧
      (ctx.registry.val.get slot).parameters.numVariables.val ≤ 21) :
    IndexKeyBound (NativeGoldLookupVerification.program ctx single batch memory) world
      (NativeLookupScalarCheckedFrames.repetitions ctx.requests + ctx.registry.val.length) := by
  have widths (source : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) (member : source ∈ ctx.registry.val) :
      source.parameters.width.val ≤ 4 := by
    obtain ⟨slot, same⟩ := List.mem_iff_get.mp member
    rw [← same]
    exact (registry slot).1
  apply lookup_verification_index_bound ctx single batch memory world _ _
    (checked_registered_helpers_index_bound ctx single memory world quietSingle helper.1 helper.2 framed small count budget widths)
  intro prepared progress ready collected
  have body := NativeGoldLookupParentExtension.prepared_body ctx single memory world prepared ready small count
  have helpers := NativeGoldHelperCheckedExtension.prepared_extension ctx single memory world prepared ready helper.1 helper.2
  have sourceSmall : AllocatedSourceClaimFraming.RegistrySmall ctx.registry := by
    intro slot
    exact ⟨(registry slot).1, (registry slot).2.trans_lt (by decide)⟩
  have claims := AllocatedSourceClaimFraming.program NativeGoldBlockCode.description.row ctx.registry sourceSmall
    ctx.requests prepared.query ctx.proof.sources (NativeGoldLookupVerification.initial prepared) world
  change NativeTranscriptExtension.Extends prepared.helpers.lastAccepted
    (run (NativeGoldLookupVerification.sourceProgram ctx prepared) world).run.1.progress.state.parent at claims
  rw [collected] at claims
  have groupKeys := SourceClaimGroupCardinality.prepared_keys_nodup ctx single memory world prepared progress ready collected
  have counts := fun group => (SourceClaimGroupCardinality.group_le_one progress.state groupKeys group).trans
    (by decide +kernel : 1 ≤ 2^21)
  obtain ⟨keys, size, covered⟩ := deferred_batch_program_index_bound
    (NativeGoldLookupVerification.batchContext ctx progress) batch prepared.helpers.memory world quietBatch registry counts
    (NativeTranscriptFraming.of_extension framed (body.trans (helpers.trans claims)))
  obtain ⟨geometry, registered⟩ := NativeGoldLookupVerification.prepared_metadata ctx single memory world prepared ready
  have started := (NativeRegisteredLookup.prepare_origin NativeGoldBlockCode.description.row ctx.registry ctx.helper
    ctx.parent ctx.requests world geometry prepared.metadata registered).1
  have initialized := NativeSourceRegistry.initialized_sources NativeGoldBlockCode.description.row ctx.registry _ world prepared.metadata started
  have sources := NativeGoldLookupVerification.source_registry ctx prepared world
  rw [collected] at sources
  have length : progress.state.sources.val.length = ctx.registry.val.length := by
    change progress.state.sources = prepared.metadata.sources at sources
    rw [sources]
    exact initialized.length_eq.symm
  exact ⟨keys, size.trans length.le, covered⟩

theorem linear_compression_index_free (width : NativeUsizeMessage.Usize) (fuel count : ℕ)
    (world : World) (before : NativeGoldNttRelationSampling.Compression)
    (framed : NativeTranscriptFraming.Framed before.parent) :
    IndexKeyBound (NativeGoldLinearSampling.compress width fuel count before) world 0 := by
  induction count generalizing before with
  | zero => exact index_key_bound_pure _ _ _
  | succ remaining ih =>
    let request := NativeGoldLinearSampling.request width before.parent
    let sample := NativeGoldNttRelationSampling.sample fuel request
    have fits : request.label.length < TranscriptFrame.lengthLimit := by
      change (NativeTranscript.utf8 "packed linear independent challenges").length < TranscriptFrame.lengthLimit
      decide +kernel
    have prepared := NativeTranscriptFraming.of_extension framed
      (NativePrimeIndexExtension.prime_prepare before.parent .vector)
    have head : IndexKeyBound sample world 0 :=
      field_request_index_free _ fuel before.parent .vector request.label request.count fits world prepared
    change IndexKeyBound (OracleProgram.bind sample _) world (0 + 0)
    apply index_key_bound_bind _ _ world 0 0 head
    cases stepped : NativeGoldNttRelationSampling.step before request (run sample world).run.1 with
    | suspended state => exact index_key_bound_pure _ _ _
    | invalid draw => exact index_key_bound_pure _ _ _
    | next after =>
      obtain ⟨state, parent, pair, status, _, same⟩ :=
        NativeGoldNttRelationSampling.step_spec before after request (run sample world).run.1 stepped
      apply ih
      rw [same]
      exact NativeTranscriptFraming.of_extension framed
        (NativePrimeIndexExtension.prime_finished _ fuel before.parent .vector request.label request.count
          world fits state parent status)

theorem linear_binding_index_free (ctx : NativeGoldLinearProgram.Context) (world : World) :
    IndexKeyBound (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) world 0 := by
  unfold NativeGoldLinearWire.binding
  split
  · exact index_key_bound_pure _ _ _
  · split
    · let contexts := NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row ctx.sources.val
      apply index_key_bound_bind _ _ world 0 0 (shared_contexts_index_free _ _ world)
      cases (run contexts world).run.1 with
      | none => exact index_key_bound_pure _ _ _
      | some keys =>
        dsimp only
        split <;> exact index_key_bound_pure _ _ _
    · exact index_key_bound_pure _ _ _

theorem linear_program_index_bound {Memory : Type} (ctx : NativeGoldLinearProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (sources : ctx.sources.val.length ≤ 2^21) (relations : ctx.relations.val.length ≤ 2^21)
    (terms : ∀ relation ∈ ctx.relations.val, relation.val.length ≤ 1024)
    (openings : ∀ bound progress query,
      (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) world).run.1 = some bound →
      (run (NativeGoldLinearProgram.queryProgram ctx bound) world).run.1 = .done progress →
      NativeGoldPcsWire.fromPairs progress.pairs = some query →
      NativeGoldLinearWire.counts ctx.sources ctx.proof = true →
      NativeGoldLinearWire.check bound.first.parameters.width ctx.relations ctx.proof = true →
      IndexKeyBound (NativeGoldLinearProgram.openings ctx ⟨bound, progress, query⟩ single memory)
        world ctx.sources.val.length) :
    IndexKeyBound (NativeGoldLinearProgram.program ctx single memory) world ctx.sources.val.length := by
  unfold NativeGoldLinearProgram.program
  rw [← Nat.zero_add ctx.sources.val.length]
  apply index_key_bound_bind _ _ world 0 (ctx.sources.val.length + 0) (linear_binding_index_free ctx world)
  cases boundAt : (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) world).run.1 with
  | none => exact index_key_bound_pure _ _ _
  | some bound =>
    have extension := NativeGoldLinearTranscriptExtension.binding ctx world bound boundAt sources relations terms
    have sampling : IndexKeyBound (NativeGoldLinearProgram.queryProgram ctx bound) world 0 :=
      linear_compression_index_free bound.first.parameters.width ctx.fieldFuel
        bound.first.parameters.numVariables.val world ⟨bound.parent, []⟩
        (NativeTranscriptFraming.of_extension framed extension)
    rw [← Nat.zero_add (ctx.sources.val.length + 0)]
    apply index_key_bound_bind _ _ world 0 (ctx.sources.val.length + 0) sampling
    generalize sampled : (run (NativeGoldLinearProgram.queryProgram ctx bound) world).run.1 = result
    unfold NativeGoldLinearProgram.afterQuery
    split
    next progress =>
      cases queried : NativeGoldPcsWire.fromPairs progress.pairs with
      | none => exact index_key_bound_pure _ _ _
      | some query =>
        dsimp only
        by_cases counts : NativeGoldLinearWire.counts ctx.sources ctx.proof = true
        · by_cases checked : NativeGoldLinearWire.check bound.first.parameters.width ctx.relations ctx.proof = true
          · rw [ite_eq_left counts, ite_eq_left checked]
            exact index_key_bound_bind _ _ world ctx.sources.val.length 0
              (openings bound progress query boundAt sampled queried counts checked)
              (index_key_bound_pure _ _ _)
          · rw [ite_eq_left counts, ite_eq_right checked]
            exact index_key_bound_pure _ _ _
        · rw [ite_eq_right counts]
          exact index_key_bound_pure _ _ _
    next => exact index_key_bound_pure _ _ _

theorem checked_single_relation_loop_index_bound {Memory : Type}
    (tables : NativeGoldBlockCode.Tables) (query : NativeGoldPcsWire.Query) (fieldFuel : ℕ)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (workerFuel : ℕ) (world : World)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (choose work workers state) current).run.2)
    (items : List NativeGoldRelationOpenings.Item)
    (small : ∀ item ∈ items, item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21)
    (index : ℕ) (before : NativeGoldRelationOpenings.Progress Memory)
    (framed : NativeTranscriptFraming.Framed before.parent) :
    IndexKeyBound (NativeGoldRelationOpenings.loop tables query fieldFuel choose workerFuel index items before)
      world items.length := by
  refine single_relation_loop_index_bound tables query fieldFuel choose workerFuel world
    quiet NativeTranscriptFraming.Framed items ?_ ?_ index before framed
  · intro item member position before valid
    dsimp only
    intro bound boundAt
    let call : NativeGoldRelationOpenings.Call := ⟨position, item.1.1, query, item.1.2, item.2⟩
    let pcs := call.context tables fieldFuel before
    have limits := small item member
    have checked := NativeGoldPcsBinding.bound_check NativeGoldBlockCode.description.row
      pcs.parameters pcs.transcript pcs.root pcs.query pcs.claimed world bound boundAt
    have size := CheckedPcsMetadataSize.opening_length pcs.parameters pcs.root pcs.query pcs.claimed
      limits.1 (limits.2.trans_lt (by decide)) checked
    have extension := NativeGoldPcsTranscriptExtension.binding_fits pcs world bound boundAt
      (size.trans_lt (by decide +kernel : 20530 < TranscriptFrame.lengthLimit))
    exact NativeTranscriptFraming.of_extension valid
      (extension.trans (NativePrimeIndexExtension.prime_prepare bound .vector))
  · intro item member position before after valid
    dsimp only
    intro advanced
    let call : NativeGoldRelationOpenings.Call := ⟨position, item.1.1, query, item.1.2, item.2⟩
    let pcs := call.context tables fieldFuel before.parent
    let program := NativeGoldPcsProgram.program pcs choose workerFuel before.memory
    obtain ⟨prepared, completion, next, completed, accepted, same⟩ :=
      NativeGoldRelationOpenings.advance_spec before call (run program world).run.1 after advanced
    have limits := small item member
    have extension := NativeGoldPcsCheckedFrames.accepted_extension pcs choose workerFuel before.memory world
      prepared completion completed next accepted limits.1 limits.2
    rw [same]
    exact NativeTranscriptFraming.of_extension valid extension

theorem checked_linear_program_index_bound {Memory : Type} (ctx : NativeGoldLinearProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (sources : ctx.sources.val.length ≤ 2^21) (relations : ctx.relations.val.length ≤ 2^21)
    (terms : ∀ relation ∈ ctx.relations.val, relation.val.length ≤ 1024)
    (small : ∀ source ∈ ctx.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21) :
    IndexKeyBound (NativeGoldLinearProgram.program ctx single memory) world ctx.sources.val.length := by
  apply linear_program_index_bound ctx single memory world framed sources relations terms
  intro bound progress query boundAt sampled queried counted checked
  let items := NativeGoldLinearProgram.items ctx
  have itemSmall (item : NativeGoldRelationOpenings.Item) (member : item ∈ items) :
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 :=
    small item.1.1 (List.of_mem_zip (List.of_mem_zip member).1).1
  have parent := (NativeGoldLinearTranscriptExtension.binding ctx world bound boundAt sources relations terms).trans
    (NativeGoldLinearTranscriptExtension.compression bound.first.parameters.width ctx.fieldFuel
      bound.first.parameters.numVariables.val ⟨bound.parent, []⟩ world progress sampled)
  have count : items.length = ctx.sources.val.length := by
    have sizes := of_decide_eq_true counted
    change ctx.proof.openings.val.length = ctx.sources.val.length ∧ ctx.proof.values.val.length = ctx.sources.val.length at sizes
    simp [items, NativeGoldLinearProgram.items, sizes.1, sizes.2]
  rw [← count]
  exact checked_single_relation_loop_index_bound ctx.tables query ctx.fieldFuel single ctx.workerFuel world
    quiet items itemSmall 0 ⟨progress.parent, memory, []⟩ (NativeTranscriptFraming.of_extension framed parent)

theorem radix_linear_sources_cap (ctx : NativeGoldRadixProgram.Context) (world : World)
    (bound : NativeGoldRadixBinding.Bound) (assembly : NativeGoldRadixConstruction.Assembly)
    (binding : (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) world).run.1 = some bound)
    (assembled : NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots = some assembly) :
    assembly.linear.val.length ≤ 130 := by
  have geometry := (NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world bound binding).1
  obtain ⟨count, digits, _⟩ := NativeGoldRadixBinding.geometry_spec ctx.input bound.geometry geometry
  obtain ⟨_, _, _, cap⟩ := NativeGoldPbsDigits.count_spec ctx.input.config.bits ctx.input.config.logicalLength
    ctx.input.config.repetitions bound.geometry.digits count
  obtain ⟨roots, borrows, linear, _, _⟩ :=
    NativeGoldRadixConstruction.assemble_spec ctx.input bound ctx.proof.borrowRoots assembly assembled
  rw [linear, List.length_cons, List.length_append, digits, borrows]
  change bound.geometry.digits.val + (ctx.proof.borrowRoots.val.map _).length + 1 ≤ 130
  rw [List.length_map, roots]
  omega

theorem radix_linear_context_bounds (ctx : NativeGoldRadixProgram.Context) (world : World)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21)
    (bound : NativeGoldRadixBinding.Bound) (assembly : NativeGoldRadixConstruction.Assembly)
    (binding : (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) world).run.1 = some bound)
    (assembled : NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots = some assembly) :
    assembly.linear.val.length ≤ 130 ∧ NativeTranscriptFraming.Framed assembly.parent ∧
      (∀ value ∈ assembly.linear.val, value.parameters.width.val ≤ 4 ∧ value.parameters.numVariables.val ≤ 21) := by
  have sourceCount := radix_linear_sources_cap ctx world bound assembly binding assembled
  have geometry := NativeGoldRadixBinding.geometry_spec ctx.input bound.geometry
    (NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world bound binding).1
  obtain ⟨_, _, _, digitCap⟩ := NativeGoldPbsDigits.count_spec ctx.input.config.bits ctx.input.config.logicalLength
    ctx.input.config.repetitions bound.geometry.digits geometry.1
  have parts := NativeGoldRadixConstruction.assemble_spec ctx.input bound ctx.proof.borrowRoots assembly assembled
  have linearFramed : NativeTranscriptFraming.Framed assembly.parent := by
    have encoded := NativeGoldSetupFrameSize.roots_length ctx.proof.borrowRoots
    have count := parts.1
    have labelFits : (NativeTranscript.utf8 "packed canonical decomposition borrow roots").length <
        TranscriptFrame.lengthLimit := by decide +kernel
    have frames : NativeTranscriptExtension.Extends bound.parent assembly.parent := by
      rw [parts.2.2.2.2]
      exact NativeTranscriptExtension.absorb _ 1 _ _
        ⟨labelFits,
          lt_of_le_of_lt (show (NativeGoldPbsSetupWire.rootsCodec.encode ctx.proof.borrowRoots).length ≤ 4169 by omega)
            (by decide +kernel : 4169 < TranscriptFrame.lengthLimit)⟩
    exact NativeTranscriptFraming.of_extension framed
      ((NativeGoldRadixPrefixExtension.binding ctx.parent ctx.input world bound binding).trans frames)
  have small (value : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)
      (member : value ∈ assembly.linear.val) :
      value.parameters.width.val ≤ 4 ∧ value.parameters.numVariables.val ≤ 21 := by
    rw [parts.2.2.1] at member
    rcases List.mem_cons.mp member with same | member
    · subst value
      exact source
    · rcases List.mem_append.mp member with digit | borrow
      · have same := geometry.2.2.2.2.2 value digit
        rw [same.1, same.2]
        exact source
      · rw [parts.2.1] at borrow
        obtain ⟨root, _, same⟩ := List.mem_map.mp borrow
        cases same
        change ctx.input.borrow.width.val ≤ 4 ∧ ctx.input.borrow.numVariables.val ≤ 21
        rw [geometry.2.2.2.1, geometry.2.2.2.2.1]
        exact source
  exact ⟨sourceCount, linearFramed, small⟩

theorem radix_linear_index_bound {Memory : Type} (ctx : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21)
    (bound : NativeGoldRadixBinding.Bound) (assembly : NativeGoldRadixConstruction.Assembly)
    (relations : NativeGoldLinearWire.Relations)
    (binding : (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) world).run.1 = some bound)
    (assembled : NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots = some assembly)
    (related : NativeGoldRadixConstruction.relations ctx.input.config = some relations) :
    IndexKeyBound (NativeGoldLinearProgram.program (NativeGoldRadixProgram.linearContext ctx assembly relations)
      single memory) world 130 := by
  obtain ⟨sourceCount, linearFramed, small⟩ := radix_linear_context_bounds ctx world framed source bound assembly binding assembled
  have layout := NativeGoldRadixPrefixExtension.relations_size ctx.input.config relations related
  obtain ⟨keys, count, covered⟩ := checked_linear_program_index_bound
    (NativeGoldRadixProgram.linearContext ctx assembly relations) single memory world quiet linearFramed
    (sourceCount.trans (by decide +kernel : 130 ≤ 2^21))
    (by change relations.val.length ≤ 2^21; rw [layout.1]; decide +kernel)
    (fun relation member => (layout.2 relation member).trans (by decide +kernel : 65 ≤ 1024)) small
  exact ⟨keys, count.trans sourceCount, covered⟩

theorem radix_lookup_requests_cap (config : NativeGoldRadixBinding.Config)
    (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (computed : NativeGoldRadixConstruction.requests config = some requests) :
    requests.val.length ≤ 64 := by
  obtain ⟨digits, count, length, _⟩ := NativeGoldRadixConstruction.requests_spec config requests computed
  obtain ⟨_, _, _, cap⟩ := NativeGoldPbsDigits.count_spec config.bits config.logicalLength
    config.repetitions digits count
  exact length.le.trans cap

theorem radix_program_index_bound {Memory : Type}
    (ctx : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (linearCap lookupCap : ℕ)
    (linear : ∀ bound assembly relations,
      (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) world).run.1 = some bound →
      NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots = some assembly →
      NativeGoldRadixConstruction.relations ctx.input.config = some relations →
      IndexKeyBound (NativeGoldLinearProgram.program (NativeGoldRadixProgram.linearContext ctx assembly relations)
        single memory) world linearCap)
    (lookup : ∀ bound assembly relations work progress requests,
      (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) world).run.1 = some bound →
      NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots = some assembly →
      NativeGoldRadixConstruction.relations ctx.input.config = some relations →
      (run (NativeGoldLinearProgram.program (NativeGoldRadixProgram.linearContext ctx assembly relations)
        single memory) world).run.1 = .verification work (.done progress) →
      NativeGoldRadixConstruction.requests ctx.input.config = some requests →
      let reached : NativeGoldRadixProgram.Reached Memory := ⟨bound, assembly, relations, work, progress, requests⟩
      IndexKeyBound (NativeGoldLookupVerification.program (NativeGoldRadixProgram.lookupContext ctx reached)
        single batch progress.memory) world lookupCap) :
    IndexKeyBound (NativeGoldRadixProgram.program ctx single batch memory) world (linearCap + lookupCap) := by
  unfold NativeGoldRadixProgram.program
  rw [← Nat.zero_add (linearCap + lookupCap)]
  refine index_key_bound_bind _ _ world 0 (linearCap + lookupCap) (radix_binding_index_free ctx.parent ctx.input world) ?_
  cases binding : (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) world).run.1 with
  | none => exact index_key_bound_pure _ _ _
  | some bound =>
    change IndexKeyBound (NativeGoldRadixProgram.afterBinding ctx bound single batch memory) world _
    unfold NativeGoldRadixProgram.afterBinding
    cases assembled : NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots with
    | none => exact index_key_bound_pure _ _ _
    | some assembly =>
      dsimp only
      cases related : NativeGoldRadixConstruction.relations ctx.input.config with
      | none => exact index_key_bound_pure _ _ _
      | some relations =>
        apply index_key_bound_bind _ _ world linearCap lookupCap (linear bound assembly relations binding assembled related)
        generalize checked : (run (NativeGoldLinearProgram.program (NativeGoldRadixProgram.linearContext ctx assembly relations)
          single memory) world).run.1 = result
        unfold NativeGoldRadixProgram.afterLinear
        split
        next work progress =>
          cases requested : NativeGoldRadixConstruction.requests ctx.input.config with
          | none => exact index_key_bound_pure _ _ _
          | some requests =>
            exact index_key_bound_bind _ _ world lookupCap 0
              (lookup bound assembly relations work progress requests binding assembled related checked requested)
              (index_key_bound_pure _ _ _)
        next => exact index_key_bound_pure _ _ _

theorem checked_radix_program_index_bound {Memory : Type} (ctx : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World)
    (quietSingle : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (quietBatch : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (batch work workers state) current).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21)
    (helper : ctx.input.helper.width.val ≤ 4 ∧ ctx.input.helper.numVariables.val ≤ 21)
    (bits : ctx.input.config.bits.val ≤ 20) (budget : ctx.input.config.repetitions.val ≤ 2^14) :
    IndexKeyBound (NativeGoldRadixProgram.program ctx single batch memory) world (2^20 + 259) := by
  rw [show (2^20 + 259 : ℕ) = 130 + (2^20 + 129) by decide]
  apply radix_program_index_bound ctx single batch memory world 130 (2^20 + 129)
  · exact radix_linear_index_bound ctx single memory world quietSingle framed source
  · intro bound assembly relations work progress requests binding assembled related checked requested
    let reached : NativeGoldRadixProgram.Reached Memory := ⟨bound, assembly, relations, work, progress, requests⟩
    let lookup := NativeGoldRadixProgram.lookupContext ctx reached
    obtain ⟨sourceCount, linearFramed, linearSmall⟩ :=
      radix_linear_context_bounds ctx world framed source bound assembly binding assembled
    have layout := NativeGoldRadixPrefixExtension.relations_size ctx.input.config relations related
    have extension := NativeGoldLinearTranscriptExtension.program (NativeGoldRadixProgram.linearContext ctx assembly relations)
      single memory world work progress checked (sourceCount.trans (by decide +kernel : 130 ≤ 2^21))
      (by change relations.val.length ≤ 2^21; rw [layout.1]; decide +kernel)
      (fun relation member => (layout.2 relation member).trans (by decide +kernel : 65 ≤ 1024)) linearSmall
    have assemblyAt := NativeGoldRadixConstruction.assemble_spec ctx.input bound ctx.proof.borrowRoots assembly assembled
    have linearCons : assembly.linear.val = ctx.input.source :: assembly.registry.val :=
      assemblyAt.2.2.1.trans (congrArg (List.cons ctx.input.source) assemblyAt.2.2.2.1.symm)
    have registryCount : lookup.registry.val.length ≤ 129 := by
      change assembly.registry.val.length ≤ 129
      rw [linearCons, List.length_cons] at sourceCount
      omega
    have small (slot : Fin lookup.registry.val.length) :
        (lookup.registry.val.get slot).parameters.width.val ≤ 4 ∧
          (lookup.registry.val.get slot).parameters.numVariables.val ≤ 21 := by
      apply linearSmall
      rw [linearCons]
      exact List.mem_cons_of_mem _ (List.get_mem _ _)
    have repetitionCount : NativeLookupScalarCheckedFrames.repetitions lookup.requests ≤ 2^20 := by
      have size := NativeGoldRadixChildFrames.requests_repetitions ctx.input.config requests requested
      change NativeLookupScalarCheckedFrames.repetitions requests ≤ 2^20
      omega
    obtain ⟨keys, size, covered⟩ := checked_lookup_verification_index_bound lookup single batch progress.memory world
      quietSingle quietBatch (NativeTranscriptFraming.of_extension linearFramed extension)
      (NativeGoldRadixFullExtension.requests_small_bounded ctx.input.config requests requested bits)
      (registryCount.trans (by decide +kernel : 129 ≤ 2^21)) repetitionCount helper small
    exact ⟨keys, size.trans (Nat.add_le_add repetitionCount registryCount), covered⟩

theorem pbs_radix_loop_index_bound {Memory : Type} (input : NativeGoldPbsRadixLoop.Input)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (world : World) (cap : ℕ)
    (bits : input.setup.config.brBits.val ≤ 20)
    (source : (input.parameters 3).width.val ≤ 4 ∧ (input.parameters 3).numVariables.val ≤ 21)
    (helper : (input.parameters 5).width.val ≤ 4 ∧ (input.parameters 5).numVariables.val ≤ 21)
    (child : ∀ half call parent (memory : Memory), NativeGoldPbsRadixLoop.prepare input half = some call →
      NativeTranscriptFraming.Framed parent →
      IndexKeyBound (NativeGoldRadixProgram.program (call.context input.runtime parent) single batch memory) world cap)
    (half count : ℕ) (before : NativeGoldPbsRadixLoop.Progress Memory)
    (framed : NativeTranscriptFraming.Framed before.parent) :
    IndexKeyBound (NativeGoldPbsRadixLoop.loop input single batch half count before) world (cap * count) := by
  induction count generalizing half before with
  | zero => exact index_key_bound_pure _ _ _
  | succ count ih =>
    unfold NativeGoldPbsRadixLoop.loop
    cases prepared : NativeGoldPbsRadixLoop.prepare input half with
    | none => exact index_key_bound_pure _ _ _
    | some call =>
      let ctx := call.context input.runtime before.parent
      let checked := NativeGoldRadixProgram.program ctx single batch before.memory
      rw [Nat.mul_succ, Nat.add_comm (cap * count) cap]
      change IndexKeyBound (OracleProgram.bind checked _) world (cap + cap * count)
      apply index_key_bound_bind _ _ world cap (cap * count) (child half call before.parent before.memory prepared framed)
      cases advanced : NativeGoldPbsRadixLoop.advance before call (run checked world).run.1 with
      | none => exact index_key_bound_pure _ _ _
      | some after =>
        obtain ⟨reached, lookup, completed, outcome, finished, same⟩ :=
          NativeGoldPbsRadixLoop.advance_spec before call (run checked world).run.1 after advanced
        obtain ⟨_, _, _, _, _, _, _, _, _, _, callAt⟩ :=
          NativeGoldPbsRadixLoop.prepare_spec input half call prepared
        have extension := NativeGoldRadixFullExtension.completed_bounded ctx single batch before.memory world
          reached lookup completed outcome finished
          (by change call.input.config.bits.val ≤ 20; rw [callAt]; exact bits)
          (by change call.input.source.parameters.width.val ≤ 4 ∧ call.input.source.parameters.numVariables.val ≤ 21
              rw [callAt]; exact source)
          (by change call.input.helper.width.val ≤ 4 ∧ call.input.helper.numVariables.val ≤ 21
              rw [callAt]; exact helper)
        apply ih
        rw [same]
        exact NativeTranscriptFraming.of_extension framed extension

theorem pbs_after_hadamard_index_bound {Memory : Type}
    (ctx : NativeGoldPbsPrefixMarker.Context Memory) (memory : Memory) (world : World)
    (profile : NativeGoldProfileWire.Profile)
    (profileAt : NativeGoldProfileConstruction.build ctx.bundle.specification = .ok profile)
    (quiet : ∀ prepared workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (ctx.batch prepared workers state) current).run.2)
    (small : ∀ index : Fin 4, (ctx.bundle.specification.roles index).width.val ≤ 4 ∧
      (ctx.bundle.specification.roles index).numVariables.val ≤ 21)
    (n : ctx.setup.inner.config.n.val = 1024) (lwe : ctx.setup.inner.config.lwe.val = 728)
    (switching : ctx.setup.inner.ks.roots.val.length ≤ 64)
    (radixCap : ℕ)
    (radixBound : ∀ ntt : NativeGoldPbsNttLoop.Progress Memory, NativeTranscriptFraming.Framed ntt.parent →
      IndexKeyBound (NativeGoldPbsRadixLoop.loop (NativeGoldPbsPrefixMarker.radixInput ctx)
        ctx.single ctx.batch 0 2 ⟨ntt.parent, ntt.memory, []⟩) world radixCap) :
    IndexKeyBound (NativeGoldPbsPrefixMarker.afterHadamard ctx
      (run (NativeGoldClassicalPbsEntry.program profile (NativeGoldPbsPrefixMarker.roles ctx.bundle)
        ctx.setup ctx.statement ctx.proof ctx.runtime ctx.single memory) world).run.1) world (258 + radixCap) := by
  generalize initialAt : (run (NativeGoldClassicalPbsEntry.program profile (NativeGoldPbsPrefixMarker.roles ctx.bundle)
    ctx.setup ctx.statement ctx.proof ctx.runtime ctx.single memory) world).run.1 = initial
  unfold NativeGoldPbsPrefixMarker.afterHadamard
  split
  next parent inputs binding keys built prepared machine claim query terminal progress =>
    cases shapeAt : NativeGoldNttRelationWire.construct ctx.runtime.tables (NativeGoldPbsPrefixMarker.roles ctx.bundle 0) 1024 with
    | none => exact index_key_bound_pure _ _ _
    | some shape =>
      let pp := NativeGoldPbsPrefixMarker.roles ctx.bundle
      have outer := NativeGoldClassicalPbsEntry.program_origin profile pp ctx.setup ctx.statement ctx.proof
        ctx.runtime ctx.single memory world parent inputs _ initialAt
      have inner := NativeGoldPbsHadamardEntry.program_origin pp ctx.setup.inner ctx.statement ctx.proof.payload
        (NativeGoldClassicalPbsEntry.execution ctx.runtime parent) ctx.single memory world binding keys built _ outer.2.2.2.2.2.2.2
      obtain ⟨length, digits, decomposition, childCount, _, _⟩ := inner.2.1
      have entered := NativeGoldPbsPrefixMarker.initialized ctx.bundle profile ctx.setup
        ctx.statement ctx.proof ctx.runtime ctx.single memory world parent inputs binding keys built prepared
        machine claim query terminal progress profileAt initialAt small n lwe switching
      have headFramed : NativeTranscriptFraming.Framed progress.parent := by
        obtain ⟨frames, bytes, valid, _⟩ := entered
        exact ⟨frames, bytes, valid⟩
      have head := protocol_pbs_ntt_index_bound_258 ctx.bundle ctx.proof ctx.runtime ctx.batch world shape
        ⟨progress.parent, progress.memory, []⟩ shapeAt quiet small headFramed
        ctx.setup.inner.config length digits decomposition childCount
      apply index_key_bound_bind _ _ world 258 radixCap head
      cases result : (run (NativeGoldPbsNttLoop.loop ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.batch
          ctx.runtime.workerFuel 0 (NativeGoldPbsPrefixMarker.nttItems ctx.bundle ctx.proof)
          ⟨progress.parent, progress.memory, []⟩) world).run.1 with
      | stopped => exact index_key_bound_pure _ _ _
      | done ntt =>
        obtain ⟨nttFrames, nttBytes, nttValid, _⟩ := NativeGoldPbsPrefixMarker.ntt_avoiding ctx.bundle
          ctx.proof ctx.runtime ctx.batch world shape ⟨progress.parent, progress.memory, []⟩ ntt shapeAt result small entered
        apply index_key_bound_bind _ _ world radixCap 0 (radixBound ntt ⟨nttFrames, nttBytes, nttValid⟩)
        cases (run (NativeGoldPbsRadixLoop.loop (NativeGoldPbsPrefixMarker.radixInput ctx)
          ctx.single ctx.batch 0 2 ⟨ntt.parent, ntt.memory, []⟩) world).run.1 <;>
          exact index_key_bound_pure _ _ _
  next => exact index_key_bound_pure _ _ _

theorem pbs_prefix_index_bound {Memory : Type}
    (ctx : NativeGoldPbsPrefixMarker.Context Memory) (memory : Memory) (world : World)
    (quiet : ∀ prepared workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (ctx.batch prepared workers state) current).run.2)
    (small : ∀ index : Fin 4, (ctx.bundle.specification.roles index).width.val ≤ 4 ∧
      (ctx.bundle.specification.roles index).numVariables.val ≤ 21)
    (n : ctx.setup.inner.config.n.val = 1024) (lwe : ctx.setup.inner.config.lwe.val = 728)
    (switching : ctx.setup.inner.ks.roots.val.length ≤ 64)
    (entryCap radixCap : ℕ)
    (entryBound : ∀ profile, NativeGoldProfileConstruction.build ctx.bundle.specification = .ok profile →
      IndexKeyBound (NativeGoldClassicalPbsEntry.program profile (NativeGoldPbsPrefixMarker.roles ctx.bundle)
        ctx.setup ctx.statement ctx.proof ctx.runtime ctx.single memory) world entryCap)
    (radixBound : ∀ ntt : NativeGoldPbsNttLoop.Progress Memory, NativeTranscriptFraming.Framed ntt.parent →
      IndexKeyBound (NativeGoldPbsRadixLoop.loop (NativeGoldPbsPrefixMarker.radixInput ctx)
        ctx.single ctx.batch 0 2 ⟨ntt.parent, ntt.memory, []⟩) world radixCap) :
    IndexKeyBound (NativeGoldPbsPrefixMarker.program ctx memory) world (entryCap + (258 + radixCap)) := by
  unfold NativeGoldPbsPrefixMarker.program
  cases profileAt : NativeGoldProfileConstruction.build ctx.bundle.specification with
  | error => exact index_key_bound_pure _ _ _
  | ok profile =>
    exact index_key_bound_bind _ _ world entryCap (258 + radixCap) (entryBound profile profileAt)
      (pbs_after_hadamard_index_bound ctx memory world profile profileAt quiet small n lwe switching radixCap radixBound)

theorem pbs_prefix_index_bound_of_radix_child {Memory : Type}
    (ctx : NativeGoldPbsPrefixMarker.Context Memory) (memory : Memory) (world : World)
    (quiet : ∀ prepared workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (ctx.batch prepared workers state) current).run.2)
    (small : ∀ index : Fin 4, (ctx.bundle.specification.roles index).width.val ≤ 4 ∧
      (ctx.bundle.specification.roles index).numVariables.val ≤ 21)
    (n : ctx.setup.inner.config.n.val = 1024) (lwe : ctx.setup.inner.config.lwe.val = 728)
    (switching : ctx.setup.inner.ks.roots.val.length ≤ 64) (bits : ctx.setup.inner.config.brBits.val ≤ 20)
    (entryCap radixChildCap : ℕ)
    (entryBound : ∀ profile, NativeGoldProfileConstruction.build ctx.bundle.specification = .ok profile →
      IndexKeyBound (NativeGoldClassicalPbsEntry.program profile (NativeGoldPbsPrefixMarker.roles ctx.bundle)
        ctx.setup ctx.statement ctx.proof ctx.runtime ctx.single memory) world entryCap)
    (radixChild : ∀ half call parent (state : Memory),
      NativeGoldPbsRadixLoop.prepare (NativeGoldPbsPrefixMarker.radixInput ctx) half = some call →
      NativeTranscriptFraming.Framed parent →
      IndexKeyBound (NativeGoldRadixProgram.program
        (call.context (NativeGoldPbsPrefixMarker.radixInput ctx).runtime parent)
        ctx.single ctx.batch state) world radixChildCap) :
    IndexKeyBound (NativeGoldPbsPrefixMarker.program ctx memory) world
      (entryCap + (258 + radixChildCap * 2)) := by
  apply pbs_prefix_index_bound ctx memory world quiet small n lwe switching entryCap (radixChildCap * 2) entryBound
  intro ntt framed
  exact pbs_radix_loop_index_bound (NativeGoldPbsPrefixMarker.radixInput ctx) ctx.single ctx.batch world
    radixChildCap bits (NativeGoldPbsPrefixMarker.role_bounds ctx.bundle small 3)
    (NativeGoldPbsPrefixMarker.role_bounds ctx.bundle small 5) radixChild 0 2 ⟨ntt.parent, ntt.memory, []⟩ framed

theorem pbs_public_key_index_free (parameters : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (expected : Digest) (roots : NativePrefixCodec.Vector Digest) (world : World) :
    IndexKeyBound (NativeGoldPbsParameters.publicKey parameters expected roots) world 0 := by
  unfold NativeGoldPbsParameters.publicKey
  apply index_key_bound_bind _ _ world 0 0
    (brakedown_context_index_free NativeGoldBlockCode.description.row parameters world)
  cases (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) world).run.1 <;>
    exact index_key_bound_pure _ _ _

theorem pbs_check_tasks_index_free (tasks : List (NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored × (Unit → Bool)))
    (world : World) :
    IndexKeyBound (NativeGoldPbsValidation.checkTasks tasks) world 0 := by
  induction tasks with
  | nil => exact index_key_bound_pure _ _ _
  | cons task rest ih =>
    unfold NativeGoldPbsValidation.checkTasks
    split
    · apply index_key_bound_bind _ _ world 0 0
        (brakedown_context_index_free NativeGoldBlockCode.description.row task.1 world)
      cases (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row task.1) world).run.1 with
      | none => exact index_key_bound_pure _ _ _
      | some digest => exact ih
    · exact index_key_bound_pure _ _ _

theorem pbs_canonical_setup_index_free (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup)
    (world : World) :
    IndexKeyBound (NativeGoldPbsValidation.canonicalSetup pp setup) world 0 := by
  unfold NativeGoldPbsValidation.canonicalSetup
  split
  · exact index_key_bound_pure _ _ _
  · dsimp only
    apply index_key_bound_bind _ _ world 0 0 (pbs_check_tasks_index_free _ world)
    split
    · apply index_key_bound_bind _ _ world 0 0 (pbs_public_key_index_free _ _ _ world)
      cases (run (NativeGoldPbsParameters.publicKey (pp 2) setup.br.context setup.br.roots) world).run.1 with
      | none => exact index_key_bound_pure _ _ _
      | some keys =>
        exact index_key_bound_bind _ _ world 0 0 (pbs_public_key_index_free _ _ _ world)
          (index_key_bound_pure _ _ _)
    · exact index_key_bound_pure _ _ _

theorem pbs_validation_index_free (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup)
    (world : World) :
    IndexKeyBound (NativeGoldPbsValidation.validate pp setup) world 0 := by
  unfold NativeGoldPbsValidation.validate
  split
  · exact index_key_bound_pure _ _ _
  · split
    · exact index_key_bound_pure _ _ _
    · apply index_key_bound_bind _ _ world 0 0 (pbs_check_tasks_index_free _ world)
      split
      · exact index_key_bound_pure _ _ _
      · apply index_key_bound_bind _ _ world 0 0 (pbs_check_tasks_index_free _ world)
        split
        · exact index_key_bound_pure _ _ _
        · split
          · exact index_key_bound_pure _ _ _
          · split
            · exact index_key_bound_pure _ _ _
            · apply index_key_bound_bind _ _ world 0 0 (pbs_check_tasks_index_free _ world)
              split
              · exact index_key_bound_pure _ _ _
              · apply index_key_bound_bind _ _ world 0 0 (pbs_canonical_setup_index_free pp setup world)
                split <;> exact index_key_bound_pure _ _ _

theorem pbs_collect_index_free (parameters : List (NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored))
    (world : World) : IndexKeyBound (NativeGoldPbsParameters.collect parameters) world 0 := by
  induction parameters with
  | nil => exact index_key_bound_pure _ _ _
  | cons parameter rest ih =>
    unfold NativeGoldPbsParameters.collect
    apply index_key_bound_bind _ _ world 0 0 (brakedown_context_index_free NativeGoldBlockCode.description.row parameter world)
    cases (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameter) world).run.1 with
    | none => exact index_key_bound_pure _ _ _
    | some digest => exact index_key_bound_bind _ _ world 0 0 ih (index_key_bound_pure _ _ _)

theorem pbs_contexts_index_free (pp : NativeGoldPbsParameters.Roles) (world : World) :
    IndexKeyBound (NativeGoldPbsParameters.contexts pp) world 0 := by
  unfold NativeGoldPbsParameters.contexts
  apply index_key_bound_bind _ _ world 0 0 (pbs_collect_index_free _ world)
  cases (run (NativeGoldPbsParameters.collect (List.ofFn pp)) world).run.1 with
  | none => exact index_key_bound_pure _ _ _
  | some digests =>
    dsimp only
    split <;> exact index_key_bound_pure _ _ _

theorem pbs_inner_binding_index_free (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup)
    (statement : NativeGoldPbsSetupWire.Statement) (sources : NativeGoldPbsSetupWire.Sources)
    (parent : NativeTranscript.Transcript) (world : World) :
    IndexKeyBound (NativeGoldPbsInnerBinding.start pp setup statement sources parent) world 0 := by
  unfold NativeGoldPbsInnerBinding.start
  apply index_key_bound_bind _ _ world 0 0 (pbs_validation_index_free pp setup world)
  split
  · split
    · exact index_key_bound_pure _ _ _
    · split
      · exact index_key_bound_bind _ _ world 0 0 (pbs_contexts_index_free pp world) (index_key_bound_pure _ _ _)
      · exact index_key_bound_pure _ _ _
  · exact index_key_bound_pure _ _ _

theorem pbs_hadamard_entry_index_bound {NttChild RadixChild Memory : Type}
    (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup)
    (statement : NativeGoldPbsSetupWire.Statement) (proof : NativeGoldPbsHadamardEntry.Proof NttChild RadixChild)
    (execution : NativeGoldPbsHadamardEntry.Execution) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (cap : ℕ)
    (verified : ∀ binding length digits built,
      (run (NativeGoldPbsInnerBinding.start pp setup statement proof.sources execution.parent) world).run.1 = some binding →
      NativeGoldPbsValidation.decomposition setup.config = some (length, digits) →
      NativeGoldPbsHadamardContext.construct (NativeGoldPbsHadamardEntry.input pp setup proof.sources length)
        (NativeGoldPbsHadamardEntry.runtime execution binding proof) = some built →
      IndexKeyBound (NativeGoldRelationVerification.program built.context choose memory) world cap) :
    IndexKeyBound (NativeGoldPbsHadamardEntry.program pp setup statement proof execution choose memory) world cap := by
  unfold NativeGoldPbsHadamardEntry.program
  rw [← Nat.zero_add cap]
  refine index_key_bound_bind _ _ world 0 cap (pbs_inner_binding_index_free pp setup statement proof.sources execution.parent world) ?_
  cases bound : (run (NativeGoldPbsInnerBinding.start pp setup statement proof.sources execution.parent) world).run.1 with
  | none => exact index_key_bound_pure _ _ _
  | some binding =>
    change IndexKeyBound (NativeGoldPbsHadamardEntry.afterBinding pp setup proof execution binding choose memory) world cap
    unfold NativeGoldPbsHadamardEntry.afterBinding
    cases decomposed : NativeGoldPbsValidation.decomposition setup.config with
    | none => exact index_key_bound_pure _ _ _
    | some pair =>
      rcases pair with ⟨length, digits⟩
      dsimp only
      split
      · exact index_key_bound_pure _ _ _
      · rw [← Nat.zero_add cap]
        refine index_key_bound_bind _ _ world 0 cap (pbs_public_key_index_free (pp 2) setup.br.context setup.br.roots world) ?_
        cases (run (NativeGoldPbsParameters.publicKey (pp 2) setup.br.context setup.br.roots) world).run.1 with
        | none => exact index_key_bound_pure _ _ _
        | some keys =>
          dsimp only
          cases constructed : NativeGoldPbsHadamardContext.construct (NativeGoldPbsHadamardEntry.input pp setup proof.sources length)
              (NativeGoldPbsHadamardEntry.runtime execution binding proof) with
          | none => exact index_key_bound_pure _ _ _
          | some built =>
            exact index_key_bound_bind _ _ world cap 0 (verified binding length digits built bound decomposed constructed)
              (index_key_bound_pure _ _ _)

theorem classical_pbs_entry_index_bound {NttChild RadixChild Memory : Type}
    (profile : NativeGoldProfileWire.Profile) (pp : NativeGoldPbsParameters.Roles)
    (setup : NativeGoldClassicalPbsEntry.Expected) (statement : NativeGoldPbsSetupWire.Statement)
    (proof : NativeGoldClassicalPbsEntry.Proof NttChild RadixChild) (runtime : NativeGoldClassicalPbsEntry.Runtime)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (cap : ℕ)
    (hadamard : ∀ parent inputs, (run (NativeGoldProfileParent.start profile) world).run.1 = some parent →
      NativeGoldPbsPublicInputs.build setup.inner.config statement = some inputs →
      IndexKeyBound (NativeGoldPbsHadamardEntry.program pp setup.inner statement proof.payload
        (NativeGoldClassicalPbsEntry.execution runtime parent) choose memory) world cap) :
    IndexKeyBound (NativeGoldClassicalPbsEntry.program profile pp setup statement proof runtime choose memory) world cap := by
  have identifier : IndexKeyBound (NativeGoldProfileParent.identifier profile) world 0 := by
    refine ⟨∅, by simp, ?_⟩
    intro key offset raw _ observed
    rw [NativeGoldProfileParent.identifier_exact] at observed
    simp at observed
  have start : IndexKeyBound (NativeGoldProfileParent.start profile) world 0 := by
    unfold NativeGoldProfileParent.start
    split
    · exact index_key_bound_bind _ _ world 0 0 identifier (index_key_bound_pure _ _ _)
    · exact index_key_bound_pure _ _ _
  unfold NativeGoldClassicalPbsEntry.program
  split
  · exact index_key_bound_pure _ _ _
  · rw [← Nat.zero_add cap]
    refine index_key_bound_bind _ _ world 0 cap identifier ?_
    split
    · exact index_key_bound_pure _ _ _
    · rw [← Nat.zero_add cap]
      refine index_key_bound_bind _ _ world 0 cap start ?_
      cases initialized : (run (NativeGoldProfileParent.start profile) world).run.1 with
      | none => exact index_key_bound_pure _ _ _
      | some parent =>
        change IndexKeyBound (NativeGoldClassicalPbsEntry.afterParent pp setup statement proof runtime parent choose memory) world cap
        unfold NativeGoldClassicalPbsEntry.afterParent
        split
        · exact index_key_bound_pure _ _ _
        · rw [← Nat.zero_add cap]
          refine index_key_bound_bind _ _ world 0 cap (pbs_validation_index_free pp setup.inner world) ?_
          split
          · exact index_key_bound_pure _ _ _
          · split
            · exact index_key_bound_pure _ _ _
            · cases formed : NativeGoldPbsPublicInputs.build setup.inner.config statement with
              | none => exact index_key_bound_pure _ _ _
              | some inputs =>
                exact index_key_bound_bind _ _ world cap 0 (hadamard parent inputs initialized formed)
                  (index_key_bound_pure _ _ _)

theorem single_zero_index_free (parent : NativeTranscript.Transcript)
    (shape : NativeGoldPackedShape.Shape) (proof : NativeGoldPackedZeroWire.Instance)
    (fuel : ℕ) (world : World) (framed : NativeTranscriptFraming.Framed parent)
    (small : NativeGoldSingleZeroFrameBounds.Small shape) :
    IndexKeyBound (NativeGoldSingleZeroVerifier.steps shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof)) world 0 := by
  let initial := NativeGoldSingleZeroVerifier.initial parent shape proof
  let Clean := fun (machine : NativeGoldSingleZeroVerifier.Machine) =>
    match machine.inner.control with
    | .sampling _ field => NativeIndexInputView.parse field.phase.pending.input = none
    | _ => True
  let CleanLog := fun (log : List NativeTranscript.Observation) => ∀ key offset raw,
    NativeTranscript.Observation.output key offset raw ∈ log → NativeIndexInputView.parse key = none
  refine ⟨∅, by simp, ?_⟩
  intro key offset raw parsed observed
  rw [NativeGoldSingleZeroVerifier.run_steps] at observed
  have sequence : ∀ fuel, Clean (NativeGoldSingleZeroVerifier.execute shape proof fuel initial world).1 ∧
      CleanLog (NativeGoldSingleZeroVerifier.execute shape proof fuel initial world).2 := by
    cases checked : NativeGoldSingleZeroWire.begin parent shape proof with
    | error reason =>
      have failed : ∃ error, initial.inner.control = .failed error := by
        simp only [initial, NativeGoldSingleZeroVerifier.initial, checked]
        exact ⟨_, rfl⟩
      intro count
      rw [NativeGoldSingleZeroVerifier.execute_terminal shape proof count initial world (Or.inr failed)]
      obtain ⟨error, same⟩ := failed
      exact ⟨by simp only [Clean, same], fun _ _ _ impossible => by cases impossible⟩
    | ok pair =>
      obtain ⟨bound, info⟩ := pair
      have first := (NativeGoldSingleZeroWire.begin_spec parent bound shape proof info checked).2.1
      intro count
      induction count with
      | zero =>
        exact ⟨by simp only [NativeGoldSingleZeroVerifier.execute, Clean, initial, NativeGoldSingleZeroVerifier.initial, checked],
          fun _ _ _ impossible => by cases impossible⟩
      | succ count ih =>
        let machine := (NativeGoldSingleZeroVerifier.execute shape proof count initial world).1
        let tick := NativeGoldSingleZeroVerifier.tickExecute shape proof machine world
        have next : Clean tick.1 ∧ CleanLog tick.2 := by
          cases control : machine.inner.control with
          | finished claims | failed reason =>
            exact ⟨by simpa only [tick, NativeGoldSingleZeroVerifier.tickExecute, control] using ih.1,
              fun _ _ _ impossible => by rw [show tick.2 = [] from by simp only [tick, NativeGoldSingleZeroVerifier.tickExecute, control]] at impossible; cases impossible⟩
          | ready phase =>
            cases prepared : NativeGoldSingleZeroVerifier.prepare phase shape proof machine with
            | inl stopped =>
              have status := (NativeGoldSingleZeroFieldInvariant.prepare_history_shape phase shape proof machine (.inl stopped) prepared).2
              refine ⟨?_, ?_⟩
              · simp only [tick, NativeGoldSingleZeroVerifier.tickExecute, control, prepared, Clean]
                cases stoppedAt : stopped.inner.control <;> simp only [stoppedAt] at status ⊢
              · intro key offset raw observed
                simp only [tick, NativeGoldSingleZeroVerifier.tickExecute, control, prepared, List.not_mem_nil] at observed
            | inr pair =>
              obtain ⟨bound, request⟩ := pair
              obtain ⟨extension, fits⟩ := NativeGoldSingleZeroTranscriptExtension.initialized_request_framing
                parent shape proof count world small phase bound request prepared first
              have preparedFramed := NativeTranscriptFraming.of_extension framed
                (extension.trans (NativePrimeIndexExtension.prime_prepare request.before .vector))
              obtain ⟨frames, encoded, valid⟩ := preparedFramed
              have clean : NativeIndexInputView.parse (NativePrimeRequest.phase NativeFields.goldilocksModulus
                  request.before .vector request.label request.count).pending.input = none :=
                NativeIndexInputView.field_parse_none _ frames encoded valid request.label fits _ _
              refine ⟨?_, ?_⟩
              · simpa only [tick, NativeGoldSingleZeroVerifier.tickExecute, control, prepared, Clean] using (show NativeIndexInputView.parse
                  (NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.goldilocksModulus
                    request.before .vector request.label request.count) request.count.val).phase.pending.input = none from clean)
              · intro key offset raw observed
                simp only [tick, NativeGoldSingleZeroVerifier.tickExecute, control, prepared, List.mem_singleton, reduceCtorEq] at observed
          | sampling request field =>
            have clean : NativeIndexInputView.parse field.phase.pending.input = none := by
              have previous : Clean machine := ih.1
              simpa only [Clean, control] using previous
            have noKeys := field_drive_index_free NativeFields.goldilocksModulus 1 field world clean
            obtain ⟨keys, size, covered⟩ := noKeys
            have empty : keys = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
            constructor
            · simp only [tick, NativeGoldSingleZeroVerifier.tickExecute, control,
                NativeFieldVector.driveExecute, NativeFieldVector.finishExecute]
              by_cases complete : (NativeFieldVector.execute NativeFields.goldilocksModulus 1 field world).1.remaining = 0
              · simp only [complete, ite_true, NativeGoldSingleZeroVerifier.afterField, NativeGoldPackedZeroVerifier.afterField]
                repeat' first | exact True.intro | split
              · simp only [complete, ite_false, NativeGoldSingleZeroVerifier.afterField,
                  NativeGoldPackedZeroVerifier.afterField, Clean]
                rw [(NativeTranscriptExtension.execute_fields _ 1 field world).1]
                exact clean
            · intro key offset raw observed
              cases parsed : NativeIndexInputView.parse key with
              | none => rfl
              | some value =>
                have input := covered key offset raw (by rw [parsed]; rfl) (by
                  rw [NativeFieldVector.run_drive]
                  simpa only [tick, NativeGoldSingleZeroVerifier.tickExecute, control] using observed)
                rw [empty] at input
                exact (Finset.notMem_empty key input).elim
        rw [NativeGoldSingleZeroVerifier.execute_add]
        constructor
        · exact next.1
        · intro key offset raw observed
          rcases List.mem_append.mp observed with earlier | later
          · exact ih.2 key offset raw earlier
          · exact next.2 key offset raw (by simpa only [NativeGoldSingleZeroVerifier.execute, List.append_nil] using later)
  have clean := (sequence fuel).2 key offset raw observed
  rw [clean] at parsed
  cases parsed

theorem relation_preflight_index_free (ctx : NativeGoldRelationVerification.Context) (world : World) :
    IndexKeyBound (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row ctx.parent ctx.shape
      ctx.sources ctx.proof.values ctx.proof.openings.val.length) world 0 := by
  unfold NativeGoldRelationPreflight.begin
  split
  · split
    · apply index_key_bound_bind _ _ world 0 0 (shared_contexts_index_free _ ctx.sources.val world)
      cases (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row ctx.sources.val) world).run.1 with
      | none => exact index_key_bound_pure _ _ _
      | some keys =>
        dsimp only
        split <;> exact index_key_bound_pure _ _ _
    · exact index_key_bound_pure _ _ _
  · exact index_key_bound_pure _ _ _

theorem relation_verification_index_bound {Memory : Type} (ctx : NativeGoldRelationVerification.Context)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (choose work workers state) current).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (small : NativeGoldSingleZeroFrameBounds.Small ctx.shape) (factors : ctx.shape.numFactors.val ≤ 2^21)
    (sources : ∀ source ∈ ctx.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21)
    (zero : ∀ prepared : NativeGoldRelationPreflight.Prepared, NativeTranscriptFraming.Framed prepared.parent →
      IndexKeyBound (NativeGoldSingleZeroVerifier.steps ctx.shape ctx.proof.zero ctx.zeroFuel
        (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero)) world 0) :
    IndexKeyBound (NativeGoldRelationVerification.program ctx choose memory) world ctx.sources.val.length := by
  unfold NativeGoldRelationVerification.program
  rw [← Nat.zero_add ctx.sources.val.length]
  refine index_key_bound_bind _ _ world 0 ctx.sources.val.length (relation_preflight_index_free ctx world) ?_
  rcases preflight : (run (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row ctx.parent ctx.shape
    ctx.sources ctx.proof.values ctx.proof.openings.val.length) world).run.1 with ⟨before, selected⟩
  cases selected with
  | none => exact index_key_bound_pure _ _ _
  | some prepared =>
    have parent := NativeGoldRelationTranscriptExtension.preflight ctx world before prepared preflight small factors
    let start := NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero
    let steps := NativeGoldSingleZeroVerifier.steps ctx.shape ctx.proof.zero ctx.zeroFuel start
    change IndexKeyBound (NativeGoldRelationVerification.continueProgram ctx prepared start ctx.zeroFuel choose memory) world _
    unfold NativeGoldRelationVerification.continueProgram
    rw [← Nat.zero_add ctx.sources.val.length]
    refine index_key_bound_bind _ _ world 0 ctx.sources.val.length
      (zero prepared (NativeTranscriptFraming.of_extension framed parent)) ?_
    have zeroExt : NativeTranscriptExtension.Extends prepared.parent (run steps world).run.1.inner.state.transcript := by
      unfold steps start
      rw [NativeGoldSingleZeroVerifier.run_steps]
      exact NativeGoldSingleZeroTranscriptExtension.execute_extension prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world small
    unfold NativeGoldRelationVerification.afterZero
    split
    all_goals try exact index_key_bound_pure _ _ _
    rename_i claim _
    split
    · exact index_key_bound_pure _ _ _
    · rename_i bound terminal
      split
      · exact index_key_bound_pure _ _ _
      · rename_i query _
        have ext := NativeGoldRelationTranscriptExtension.terminal _ ctx.shape claim ctx.proof.values bound terminal small.1 factors
        have valid := NativeTranscriptFraming.of_extension framed (parent.trans (zeroExt.trans ext))
        let items := NativeGoldRelationVerification.items ctx
        have itemSmall (item : NativeGoldRelationOpenings.Item) (member : item ∈ items) :
            item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 :=
          sources item.1.1 (List.of_mem_zip (List.of_mem_zip member).1).1
        obtain ⟨keys, size, covered⟩ := checked_single_relation_loop_index_bound ctx.tables query ctx.fieldFuel
          choose ctx.workerFuel world quiet items itemSmall 0 ⟨bound, memory, []⟩ valid
        have count : items.length ≤ ctx.sources.val.length := by
          simp only [items, NativeGoldRelationVerification.items, List.length_zip]
          exact (Nat.min_le_left _ _).trans (Nat.min_le_left _ _)
        exact index_key_bound_bind _ _ world ctx.sources.val.length 0
          ⟨keys, size.trans count, covered⟩ (index_key_bound_pure _ _ _)

theorem hadamard_relation_index_bound {Memory : Type}
    (input : NativeGoldPbsHadamardContext.Input) (runtime : NativeGoldPbsHadamardContext.Runtime)
    (built : NativeGoldPbsHadamardContext.Built) (constructed : NativeGoldPbsHadamardContext.construct input runtime = some built)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (choose work workers state) current).run.2)
    (framed : NativeTranscriptFraming.Framed runtime.parent)
    (width : input.coefficients.width.val ≤ 4)
    (evaluation : input.evaluations.width.val ≤ 4 ∧ input.evaluations.numVariables.val ≤ 21)
    (keysSmall : input.key.width.val ≤ 4 ∧ input.key.numVariables.val ≤ 21) :
    IndexKeyBound (NativeGoldRelationVerification.program built.context choose memory) world 257 := by
  have fields := NativeGoldPbsHadamardContext.construct_spec input runtime built constructed
  have counts := NativeGoldPbsHadamardContext.counts input runtime built constructed
  have digitCap := counts.2.1
  have factorCount := counts.2.2.2.2.2.1
  have sourceCount := counts.2.2.2.2.2.2.1
  have cap : built.context.sources.val.length ≤ 257 := by omega
  have factors : built.context.shape.numFactors.val ≤ 2^21 := by omega
  obtain ⟨capacity, _, shapeWidth, _, terms⟩ := NativeGoldPbsHadamardShape.build_spec _ _ _ _ fields.2.2.1
  have small : NativeGoldSingleZeroFrameBounds.Small built.context.shape := by
    apply NativeGoldSingleZeroFrameBounds.of_bounds _
    · rw [shapeWidth]
      exact width
    · rw [terms, List.length_append, List.length_ofFn, List.length_singleton]
      have pairs := counts.2.2.1
      omega
    · intro term member
      rw [terms] at member
      rcases List.mem_append.mp member with pair | output
      · obtain ⟨index, rfl⟩ := List.mem_ofFn.mp pair
        change 2 ≤ 1024
        decide
      · obtain rfl := List.mem_singleton.mp output
        change 1 ≤ 1024
        decide
  obtain ⟨_, listed⟩ := NativeGoldPbsHadamardSources.build_spec _ _ _ _ _ _ fields.2.2.2.1
  have sources (source : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)
      (member : source ∈ built.context.sources.val) :
      source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    rw [listed, NativeGoldPbsHadamardSources.ordered] at member
    obtain ⟨index, same⟩ := List.mem_ofFn.mp member
    rw [← same]
    split
    · exact evaluation
    · exact keysSmall
  obtain ⟨keys, size, covered⟩ := relation_verification_index_bound built.context choose memory world quiet
    (fields.2.2.2.2.2.1.symm ▸ framed) small factors sources
    (fun prepared valid => single_zero_index_free prepared.parent built.context.shape built.context.proof.zero
      built.context.zeroFuel world valid small)
  exact ⟨keys, size.trans cap, covered⟩

theorem checked_classical_pbs_entry_index_bound {Memory : Type}
    (ctx : NativeGoldPbsPrefixMarker.Context Memory) (memory : Memory) (world : World)
    (profile : NativeGoldProfileWire.Profile)
    (profileAt : NativeGoldProfileConstruction.build ctx.bundle.specification = .ok profile)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (ctx.single work workers state) current).run.2)
    (small : ∀ index : Fin 4, (ctx.bundle.specification.roles index).width.val ≤ 4 ∧
      (ctx.bundle.specification.roles index).numVariables.val ≤ 21)
    (n : ctx.setup.inner.config.n.val = 1024) (lwe : ctx.setup.inner.config.lwe.val = 728)
    (switching : ctx.setup.inner.ks.roots.val.length ≤ 64) :
    IndexKeyBound (NativeGoldClassicalPbsEntry.program profile (NativeGoldPbsPrefixMarker.roles ctx.bundle)
      ctx.setup ctx.statement ctx.proof ctx.runtime ctx.single memory) world 257 := by
  let pp := NativeGoldPbsPrefixMarker.roles ctx.bundle
  apply classical_pbs_entry_index_bound profile pp ctx.setup ctx.statement ctx.proof ctx.runtime ctx.single memory world 257
  intro parent inputs started formed
  let execution := NativeGoldClassicalPbsEntry.execution ctx.runtime parent
  apply pbs_hadamard_entry_index_bound pp ctx.setup.inner ctx.statement ctx.proof.payload execution ctx.single memory world 257
  intro binding length digits built bound _ constructed
  let input := NativeGoldPbsHadamardEntry.input pp ctx.setup.inner ctx.proof.payload.sources length
  let runtime := NativeGoldPbsHadamardEntry.runtime execution binding ctx.proof.payload
  have counts := NativeGoldPbsHadamardContext.counts input runtime built constructed
  have binary : ctx.setup.inner.br.roots.val.length ≤ 128 := by
    have same : ctx.setup.inner.br.roots.val.length = 2 * built.digits.val := counts.2.2.2.2.1
    have cap := counts.2.1
    omega
  obtain ⟨frames, encoded, valid, _⟩ := NativeGoldKeySwitchInputAncestor.initialized_marker_absent
    ctx.bundle.specification profile world parent profileAt started pp ctx.setup.inner ctx.statement
    ctx.proof.payload.sources binding bound inputs formed n lwe binary switching
  exact hadamard_relation_index_bound input runtime built constructed ctx.single memory world quiet ⟨frames, encoded, valid⟩
    (NativeGoldPbsPrefixMarker.role_bounds ctx.bundle small 0).1
    (NativeGoldPbsPrefixMarker.role_bounds ctx.bundle small 1)
    (NativeGoldPbsPrefixMarker.role_bounds ctx.bundle small 2)

theorem checked_pbs_prefix_index_bound {Memory : Type}
    (ctx : NativeGoldPbsPrefixMarker.Context Memory) (memory : Memory) (world : World)
    (quietSingle : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (ctx.single work workers state) current).run.2)
    (quietBatch : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (ctx.batch work workers state) current).run.2)
    (small : ∀ index : Fin 4, (ctx.bundle.specification.roles index).width.val ≤ 4 ∧
      (ctx.bundle.specification.roles index).numVariables.val ≤ 21)
    (n : ctx.setup.inner.config.n.val = 1024) (lwe : ctx.setup.inner.config.lwe.val = 728)
    (switching : ctx.setup.inner.ks.roots.val.length ≤ 64) (bits : ctx.setup.inner.config.brBits.val ≤ 20)
    (budget : ctx.setup.inner.config.repetitions.val ≤ 2^14) :
    IndexKeyBound (NativeGoldPbsPrefixMarker.program ctx memory) world 2098185 := by
  rw [show (2098185 : ℕ) = 257 + (258 + (2^20 + 259) * 2) by decide]
  apply pbs_prefix_index_bound_of_radix_child ctx memory world quietBatch small n lwe switching bits
    257 (2^20 + 259)
    (fun profile built => checked_classical_pbs_entry_index_bound ctx memory world profile built quietSingle small n lwe switching)
  intro half call parent state prepared framed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, same⟩ :=
    NativeGoldPbsRadixLoop.prepare_spec (NativeGoldPbsPrefixMarker.radixInput ctx) half call prepared
  exact checked_radix_program_index_bound _ ctx.single ctx.batch state world quietSingle quietBatch framed
    (by change call.input.source.parameters.width.val ≤ 4 ∧ call.input.source.parameters.numVariables.val ≤ 21
        rw [same]; exact NativeGoldPbsPrefixMarker.role_bounds ctx.bundle small 3)
    (by change call.input.helper.width.val ≤ 4 ∧ call.input.helper.numVariables.val ≤ 21
        rw [same]; exact NativeGoldPbsPrefixMarker.role_bounds ctx.bundle small 5)
    (by change call.input.config.bits.val ≤ 20; rw [same]; exact bits)
    (by change call.input.config.repetitions.val ≤ 2^14; rw [same]; exact budget)

theorem accumulator_compression_index_free (width : NativeUsizeMessage.Usize) (fuel count : ℕ)
    (world : World) (before : NativeGoldNttRelationSampling.Compression)
    (framed : NativeTranscriptFraming.Framed before.parent) :
    IndexKeyBound (NativeGoldAccumulatorSampling.compress width fuel count before) world 0 := by
  induction count generalizing before with
  | zero => exact index_key_bound_pure _ _ _
  | succ remaining ih =>
    let request := NativeGoldAccumulatorSampling.request width before.parent
    let sample := NativeGoldNttRelationSampling.sample fuel request
    have fits : request.label.length < TranscriptFrame.lengthLimit := by
      change (NativeTranscript.utf8 "accumulator independent lane challenges").length < TranscriptFrame.lengthLimit
      decide +kernel
    have prepared := NativeTranscriptFraming.of_extension framed
      (NativePrimeIndexExtension.prime_prepare before.parent .vector)
    have head : IndexKeyBound sample world 0 :=
      field_request_index_free _ fuel before.parent .vector request.label request.count fits world prepared
    change IndexKeyBound (OracleProgram.bind sample _) world (0 + 0)
    apply index_key_bound_bind _ _ world 0 0 head
    cases stepped : NativeGoldNttRelationSampling.step before request (run sample world).run.1 with
    | suspended state => exact index_key_bound_pure _ _ _
    | invalid draw => exact index_key_bound_pure _ _ _
    | next after =>
      obtain ⟨state, parent, pair, status, _, same⟩ :=
        NativeGoldNttRelationSampling.step_spec before after request (run sample world).run.1 stepped
      apply ih
      rw [same]
      exact NativeTranscriptFraming.of_extension framed
        (NativePrimeIndexExtension.prime_finished _ fuel before.parent .vector request.label request.count
          world fits state parent status)

theorem accumulator_binding_index_free (ctx : NativeGoldAccumulatorProgram.Context) (world : World) :
    IndexKeyBound (NativeGoldAccumulatorWire.binding ctx.parent ctx.shape ctx.initial ctx.final ctx.sources) world 0 := by
  unfold NativeGoldAccumulatorWire.binding
  split
  · exact index_key_bound_pure _ _ _
  · split
    · let contexts := NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row ctx.sources.val
      apply index_key_bound_bind _ _ world 0 0 (shared_contexts_index_free _ _ world)
      cases (run contexts world).run.1 with
      | none => exact index_key_bound_pure _ _ _
      | some keys =>
        dsimp only
        split <;> exact index_key_bound_pure _ _ _
    · exact index_key_bound_pure _ _ _

theorem accumulator_opening_loop_index_bound {Memory : Type}
    (ctx : NativeGoldAccumulatorProgram.Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (world : World) (calls : List NativeGoldNttRelationOpenings.Call)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (batch work workers state) current).run.2)
    (small : ∀ call ∈ calls, call.source.parameters.width.val ≤ 4 ∧
      call.source.parameters.numVariables.val ≤ 21 ∧ call.query.val.length ≤ 2^21)
    (before : NativeGoldNttRelationOpenings.Progress Memory) (framed : NativeTranscriptFraming.Framed before.parent) :
    IndexKeyBound (NativeGoldAccumulatorOpenings.loop ctx.tables ctx.fieldFuel batch ctx.workerFuel calls before) world calls.length := by
  induction calls generalizing before with
  | nil => exact index_key_bound_pure _ _ _
  | cons call rest ih =>
    let pcs := call.context ctx.tables ctx.fieldFuel before.parent
    let checked := NativeGoldBatchPcsProgram.program pcs batch ctx.workerFuel before.memory
    obtain ⟨width, arity, count⟩ := small call List.mem_cons_self
    have first : IndexKeyBound checked world 1 := by
      apply batch_opening_index_keys pcs world batch ctx.workerFuel before.memory quiet
      intro bound boundAt
      obtain ⟨checked, digest, _, same, _⟩ := NativeGoldBatchBinding.bound_origin
        NativeGoldBlockCode.description.row pcs.parameters pcs.parent pcs.root pcs.queries pcs.values world bound boundAt
      have size := NativeGoldBatchCheckedFrames.metadata_length pcs width (arity.trans_lt (by decide)) checked
      have fits := size.trans_lt ((Nat.add_le_add_left (Nat.mul_le_mul_left 20466 count) 146).trans_lt
        (by decide +kernel : 146 + 20466 * 2^21 < TranscriptFrame.lengthLimit))
      rw [same]
      exact NativeTranscriptFraming.of_extension framed
        ((NativeGoldBatchTranscriptExtension.bind_many pcs.parent digest pcs.root pcs.queries pcs.values fits).trans
          (NativePrimeIndexExtension.prime_prepare _ .vector))
    rw [List.length_cons, Nat.add_comm rest.length 1]
    change IndexKeyBound (OracleProgram.bind checked _) world (1 + rest.length)
    apply index_key_bound_bind _ _ world 1 rest.length first
    cases advanced : NativeGoldNttRelationOpenings.advance before call (run checked world).run.1 with
    | none => exact index_key_bound_pure _ _ _
    | some after =>
      obtain ⟨work, completion, next, completed, accepted, same⟩ :=
        NativeGoldNttRelationOpenings.advance_spec before call (run checked world).run.1 after advanced
      have extension := NativeGoldBatchCheckedFrames.accepted_extension pcs batch ctx.workerFuel before.memory
        world work completion completed next accepted width arity count
      apply ih (fun call member => small call (List.mem_cons_of_mem _ member))
      rw [same]
      exact NativeTranscriptFraming.of_extension framed extension

theorem accumulator_program_index_bound {Memory : Type}
    (ctx : NativeGoldAccumulatorProgram.Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (batch work workers state) current).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (polynomial : ctx.shape.polynomialSize.val ≤ 1024) (rows : NativeGoldAccumulatorWire.rowVariables ctx.shape ≤ 21)
    (sources : ∀ source ∈ ctx.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21) :
    IndexKeyBound (NativeGoldAccumulatorProgram.program ctx batch memory) world 7 := by
  unfold NativeGoldAccumulatorProgram.program
  apply index_key_bound_bind _ _ world 0 7 (accumulator_binding_index_free ctx world)
  cases boundAt : (run (NativeGoldAccumulatorWire.binding ctx.parent ctx.shape ctx.initial ctx.final ctx.sources) world).run.1 with
  | none => exact index_key_bound_pure _ _ _
  | some bound =>
    have boundExtension := NativeGoldAccumulatorTranscriptExtension.binding ctx world bound boundAt polynomial
    have boundFramed := NativeTranscriptFraming.of_extension framed boundExtension
    have sampling : IndexKeyBound (NativeGoldAccumulatorProgram.queryProgram ctx bound) world 0 :=
      accumulator_compression_index_free bound.first.parameters.width ctx.fieldFuel bound.first.parameters.numVariables.val
        world ⟨bound.parent, []⟩ boundFramed
    apply index_key_bound_bind _ _ world 0 7 sampling
    cases sampled : (run (NativeGoldAccumulatorProgram.queryProgram ctx bound) world).run.1 with
    | suspended => exact index_key_bound_pure _ _ _
    | invalid => exact index_key_bound_pure _ _ _
    | done compression =>
      unfold NativeGoldAccumulatorProgram.afterBase
      dsimp only
      cases familiesAt : NativeGoldAccumulatorQueries.families ctx.shape bound.first.parameters.width compression.pairs with
      | none => exact index_key_bound_pure _ _ _
      | some raw =>
        dsimp only
        cases packedAt : NativeGoldAccumulatorQueries.packed raw with
        | none => exact index_key_bound_pure _ _ _
        | some packed =>
          let queries : NativeGoldAccumulatorProgram.Queries := ⟨bound, compression, raw, packed⟩
          dsimp only
          by_cases counts : NativeGoldAccumulatorProgram.proofCounts ctx queries = true
          · have checks : NativeGoldAccumulatorProgram.proofCounts ctx ⟨bound, compression, raw, packed⟩ = true := counts
            rw [ite_eq_left checks]
            cases expectedAt : NativeGoldAccumulatorChecks.prepare ctx.shape ctx.initial ctx.final compression.pairs ctx.proof.values with
            | none => exact index_key_bound_pure _ _ _
            | some expected =>
              dsimp only
              cases acceptedAt : NativeGoldAccumulatorChecks.check expected ctx.proof.values with
              | none => exact index_key_bound_pure _ _ _
              | some accepted =>
                cases accepted with
                | false => exact index_key_bound_pure _ _ _
                | true =>
                  have lengths := (NativeGoldAccumulatorProgram.packed_counts raw packed packedAt).trans
                    (NativeGoldAccumulatorQueries.families_counts ctx.shape bound.first.parameters.width compression.pairs raw familiesAt)
                  have families (family : NativePrefixCodec.Vector NativeGoldPcsWire.Query) (member : family ∈ queries.packed.val) :
                      family.val.length ≤ 2^21 := by
                    have length : family.val.length ∈ packed.val.map (fun item => item.val.length) :=
                      List.mem_map_of_mem member
                    rw [lengths] at length
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at length
                    rcases length with same | same | same | same | same | same | same <;> omega
                  have sampledExtension := NativeGoldAccumulatorTranscriptExtension.compression bound.first.parameters.width
                    ctx.fieldFuel bound.first.parameters.numVariables.val ⟨bound.parent, []⟩ world compression sampled
                  let calls := NativeGoldAccumulatorProgram.calls ctx queries
                  have small := NativeGoldAccumulatorTranscriptExtension.calls_small ctx queries sources families
                  obtain ⟨keys, size, covered⟩ := accumulator_opening_loop_index_bound ctx batch world calls quiet small
                    ⟨compression.parent, memory, []⟩ (NativeTranscriptFraming.of_extension boundFramed sampledExtension)
                  simp only [NativeGoldAccumulatorProgram.proofCounts, Bool.and_eq_true, decide_eq_true_eq] at counts
                  have openings : ctx.proof.openings.val.length = 7 := counts.1.2
                  have cap : calls.length ≤ 7 := by
                    simp only [calls, NativeGoldAccumulatorProgram.calls, List.length_map, List.length_zipIdx, List.length_zip, openings]
                    exact Nat.min_le_right _ _
                  exact index_key_bound_bind _ _ world 7 0 ⟨keys, size.trans cap, covered⟩ (index_key_bound_pure _ _ _)
          · have checks : NativeGoldAccumulatorProgram.proofCounts ctx ⟨bound, compression, raw, packed⟩ ≠ true := counts
            rw [ite_eq_right checks]
            exact index_key_bound_pure _ _ _

theorem monomial_preparation_index_free (ctx : NativeGoldMonomialPreparation.Context) (world : World) :
    IndexKeyBound (NativeGoldMonomialPreparation.program ctx) world 0 := by
  have binding : IndexKeyBound (NativeGoldMonomialWire.binding ctx.tables ctx.parent ctx.plan ctx.evaluations ctx.coefficients)
      world 0 := by
    unfold NativeGoldMonomialWire.binding
    split
    · exact index_key_bound_pure _ _ _
    · split
      · exact index_key_bound_pure _ _ _
      · split
        · split
          · exact index_key_bound_pure _ _ _
          · let row := NativeGoldBlockCode.description.row
            apply index_key_bound_bind _ _ world 0 0 (shared_contexts_index_free row ctx.coefficients.val world)
            cases (run (NativeSharedLookupParent.contexts row ctx.coefficients.val) world).run.1 with
            | none => exact index_key_bound_pure _ _ _
            | some keys =>
              dsimp only
              split
              · apply index_key_bound_bind _ _ world 0 0 (brakedown_context_index_free row ctx.evaluations world)
                cases (run (NativeBrakedownContext.context row ctx.evaluations) world).run.1 with
                | none => exact index_key_bound_pure _ _ _
                | some digest =>
                  dsimp only
                  split <;> exact index_key_bound_pure _ _ _
              · exact index_key_bound_pure _ _ _
        · exact index_key_bound_pure _ _ _
  unfold NativeGoldMonomialPreparation.program
  apply index_key_bound_bind _ _ world 0 0 binding
  cases (run (NativeGoldMonomialWire.binding ctx.tables ctx.parent ctx.plan ctx.evaluations ctx.coefficients) world).run.1 <;>
    exact index_key_bound_pure _ _ _

theorem monomial_ntt_bounds (ctx : NativeGoldMonomialPreparation.Context) (world : World)
    (start : NativeGoldMonomialPreparation.Start)
    (prepared : (run (NativeGoldMonomialPreparation.program ctx) world).run.1 = .prepared start)
    (polynomial : ctx.plan.n.val ≤ 1024)
    (small : ctx.evaluations.width.val ≤ 4 ∧ ctx.evaluations.numVariables.val ≤ 21) :
    start.shape.width.val ≤ 4 ∧ start.shape.polynomialSize.val ≤ 1024 ∧
      (∀ source ∈ start.evaluations.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21) ∧
      (∀ item ∈ NativeGoldMonomialPreparation.items ctx start,
        (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
        (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21)) ∧
      (NativeGoldMonomialPreparation.items ctx start).length ≤ 2 ∧ ctx.proof.openings.val.length = 2 := by
  have original := NativeGoldMonomialPreparation.program_origin ctx world start prepared
  have binding := NativeGoldMonomialWire.binding_origin ctx.tables ctx.parent ctx.plan ctx.evaluations ctx.coefficients
    world start.bound original.1
  have geometry := binding.2.1
  simp only [NativeGoldMonomialWire.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at geometry
  have evaluation (source : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) (member : source ∈ start.evaluations.val) :
      source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    rw [original.2.2.2.1] at member
    obtain ⟨root, _, same⟩ := List.mem_map.mp member
    cases same
    exact small
  have shape := NativeGoldNttRelationWire.construct_spec _ _ _ start.shape original.2.2.1
  have counts := NativeGoldMonomialWire.counts_spec ctx.evaluations ctx.proof original.2.1
  refine ⟨by rw [shape.2.1]; exact small.1, by rw [shape.1]; exact polynomial, evaluation, ?_, ?_, counts.2.2.2.1⟩
  · intro item member
    have pair := List.of_mem_zip (List.of_mem_zip member).1
    have fields := geometry.2.2 _ pair.1
    exact ⟨by rw [fields.1, fields.2, ← geometry.2.1]; exact small, evaluation _ pair.2⟩
  · simp only [NativeGoldMonomialPreparation.items, List.length_zip, counts.2.1]
    exact Nat.min_le_right _ _

theorem monomial_program_index_bound {Memory : Type}
    (ctx : NativeGoldMonomialPreparation.Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (quietBatch : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (batch work workers state) current).run.2)
    (quietSingle : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (polynomial : ctx.plan.n.val ≤ 1024) (rotations : ctx.plan.rotations.length ≤ 2^21)
    (small : ctx.evaluations.width.val ≤ 4 ∧ ctx.evaluations.numVariables.val ≤ 21) :
    IndexKeyBound (NativeGoldMonomialProgram.program ctx batch single memory) world 6 := by
  unfold NativeGoldMonomialProgram.program
  apply index_key_bound_bind _ _ world 0 6 (monomial_preparation_index_free ctx world)
  generalize prepared : (run (NativeGoldMonomialPreparation.program ctx) world).run.1 = result
  unfold NativeGoldMonomialProgram.afterPreparation
  split
  · rename_i start
    obtain ⟨width, degree, evaluation, itemBounds, itemCount, openingCount⟩ :=
      monomial_ntt_bounds ctx world start prepared polynomial small
    have startFramed := NativeTranscriptFraming.of_extension framed
      (NativeGoldMonomialTranscriptExtension.prepared ctx world start prepared rotations)
    let items := NativeGoldMonomialPreparation.items ctx start
    let before : NativeGoldPbsNttLoop.Progress Memory := ⟨start.parent, memory, []⟩
    obtain ⟨keys, size, covers⟩ := checked_pbs_ntt_loop_index_bound ctx.tables start.shape ctx.fieldFuel batch ctx.workerFuel
      world items quietBatch width degree itemBounds 0 before startFramed
    have first : IndexKeyBound (NativeGoldMonomialPreparation.nttProgram ctx start batch memory) world 4 :=
      ⟨keys, size.trans (Nat.mul_le_mul_left 2 itemCount), covers⟩
    apply index_key_bound_bind _ _ world 4 2 first
    cases transformed : (run (NativeGoldMonomialPreparation.nttProgram ctx start batch memory) world).run.1 with
    | stopped => exact index_key_bound_pure _ _ _
    | done ntt =>
      have nttExtension := NativeGoldNttFullExtension.loop ctx.tables start.shape ctx.fieldFuel batch ctx.workerFuel
        0 items before world ntt transformed width degree itemBounds
      have nttFramed := NativeTranscriptFraming.of_extension startFramed nttExtension
      let shape := NativeGoldMonomialWire.productShape ctx.evaluations
      have productSmall : NativeGoldSingleZeroFrameBounds.Small shape := by
        refine ⟨small.1, ?_, ?_⟩
        · change 2 ≤ 2^21
          decide +kernel
        · change max 2 (max 1 0) ≤ 1024
          decide +kernel
      have zero := single_zero_index_free ntt.parent shape ctx.proof.product ctx.zeroFuel world nttFramed productSmall
      let initial := NativeGoldSingleZeroVerifier.initial ntt.parent shape ctx.proof.product
      let steps := NativeGoldSingleZeroVerifier.steps shape ctx.proof.product ctx.zeroFuel initial
      let machine := (run steps world).run.1
      change IndexKeyBound (OracleProgram.bind steps (fun result => NativeGoldMonomialProgram.afterZero ctx start ntt result single))
        world (0 + 2)
      apply index_key_bound_bind _ _ world 0 2 zero
      have extension : NativeTranscriptExtension.Extends ntt.parent machine.inner.state.transcript := by
        unfold machine steps initial
        rw [NativeGoldSingleZeroVerifier.run_steps]
        exact NativeGoldSingleZeroTranscriptExtension.execute_extension ntt.parent shape ctx.proof.product ctx.zeroFuel world productSmall
      unfold NativeGoldMonomialProgram.afterZero
      split
      all_goals try exact index_key_bound_pure _ _ _
      rename_i claim _
      split
      · exact index_key_bound_pure _ _ _
      · rename_i terminal _
        let work : NativeGoldMonomialProgram.Work Memory := ⟨start, ntt, machine, claim, terminal⟩
        let calls := NativeGoldMonomialProgram.items ctx work
        have callSmall (item : NativeGoldRelationOpenings.Item) (member : item ∈ calls) :
            item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 :=
          evaluation _ (List.of_mem_zip (List.of_mem_zip member).1).1
        obtain ⟨keys, size, covered⟩ := checked_single_relation_loop_index_bound ctx.tables terminal.query ctx.fieldFuel
          single ctx.workerFuel world quietSingle calls callSmall 0 ⟨machine.inner.state.transcript, ntt.memory, []⟩
          (NativeTranscriptFraming.of_extension nttFramed extension)
        have cap : calls.length ≤ 2 := by
          simp only [calls, NativeGoldMonomialProgram.items, List.length_zip, openingCount]
          exact Nat.min_le_right _ _
        exact index_key_bound_bind _ _ world 2 0 ⟨keys, size.trans cap, covered⟩ (index_key_bound_pure _ _ _)
  · exact index_key_bound_pure _ _ _

theorem key_switch_compression_index_free (width : NativeUsizeMessage.Usize) (fuel count : ℕ)
    (world : World) (before : NativeGoldNttRelationSampling.Compression)
    (framed : NativeTranscriptFraming.Framed before.parent) :
    IndexKeyBound (NativeGoldKeySwitchSampling.compress width fuel count before) world 0 := by
  induction count generalizing before with
  | zero => exact index_key_bound_pure _ _ _
  | succ remaining ih =>
    let request := NativeGoldKeySwitchSampling.request width before.parent
    let sample := NativeGoldNttRelationSampling.sample fuel request
    have fits : request.label.length < TranscriptFrame.lengthLimit := by
      change (NativeTranscript.utf8 "canonical key-switch public input challenges").length < TranscriptFrame.lengthLimit
      decide +kernel
    have prepared := NativeTranscriptFraming.of_extension framed
      (NativePrimeIndexExtension.prime_prepare before.parent .vector)
    have head : IndexKeyBound sample world 0 :=
      field_request_index_free _ fuel before.parent .vector request.label request.count fits world prepared
    change IndexKeyBound (OracleProgram.bind sample _) world (0 + 0)
    apply index_key_bound_bind _ _ world 0 0 head
    cases stepped : NativeGoldNttRelationSampling.step before request (run sample world).run.1 with
    | suspended state => exact index_key_bound_pure _ _ _
    | invalid draw => exact index_key_bound_pure _ _ _
    | next after =>
      obtain ⟨state, parent, pair, status, _, same⟩ :=
        NativeGoldNttRelationSampling.step_spec before after request (run sample world).run.1 stepped
      apply ih
      rw [same]
      exact NativeTranscriptFraming.of_extension framed
        (NativePrimeIndexExtension.prime_finished _ fuel before.parent .vector request.label request.count
          world fits state parent status)

theorem key_switch_input_program_index_bound {Memory : Type}
    (ctx : NativeGoldKeySwitchInput.Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    (small : (ctx.input.parameters 3).width.val ≤ 4 ∧ (ctx.input.parameters 3).numVariables.val ≤ 21) :
    IndexKeyBound (NativeGoldKeySwitchInput.program ctx single memory) world 1 := by
  have binding : IndexKeyBound (NativeGoldKeySwitchInput.binding ctx) world 0 := by
    unfold NativeGoldKeySwitchInput.binding
    apply index_key_bound_bind _ _ world 0 0 (brakedown_context_index_free _ _ world)
    cases (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (ctx.input.parameters 3)) world).run.1 <;>
      exact index_key_bound_pure _ _ _
  unfold NativeGoldKeySwitchInput.program
  apply index_key_bound_bind _ _ world 0 1 binding
  cases boundAt : (run (NativeGoldKeySwitchInput.binding ctx) world).run.1 with
  | none => exact index_key_bound_pure _ _ _
  | some bound =>
    have boundFramed := NativeTranscriptFraming.of_extension framed (NativeGoldKeySwitchInputFrames.binding ctx world bound boundAt size)
    have sampling : IndexKeyBound (NativeGoldKeySwitchInput.sampling ctx bound) world 0 :=
      key_switch_compression_index_free (ctx.input.parameters 3).width ctx.fieldFuel (ctx.input.parameters 3).numVariables.val
        world ⟨bound.parent, []⟩ boundFramed
    apply index_key_bound_bind _ _ world 0 1 sampling
    cases sampled : (run (NativeGoldKeySwitchInput.sampling ctx bound) world).run.1 with
    | suspended => exact index_key_bound_pure _ _ _
    | invalid => exact index_key_bound_pure _ _ _
    | done compression =>
      unfold NativeGoldKeySwitchInput.afterSampling
      dsimp only
      cases prepared : NativeGoldKeySwitchInput.prepare ctx bound compression with
      | none => exact index_key_bound_pure _ _ _
      | some work =>
        have extension := NativeGoldKeySwitchInputFrames.compression (ctx.input.parameters 3).width ctx.fieldFuel
          (ctx.input.parameters 3).numVariables.val ⟨bound.parent, []⟩ world compression sampled
        have same := (NativeGoldKeySwitchInput.prepare_spec ctx bound compression work prepared).2.1
        have calls (item : NativeGoldRelationOpenings.Item) (member : item ∈ NativeGoldKeySwitchInput.items ctx work) :
            item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
          rw [List.mem_singleton.mp member]
          exact small
        have opened : IndexKeyBound (NativeGoldKeySwitchInput.openings ctx work single memory) world 1 :=
          checked_single_relation_loop_index_bound ctx.tables work.query ctx.fieldFuel single ctx.workerFuel world quiet
            (NativeGoldKeySwitchInput.items ctx work) calls 0 ⟨work.sampled.parent, memory, []⟩
            (by rw [same]; exact NativeTranscriptFraming.of_extension boundFramed extension)
        exact index_key_bound_bind _ _ world 1 0 opened (index_key_bound_pure _ _ _)

theorem key_switch_extraction_program_index_bound {Memory : Type}
    (ctx : NativeGoldKeySwitchExtraction.Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (small : (ctx.input.parameters 0).width.val ≤ 4 ∧ (ctx.input.parameters 0).numVariables.val ≤ 21) :
    IndexKeyBound (NativeGoldKeySwitchExtraction.program ctx single memory) world 1 := by
  let shape := NativeGoldKeySwitchExtraction.shape ctx
  have shapeSmall : NativeGoldSingleZeroFrameBounds.Small shape := by
    refine ⟨small.1, ?_, ?_⟩
    · change 2 ≤ 2^21
      decide +kernel
    · change max 2 (max 1 0) ≤ 1024
      decide +kernel
  let initial := NativeGoldSingleZeroVerifier.initial ctx.parent shape ctx.input.proof.extraction.zero
  let steps := NativeGoldSingleZeroVerifier.steps shape ctx.input.proof.extraction.zero ctx.zeroFuel initial
  have zero := single_zero_index_free ctx.parent shape ctx.input.proof.extraction.zero ctx.zeroFuel world framed shapeSmall
  have extension : NativeTranscriptExtension.Extends ctx.parent (run steps world).run.1.inner.state.transcript := by
    unfold steps initial
    rw [NativeGoldSingleZeroVerifier.run_steps]
    exact NativeGoldSingleZeroTranscriptExtension.execute_extension ctx.parent shape ctx.input.proof.extraction.zero ctx.zeroFuel world shapeSmall
  unfold NativeGoldKeySwitchExtraction.program
  split
  · exact index_key_bound_pure _ _ _
  · rename_i tables _
    apply index_key_bound_bind _ _ world 0 1 zero
    let machine := (run steps world).run.1
    unfold NativeGoldKeySwitchExtraction.afterZero
    split
    all_goals try exact index_key_bound_pure _ _ _
    rename_i claim _
    split
    · exact index_key_bound_pure _ _ _
    · rename_i terminal accepted
      let work : NativeGoldKeySwitchExtraction.Work := ⟨tables, machine, claim, terminal⟩
      have source := (NativeGoldKeySwitchExtraction.prepare_spec ctx tables claim terminal accepted).2.2.2.2.1
      have calls (item : NativeGoldRelationOpenings.Item) (member : item ∈ NativeGoldKeySwitchExtraction.items ctx work) :
          item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
        have same := List.mem_singleton.mp member
        rw [same]
        change terminal.source.parameters.width.val ≤ 4 ∧ terminal.source.parameters.numVariables.val ≤ 21
        rw [source]
        exact small
      have openings : IndexKeyBound (NativeGoldKeySwitchExtraction.openings ctx work single memory) world 1 :=
        checked_single_relation_loop_index_bound ctx.tables terminal.query ctx.fieldFuel single ctx.workerFuel world quiet
          (NativeGoldKeySwitchExtraction.items ctx work) calls 0 ⟨machine.inner.state.transcript, memory, []⟩
          (NativeTranscriptFraming.of_extension framed extension)
      exact index_key_bound_bind _ _ world 1 0 openings (index_key_bound_pure _ _ _)

theorem key_switch_binding_index_free (parent : NativeTranscript.Transcript)
    (input : NativeGoldKeySwitchWire.Input) (world : World) :
    IndexKeyBound (NativeGoldKeySwitchBinding.binding parent input) world 0 := by
  have preflight : IndexKeyBound (NativeGoldKeySwitchBinding.preflight input) world 0 := by
    unfold NativeGoldKeySwitchBinding.preflight
    apply index_key_bound_bind _ _ world 0 0 (pbs_check_tasks_index_free _ world)
    split
    · split
      · exact index_key_bound_pure _ _ _
      · split
        · apply index_key_bound_bind _ _ world 0 0 (pbs_public_key_index_free _ _ _ world)
          cases (run (NativeGoldPbsParameters.publicKey (input.parameters 2) input.key.context input.key.roots) world).run.1 with
          | none => exact index_key_bound_pure _ _ _
          | some keys =>
            exact index_key_bound_bind _ _ world 0 0 (brakedown_context_index_free _ _ world) (index_key_bound_pure _ _ _)
        · exact index_key_bound_pure _ _ _
    · exact index_key_bound_pure _ _ _
  unfold NativeGoldKeySwitchBinding.binding
  dsimp only
  apply index_key_bound_bind _ _ world 0 0 preflight
  cases (run (NativeGoldKeySwitchBinding.preflight input) world).run.1 with
  | none => exact index_key_bound_pure _ _ _
  | some valid =>
    dsimp only
    split
    · exact index_key_bound_pure _ _ _
    · split
      · apply index_key_bound_bind _ _ world 0 0 (pbs_collect_index_free _ world)
        cases (run (NativeGoldPbsParameters.collect (List.ofFn input.parameters)) world).run.1 with
        | none => exact index_key_bound_pure _ _ _
        | some contexts =>
          dsimp only
          split <;> exact index_key_bound_pure _ _ _
      · exact index_key_bound_pure _ _ _

private theorem key_switch_ntt_domains (ctx : NativeGoldKeySwitchPrefix.Context)
    (shape : NativeGoldNttRelationWire.Shape)
    (small : ∀ stage, (ctx.input.parameters stage).width.val ≤ 4 ∧ (ctx.input.parameters stage).numVariables.val ≤ 21)
    (degree : ctx.input.key.config.n.val ≤ 1024)
    (shapeAt : NativeGoldNttRelationWire.construct ctx.tables (ctx.input.parameters 0) ctx.input.key.config.n = some shape) :
    shape.width.val ≤ 4 ∧ shape.polynomialSize.val ≤ 1024 ∧
      ∀ item ∈ NativeGoldKeySwitchWire.nttItems ctx.input,
        (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
        (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21) := by
  let items := NativeGoldKeySwitchWire.nttItems ctx.input
  have fields := NativeGoldNttRelationWire.construct_spec _ _ _ _ shapeAt
  have itemBounds (item : NativeGoldPbsNttLoop.Item) (member : item ∈ items) :
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21) := by
    have pair := List.of_mem_zip (List.of_mem_zip member).1
    obtain ⟨first, _, left⟩ := List.mem_map.mp pair.1
    obtain ⟨second, _, right⟩ := List.mem_map.mp pair.2
    constructor
    · rw [← left]
      exact small 0
    · rw [← right]
      exact small 1
  exact ⟨by rw [fields.2.1]; exact (small 0).1, by rw [fields.1]; exact degree, itemBounds⟩

theorem key_switch_ntt_index_bound {Memory : Type} (ctx : NativeGoldKeySwitchPrefix.Context)
    (prepared : NativeGoldKeySwitchPrefix.Prepared Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (world : World) (framed : NativeTranscriptFraming.Framed prepared.input.parent)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (batch work workers state) current).run.2)
    (small : ∀ stage, (ctx.input.parameters stage).width.val ≤ 4 ∧ (ctx.input.parameters stage).numVariables.val ≤ 21)
    (degree : ctx.input.key.config.n.val ≤ 1024)
    (digits : NativeGoldKeySwitchWire.digits ctx.input.key.config = some prepared.bound.digits)
    (counted : NativeGoldKeySwitchWire.nttCounts ctx.input prepared.bound.digits = true)
    (shapeAt : NativeGoldNttRelationWire.construct ctx.tables (ctx.input.parameters 0) ctx.input.key.config.n = some prepared.shape) :
    IndexKeyBound (NativeGoldKeySwitchPrefix.nttProgram ctx prepared batch) world 130 := by
  let items := NativeGoldKeySwitchWire.nttItems ctx.input
  obtain ⟨width, polynomial, itemBounds⟩ := key_switch_ntt_domains ctx prepared.shape small degree shapeAt
  obtain ⟨config, _, count⟩ := Option.bind_eq_some_iff.mp digits
  obtain ⟨_, _, _, digitCap⟩ := NativeGoldPbsDigits.count_spec config.bits config.logicalLength config.repetitions
    prepared.bound.digits count
  have packetCount : ctx.input.proof.ntt.val.length = prepared.bound.digits.val + 1 := of_decide_eq_true counted
  have itemCount : items.length ≤ 65 := by
    have last : items.length ≤ ctx.input.proof.ntt.val.length := by
      change (NativeGoldKeySwitchWire.nttItems ctx.input).length ≤ _
      unfold NativeGoldKeySwitchWire.nttItems
      rw [List.length_zip]
      exact Nat.min_le_right _ _
    omega
  obtain ⟨keys, size, covers⟩ := checked_pbs_ntt_loop_index_bound ctx.tables prepared.shape ctx.fieldFuel batch ctx.workerFuel
    world items quiet width polynomial
    itemBounds 0 ⟨prepared.input.parent, prepared.input.memory, []⟩ framed
  exact ⟨keys, by omega, covers⟩

theorem key_switch_prefix_index_bound {Memory : Type} (ctx : NativeGoldKeySwitchPrefix.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (productCap : ℕ)
    (quietSingle : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (quietBatch : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (batch work workers state) current).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (small : ∀ stage, (ctx.input.parameters stage).width.val ≤ 4 ∧ (ctx.input.parameters stage).numVariables.val ≤ 21)
    (degree : ctx.input.key.config.n.val ≤ 1024)
    (accumulator : ctx.input.accumulator.val.length ≤ 2048) (output : ctx.input.outputA.val.length ≤ 728)
    (product : ∀ (prepared : NativeGoldKeySwitchPrefix.Prepared Memory) ntt context,
      (run (NativeGoldKeySwitchBinding.binding ctx.parent ctx.input) world).run.1 = some prepared.bound →
      (run (NativeGoldPbsParameters.publicKey (ctx.input.parameters 2) ctx.input.key.context ctx.input.key.roots) world).run.1 = some prepared.keys →
      NativeGoldNttRelationWire.construct ctx.tables (ctx.input.parameters 0) ctx.input.key.config.n = some prepared.shape →
      (run (NativeGoldKeySwitchPrefix.nttProgram ctx prepared batch) world).run.1 = .done ntt →
      NativeTranscriptFraming.Framed prepared.input.parent →
      NativeGoldKeySwitchPrefix.productContext ctx prepared ntt = some context →
      IndexKeyBound (NativeGoldRelationVerification.program context single ntt.memory) world productCap) :
    IndexKeyBound (NativeGoldKeySwitchPrefix.program ctx single batch memory) world (1 + (130 + productCap)) := by
  unfold NativeGoldKeySwitchPrefix.program
  rw [← Nat.zero_add (1 + (130 + productCap))]
  refine index_key_bound_bind _ _ world 0 _ (key_switch_binding_index_free ctx.parent ctx.input world) ?_
  cases boundAt : (run (NativeGoldKeySwitchBinding.binding ctx.parent ctx.input) world).run.1 with
  | none => exact index_key_bound_pure _ _ _
  | some bound =>
    change IndexKeyBound (NativeGoldKeySwitchPrefix.afterBinding ctx bound single batch memory) world _
    unfold NativeGoldKeySwitchPrefix.afterBinding
    split
    · rename_i counted
      cases tableAt : NativeGoldKeySwitchTables.input ctx.input with
      | none => exact index_key_bound_pure _ _ _
      | some table =>
        have extension := NativeGoldKeySwitchBindingFrames.binding ctx.parent ctx.input world bound boundAt accumulator output
        have bindingFramed := NativeTranscriptFraming.of_extension framed extension
        have tableSize : table.values.length ≤ 2048 := by
          rw [(NativeGoldKeySwitchTables.input_spec ctx.input table tableAt).2.1]
          simp only [List.length_append, List.length_map, List.length_take]
          omega
        let input := NativeGoldKeySwitchPrefix.inputContext ctx bound table
        apply index_key_bound_bind _ _ world 1 (130 + productCap)
          (key_switch_input_program_index_bound input single memory world quietSingle bindingFramed tableSize (small 3))
        generalize inputAt : (run (NativeGoldKeySwitchInput.program input single memory) world).run.1 = result
        unfold NativeGoldKeySwitchPrefix.afterInput
        split
        · rename_i work progress
          have inputExtension := NativeGoldKeySwitchInputFrames.program input single memory world
            work progress inputAt tableSize (small 3)
          have inputFramed := NativeTranscriptFraming.of_extension bindingFramed inputExtension
          have links : IndexKeyBound (NativeGoldKeySwitchPrefix.links ctx bound table work progress) world 0 := by
            unfold NativeGoldKeySwitchPrefix.links
            apply index_key_bound_bind _ _ world 0 0 (pbs_public_key_index_free _ _ _ world)
            cases (run (NativeGoldPbsParameters.publicKey (ctx.input.parameters 2) ctx.input.key.context ctx.input.key.roots) world).run.1 <;>
              exact index_key_bound_pure _ _ _
          rw [← Nat.zero_add (130 + productCap)]
          refine index_key_bound_bind _ _ world 0 _ links ?_
          cases linked : (run (NativeGoldKeySwitchPrefix.links ctx bound table work progress) world).run.1 with
          | none => exact index_key_bound_pure _ _ _
          | some prepared =>
            have origin := NativeGoldKeySwitchPrefix.links_origin ctx bound table work progress world prepared linked
            have digits := (NativeGoldKeySwitchBinding.binding_origin ctx.parent ctx.input world bound boundAt).2.1
            have priorBound : (run (NativeGoldKeySwitchBinding.binding ctx.parent ctx.input) world).run.1 = some prepared.bound := by
              rw [origin.1]
              exact boundAt
            have priorFramed : NativeTranscriptFraming.Framed prepared.input.parent := origin.2.2.2.1.symm ▸ inputFramed
            have nttBound := key_switch_ntt_index_bound ctx prepared batch world priorFramed quietBatch small degree
              (origin.1.symm ▸ digits) (origin.1.symm ▸ counted) origin.2.2.2.2.2
            apply index_key_bound_bind _ _ world 130 productCap nttBound
            cases checked : (run (NativeGoldKeySwitchPrefix.nttProgram ctx prepared batch) world).run.1 with
            | stopped => exact index_key_bound_pure _ _ _
            | done ntt =>
              unfold NativeGoldKeySwitchPrefix.afterNTT
              dsimp only
              cases built : NativeGoldKeySwitchPrefix.productContext ctx prepared ntt with
              | none => exact index_key_bound_pure _ _ _
              | some context =>
                exact index_key_bound_bind _ _ world productCap 0
                  (product prepared ntt context priorBound origin.2.2.2.2.1 origin.2.2.2.2.2 checked priorFramed built)
                  (index_key_bound_pure _ _ _)
        · exact index_key_bound_pure _ _ _
    · exact index_key_bound_pure _ _ _

theorem key_switch_product_index_bound {Memory : Type} (ctx : NativeGoldKeySwitchPrefix.Context)
    (prepared : NativeGoldKeySwitchPrefix.Prepared Memory) (ntt : NativeGoldPbsNttLoop.Progress Memory)
    (context : NativeGoldRelationVerification.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (world : World)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (small : ∀ stage, (ctx.input.parameters stage).width.val ≤ 4 ∧ (ctx.input.parameters stage).numVariables.val ≤ 21)
    (degree : ctx.input.key.config.n.val ≤ 1024)
    (bound : (run (NativeGoldKeySwitchBinding.binding ctx.parent ctx.input) world).run.1 = some prepared.bound)
    (keysAt : (run (NativeGoldPbsParameters.publicKey (ctx.input.parameters 2) ctx.input.key.context ctx.input.key.roots) world).run.1 = some prepared.keys)
    (shapeAt : NativeGoldNttRelationWire.construct ctx.tables (ctx.input.parameters 0) ctx.input.key.config.n = some prepared.shape)
    (checked : (run (NativeGoldKeySwitchPrefix.nttProgram ctx prepared batch) world).run.1 = .done ntt)
    (framed : NativeTranscriptFraming.Framed prepared.input.parent)
    (built : NativeGoldKeySwitchPrefix.productContext ctx prepared ntt = some context) :
    IndexKeyBound (NativeGoldRelationVerification.program context single ntt.memory) world 129 := by
  have counts := NativeGoldKeySwitchBindingFrames.checked_counts ctx.parent ctx.input world prepared.bound bound
  have product := NativeGoldKeySwitchPrefix.productContext_spec ctx prepared ntt context built
  have shape := NativeGoldKeySwitchProductFrames.shape_small ctx.input prepared.bound.digits context.shape product.1 counts.1 (small 1).1
  obtain ⟨width, polynomial, itemBounds⟩ := key_switch_ntt_domains ctx prepared.shape small degree shapeAt
  have extension := NativeGoldNttFullExtension.loop ctx.tables prepared.shape ctx.fieldFuel batch ctx.workerFuel 0
    (NativeGoldKeySwitchWire.nttItems ctx.input) ⟨prepared.input.parent, prepared.input.memory, []⟩ world ntt checked
    width polynomial itemBounds
  have contextFramed : NativeTranscriptFraming.Framed context.parent := by
    rw [product.2.2.1]
    exact NativeTranscriptFraming.of_extension framed extension
  have publicKeys := (NativeGoldPbsParameters.public_origin _ _ _ world prepared.keys keysAt).2
  have evaluations (source : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)
      (member : source ∈ (NativeGoldKeySwitchWire.evaluations ctx.input).val) :
      source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    obtain ⟨root, _, rfl⟩ := List.mem_map.mp member
    exact small 1
  have ordered := NativeGoldNttRelationData.vector_spec _ context.sources product.2.1
  have sources (source : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) (member : source ∈ context.sources.val) :
      source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    rw [ordered] at member
    rcases List.mem_append.mp member with paired | endpoint
    · obtain ⟨pair, present, selected⟩ := List.mem_flatMap.mp paired
      have retained := List.of_mem_zip present
      simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
      rcases selected with rfl | rfl
      · exact evaluations _ (List.mem_of_mem_take retained.1)
      · rw [publicKeys] at retained
        obtain ⟨root, _, same⟩ := List.mem_map.mp retained.2
        rw [← same]
        exact small 2
    · exact evaluations _ (List.mem_of_mem_drop (List.mem_of_mem_take endpoint))
  have cap : context.sources.val.length ≤ 129 := by
    rw [ordered, List.length_append]
    have pairedLength {A : Type} (pairs : List (A × A)) :
        (pairs.flatMap (fun pair => [pair.1, pair.2])).length = 2 * pairs.length := by
      induction pairs with
      | nil => rfl
      | cons pair rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih, Nat.mul_succ]
        omega
    rw [pairedLength, List.length_zip, List.length_take]
    simp only [List.length_take]
    have digits := counts.1
    omega
  obtain ⟨keys, size, covered⟩ := relation_verification_index_bound context single ntt.memory world quiet contextFramed
    shape.1 (shape.2.trans (by decide +kernel : 129 ≤ 2^21)) sources
    (fun start valid => single_zero_index_free start.parent context.shape context.proof.zero context.zeroFuel world valid shape.1)
  exact ⟨keys, size.trans cap, covered⟩

theorem checked_key_switch_prefix_index_bound {Memory : Type} (ctx : NativeGoldKeySwitchPrefix.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World)
    (quietSingle : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (quietBatch : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (batch work workers state) current).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (small : ∀ stage, (ctx.input.parameters stage).width.val ≤ 4 ∧ (ctx.input.parameters stage).numVariables.val ≤ 21)
    (degree : ctx.input.key.config.n.val ≤ 1024)
    (accumulator : ctx.input.accumulator.val.length ≤ 2048) (output : ctx.input.outputA.val.length ≤ 728) :
    IndexKeyBound (NativeGoldKeySwitchPrefix.program ctx single batch memory) world 260 :=
  key_switch_prefix_index_bound ctx single batch memory world 129 quietSingle quietBatch
    framed small degree accumulator output
    (fun prepared ntt context => key_switch_product_index_bound ctx prepared ntt context single batch world quietSingle small degree)

theorem key_switch_program_index_bound {Memory : Type}
    (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prefixCap radixCap : ℕ)
    (head : IndexKeyBound (NativeGoldKeySwitchPrefix.program ctx.front single batch memory) world prefixCap)
    (quiet : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (small : (ctx.front.input.parameters 0).width.val ≤ 4 ∧ (ctx.front.input.parameters 0).numVariables.val ≤ 21)
    (radix : ∀ (product : NativeGoldKeySwitchProgram.Product Memory) context,
      (run (NativeGoldKeySwitchPrefix.program ctx.front single batch memory) world).run.1 = product.outcome →
      NativeGoldKeySwitchProgram.radixContext ctx product = some context →
      IndexKeyBound (NativeGoldRadixProgram.program context single batch product.progress.memory) world radixCap)
    (framed : ∀ (reached : NativeGoldKeySwitchProgram.Reached Memory),
      (run (NativeGoldKeySwitchPrefix.program ctx.front single batch memory) world).run.1 = reached.product.outcome →
      NativeGoldKeySwitchProgram.radixContext ctx reached.product = some reached.context →
      (run (NativeGoldRadixProgram.program reached.context single batch reached.product.progress.memory) world).run.1 =
        .lookup reached.radix reached.lookup →
      NativeGoldRadixProgram.completion reached.lookup = some reached.completed →
      NativeTranscriptFraming.Framed reached.completed.batches.parent) :
    IndexKeyBound (NativeGoldKeySwitchProgram.program ctx single batch memory) world (prefixCap + (radixCap + 1)) := by
  unfold NativeGoldKeySwitchProgram.program
  apply index_key_bound_bind _ _ world prefixCap (radixCap + 1) head
  generalize frontAt : (run (NativeGoldKeySwitchPrefix.program ctx.front single batch memory) world).run.1 = result
  unfold NativeGoldKeySwitchProgram.afterPrefix
  split
  · rename_i before ntt context prepared machine claim query parent progress
    let product : NativeGoldKeySwitchProgram.Product Memory := ⟨before, ntt, context, prepared, machine, claim, query, parent, progress⟩
    dsimp only
    cases radixAt : NativeGoldKeySwitchProgram.radixContext ctx product with
    | none =>
      exact index_key_bound_pure _ _ _
    | some context =>
      apply index_key_bound_bind _ _ world radixCap 1 (radix product context frontAt radixAt)
      generalize checked : (run (NativeGoldRadixProgram.program context single batch progress.memory) world).run.1 = result
      unfold NativeGoldKeySwitchProgram.afterRadix
      split
      · rename_i lookup result
        cases completedAt : NativeGoldRadixProgram.completion result with
        | none => exact index_key_bound_pure _ _ _
        | some completed =>
          let reached : NativeGoldKeySwitchProgram.Reached Memory := ⟨product, context, lookup, result, completed⟩
          exact index_key_bound_bind _ _ world 1 0
            (key_switch_extraction_program_index_bound (NativeGoldKeySwitchProgram.extractionContext ctx reached)
              single completed.batches.memory world quiet (framed reached frontAt radixAt checked completedAt) small)
            (index_key_bound_pure _ _ _)
      · exact index_key_bound_pure _ _ _
  · exact index_key_bound_pure _ _ _

theorem checked_key_switch_index_bound {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World)
    (quietSingle : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (single work workers state) current).run.2)
    (quietBatch : ∀ work workers state current key offset raw,
      NativeTranscript.Observation.output key offset raw ∉ (run (batch work workers state) current).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.front.parent)
    (small : ∀ stage, (ctx.front.input.parameters stage).width.val ≤ 4 ∧ (ctx.front.input.parameters stage).numVariables.val ≤ 21)
    (degree : ctx.front.input.key.config.n.val ≤ 1024)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048) (output : ctx.front.input.outputA.val.length ≤ 728)
    (bits : ctx.front.input.key.config.bits.val ≤ 20) (budget : ctx.front.input.key.config.repetitions.val ≤ 2^14) :
    IndexKeyBound (NativeGoldKeySwitchProgram.program ctx single batch memory) world (2^20 + 520) := by
  have radixDomains (product : NativeGoldKeySwitchProgram.Product Memory) (context : NativeGoldRadixProgram.Context)
      (entered : (run (NativeGoldKeySwitchPrefix.program ctx.front single batch memory) world).run.1 = product.outcome)
      (built : NativeGoldKeySwitchProgram.radixContext ctx product = some context) :
      NativeTranscriptFraming.Framed context.parent ∧
        (context.input.source.parameters.width.val ≤ 4 ∧ context.input.source.parameters.numVariables.val ≤ 21) ∧
        (context.input.helper.width.val ≤ 4 ∧ context.input.helper.numVariables.val ≤ 21) ∧
        context.input.config.bits.val ≤ 20 ∧ context.input.config.repetitions.val ≤ 2^14 := by
    have fields := NativeGoldKeySwitchProgram.radixContext_spec ctx product context built
    have extension := NativeGoldKeySwitchProductFrames.program ctx.front single batch memory world product entered accumulator output small
    have config := fields.1
    unfold NativeGoldKeySwitchWire.decomposition at config
    obtain ⟨length, _, same⟩ := Option.map_eq_some_iff.mp config
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [fields.2.2.2.2.2.2.1]
      exact NativeTranscriptFraming.of_extension framed extension
    · rw [fields.2.1]
      exact small 3
    · rw [fields.2.2.2.2.1]
      exact small 5
    · rw [← same]
      exact bits
    · rw [← same]
      exact budget
  rw [show (2^20 + 520 : ℕ) = 260 + ((2^20 + 259) + 1) by decide]
  apply key_switch_program_index_bound ctx single batch memory world 260 (2^20 + 259)
    (checked_key_switch_prefix_index_bound ctx.front single batch memory world quietSingle quietBatch framed small degree accumulator output)
    quietSingle (small 0)
  · intro product context entered built
    obtain ⟨valid, source, helper, bits, repetitions⟩ := radixDomains product context entered built
    exact checked_radix_program_index_bound context single batch product.progress.memory world quietSingle quietBatch
      valid source helper bits repetitions
  · intro reached entered built executed finished
    obtain ⟨valid, source, helper, bits, _⟩ := radixDomains reached.product reached.context entered built
    exact NativeTranscriptFraming.of_extension valid
      (NativeGoldRadixFullExtension.completed_bounded reached.context single batch reached.product.progress.memory world
        reached.radix reached.lookup reached.completed executed finished bits source helper)

theorem verifierColumnPositions_le_index_budget {A B : Type} (program : Program A) (next : A → Program B)
    (ctx : Context) (world : World) (cap : ℕ)
    (bounded : IndexKeyBound (next (run program world).run.1) world cap) :
    (verifierColumnPositions program next ctx world).card ≤ cap := by
  obtain ⟨keys, count, covered⟩ := bounded
  refine (verifierColumnPositions_card_le program next ctx world keys ?_).trans count
  intro position input offset bytes member first observed
  have chosen := (Finset.mem_filter.mp member).2
  obtain ⟨view, selected⟩ := Option.isSome_iff_exists.mp chosen
  obtain ⟨key, keyed, parsed, _, _, _, _, _⟩ := SingleOpeningProfileColumnExposure.selected_link
    ctx OracleProgramMachine.step _ view selected
  have same : key = input := Option.some.inj (keyed.symm.trans first)
  subst key
  have column := (SingleOpeningChallengeLink.parse_sound input view parsed ctx.transcript.profile).1
  obtain ⟨index, indexed, _⟩ := Option.bind_eq_some_iff.mp column
  exact covered input offset bytes (by rw [indexed]; rfl) observed

theorem verifier_conflicting_pair_probability {A B : Type} (program : Program A) (next : A → Program B)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (cap : ℕ) (bounded : ∀ world, IndexKeyBound (next (run program world).run.1) world cap) :
    law {world | ∃ left right, 16 ≤ left ∧ left ≤ 23 ∧ left + right ≤ 39 ∧
      VerifierPair program next dummy ctx primitive left right world} ≤ 8 * ((cap : ENNReal)^2 * ((1 : ENNReal)/2^183)) := by
  let events := fun left : Fin 8 => {world | VerifierPair program next dummy ctx primitive
    (16 + left.val) (39 - (16 + left.val)) world}
  have count (world : World) : (verifierColumnPositions program next ctx world).card ≤ cap :=
    verifierColumnPositions_le_index_budget program next ctx world cap (bounded world)
  have included : {world | ∃ left right, 16 ≤ left ∧ left ≤ 23 ∧ left + right ≤ 39 ∧
      VerifierPair program next dummy ctx primitive left right world} ⊆ ⋃ left, events left := by
    rintro world ⟨left, right, minimum, maximum, total, paired⟩
    let slot : Fin 8 := ⟨left - 16, by omega⟩
    have same : 16 + slot.val = left := by dsimp only [slot]; omega
    apply Set.mem_iUnion.mpr
    refine ⟨slot, ?_⟩
    change VerifierPair program next dummy ctx primitive (16 + slot.val) (39 - (16 + slot.val)) world
    rw [same]
    obtain ⟨first, firstMember, later, laterMember, ordered, firstTest, secondTest⟩ := paired
    exact ⟨first, firstMember, later, laterMember, ordered, firstTest,
      NativeFinalNoNearbyColumns.event_limit_mono dummy ctx primitive right (39 - left) (by omega) _ _ _ secondTest⟩
  calc
    _ ≤ law (⋃ left, events left) := measure_mono included
    _ ≤ ∑' left, law (events left) := measure_iUnion_le _
    _ ≤ ∑' _left : Fin 8, (cap : ENNReal)^2 * ((1 : ENNReal)/2^183) := by
      apply ENNReal.tsum_le_tsum
      intro left
      exact verifier_pair_probability program next dummy ctx primitive size quota
        (16 + left.val) (39 - (16 + left.val)) cap (by have := left.isLt; omega) count
    _ = _ := by rw [tsum_fintype]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- A common measurable charge on the coin and oracle execution bounds
the stopped event whenever it bounds every tape-wise fuel section. -/
theorem private_stopped_probability_weighted (coins : Measure PrivateCoinReplay.Tape)
    [IsProbabilityMeasure coins] (code : List PrivateCoinByteMachine.Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input)
    (event : Program PrivateCoinByteMachine.State → World → Prop)
    (charge : PrivateCoinReplay.Tape × World → ENNReal) (measurable : Measurable charge)
    (stable : ∀ first extra tape world stop,
      let early := InterpreterScalarLifetime.privateProgram code publicData tape privateData first
      (run early world).run.1.machine.stopped = some stop → event early world →
      event (InterpreterScalarLifetime.privateProgram code publicData tape privateData (first + extra)) world)
    (bounded : ∀ fuel tape, law {world | ∃ stop,
      let attacker := InterpreterScalarLifetime.privateProgram code publicData tape privateData fuel
      (run attacker world).run.1.machine.stopped = some stop ∧ event attacker world} ≤
        ∫⁻ world, charge (tape, world) ∂law) :
    (coins.prod law) {execution | ∃ fuel stop,
      let attacker := InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel
      (run attacker execution.2).run.1.machine.stopped = some stop ∧ event attacker execution.2} ≤
      ∫⁻ execution, charge execution ∂coins.prod law := by
  let attacker := fun fuel tape => InterpreterScalarLifetime.privateProgram code publicData tape privateData fuel
  let events := fun fuel => {execution : PrivateCoinReplay.Tape × World | ∃ stop,
    (run (attacker fuel execution.1) execution.2).run.1.machine.stopped = some stop ∧
      event (attacker fuel execution.1) execution.2}
  have growing : Monotone events := by
    intro first later ordered execution occurred
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le ordered
    obtain ⟨stop, halted, valid⟩ := occurred
    have extended : attacker (first + extra) execution.1 = OracleProgram.bind (attacker first execution.1)
        (PrivateCoinByteMachine.take code publicData execution.1 extra) :=
      PrivateCoinByteMachine.take_resume code publicData execution.1 first extra _
    refine ⟨stop, ?_, stable first extra execution.1 execution.2 stop halted valid⟩
    rw [extended, OracleProgram.run_bind, ObservationReplay.run_bind,
      PrivateCoinByteMachine.stopped_take code publicData execution.1 extra _ stop halted]
    exact halted
  change (coins.prod law) {execution | ∃ fuel stop,
    (run (attacker fuel execution.1) execution.2).run.1.machine.stopped = some stop ∧
      event (attacker fuel execution.1) execution.2} ≤ _
  rw [show {execution | ∃ fuel stop,
      (run (attacker fuel execution.1) execution.2).run.1.machine.stopped = some stop ∧
        event (attacker fuel execution.1) execution.2} = ⋃ fuel, events fuel by
    ext execution; simp [events], growing.measure_iUnion]
  apply iSup_le
  intro fuel
  let sectionEvent := fun values : Fin fuel → InputIndexedOracle.Byte =>
    {world | ∃ stop,
      let program := attacker fuel (PrivateCoinProgramPrefix.restore fuel values)
      (run program world).run.1.machine.stopped = some stop ∧ event program world}
  have same (tape : PrivateCoinReplay.Tape) :
      attacker fuel (PrivateCoinProgramPrefix.restore fuel (PrivateCoinProgramPrefix.select fuel tape)) =
        attacker fuel tape :=
    PrivateCoinProgramPrefix.selected_program code publicData privateData fuel tape
  rw [show events fuel = {execution | execution.2 ∈ sectionEvent
      (PrivateCoinProgramPrefix.select fuel execution.1)} by
    ext execution
    simp only [events, sectionEvent, Set.mem_ofPred_eq, same]]
  rw [lintegral_prod _ measurable.aemeasurable]
  exact CountableCoinOuterBound.bound coins _ (PrivateCoinProgramPrefix.select_measurable fuel)
    sectionEvent (fun tape => ∫⁻ world, charge (tape, world) ∂law) (fun tape => by
      simpa only [sectionEvent, same] using bounded fuel tape)

/-- A uniform tape-wise probability bound extends to arbitrary stopping
fuel when the event is preserved by extra fuel after halting. -/
theorem private_stopped_probability (coins : Measure PrivateCoinReplay.Tape)
    [IsProbabilityMeasure coins] (code : List PrivateCoinByteMachine.Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input)
    (event : Program PrivateCoinByteMachine.State → World → Prop) (loss : ENNReal)
    (stable : ∀ first extra tape world stop,
      let early := InterpreterScalarLifetime.privateProgram code publicData tape privateData first
      (run early world).run.1.machine.stopped = some stop → event early world →
      event (InterpreterScalarLifetime.privateProgram code publicData tape privateData (first + extra)) world)
    (bounded : ∀ fuel tape, law {world | event
      (InterpreterScalarLifetime.privateProgram code publicData tape privateData fuel) world} ≤ loss) :
    (coins.prod law) {execution | ∃ fuel stop,
      let attacker := InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel
      (run attacker execution.2).run.1.machine.stopped = some stop ∧ event attacker execution.2} ≤ loss := by
  have weighted := private_stopped_probability_weighted coins code publicData privateData event
    (fun _ => loss) measurable_const stable (fun fuel tape => by
      simp only [lintegral_const, measure_univ, mul_one]
      refine (measure_mono ?_).trans (bounded fuel tape)
      rintro world ⟨_, _, valid⟩
      exact valid)
  simpa using weighted

/-- The unresolved unequal supports range from 16 to 23. The first
support size fixes the maximal second size, so eight charges suffice. -/
theorem private_conflicting_pair_stopped {B : Type} (coins : Measure PrivateCoinReplay.Tape)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (verify : PrivateCoinByteMachine.State → Program B)
    (cap : ℕ) (bounded : ∀ fuel tape world,
      let attacker := InterpreterScalarLifetime.privateProgram code publicData tape privateData fuel
      IndexKeyBound (verify (run attacker world).run.1) world cap) :
    (coins.prod law) {execution | ∃ fuel stop left right,
      let attacker := InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel
      (run attacker execution.2).run.1.machine.stopped = some stop ∧
        16 ≤ left ∧ left ≤ 23 ∧ left + right ≤ 39 ∧
        AttackerVerifierPair attacker verify dummy ctx primitive left right execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * ((8 * (cap : ENNReal)) * ((1 : ENNReal)/2^191)) := by
  let attacker := fun fuel tape => InterpreterScalarLifetime.privateProgram code publicData tape privateData fuel
  let events := fun left : Fin 8 => {execution : PrivateCoinReplay.Tape × World | ∃ fuel stop,
    (run (attacker fuel execution.1) execution.2).run.1.machine.stopped = some stop ∧
      AttackerVerifierPair (attacker fuel execution.1) verify dummy ctx primitive (16 + left.val)
        (39 - (16 + left.val)) execution.2}
  have count (fuel : ℕ) (tape : PrivateCoinReplay.Tape) (world : World) :
      (verifierColumnPositions (attacker fuel tape) verify ctx world).card ≤ cap :=
    verifierColumnPositions_le_index_budget _ verify ctx world cap (bounded fuel tape world)
  have included : {execution : PrivateCoinReplay.Tape × World | ∃ fuel stop left right,
      (run (attacker fuel execution.1) execution.2).run.1.machine.stopped = some stop ∧
        16 ≤ left ∧ left ≤ 23 ∧ left + right ≤ 39 ∧
        AttackerVerifierPair (attacker fuel execution.1) verify dummy ctx primitive left right execution.2} ⊆
      ⋃ left, events left := by
    rintro execution ⟨fuel, stop, left, right, halted, minimum, maximum, total, paired⟩
    let slot : Fin 8 := ⟨left - 16, by omega⟩
    have same : 16 + slot.val = left := by dsimp only [slot]; omega
    apply Set.mem_iUnion.mpr
    refine ⟨slot, fuel, stop, halted, ?_⟩
    rw [same]
    obtain ⟨first, early, later, member, ordered, covered, tested⟩ := paired
    exact ⟨first, early, later, member, ordered, covered,
      NativeFinalNoNearbyColumns.event_limit_mono dummy ctx primitive right (39 - left) (by omega) _ _ _ tested⟩
  calc
    _ ≤ (coins.prod law) (⋃ left, events left) := measure_mono included
    _ ≤ ∑' left, (coins.prod law) (events left) := measure_iUnion_le _
    _ ≤ ∑' _left : Fin 8, PrivateCoinByteWork.expectedWork coins code publicData privateData *
        ((cap : ENNReal) * ((1 : ENNReal)/2^191)) := by
      apply ENNReal.tsum_le_tsum
      intro left
      exact private_pair_stopped_expected coins dummy ctx primitive size quota code publicData privateData verify
        (16 + left.val) (39 - (16 + left.val)) cap (by have := left.isLt; omega) count
    _ = _ := by rw [tsum_fintype]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ac_rfl

theorem conflicting_pair_work_margin (cap : ℕ) (bounded : cap ≤ 2^59) :
    (8 * (cap : ENNReal)) * ((1 : ENNReal)/2^191) ≤ (1 : ENNReal)/2^129 := by
  have rational : (8 * (cap : NNReal)) * (1/2^191) ≤ 1/2^129 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have lifted : (cap : ℝ) ≤ 2^59 := by exact_mod_cast bounded
    calc
      _ ≤ (8 * (2 : ℝ)^59) * (1/2^191) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lifted (by positivity)) (by positivity)
      _ ≤ _ := by norm_num
  simpa only [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
    ENNReal.coe_div (by positivity : (2 : NNReal)^191 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^129 ≠ 0)] using ENNReal.coe_le_coe.mpr rational

theorem verifier_joint_quote_index_budget_limit {A B : Type} (program : Program A) (next : A → Program B)
    (ancestor : Input → Option Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (quota : ctx.parameters.queries.val = 128) (minimum limit : ℕ) (loss : ENNReal)
    (calibrated : ∀ unseen, minimum ≤ unseen → rate limit * ((1 : ENNReal) / 256^unseen) ≤ loss)
    (cap : ℕ)
    (bounded : ∀ world, IndexKeyBound (next (run program world).run.1) world cap) :
    law {world | ∃ position, (run program world).run.2.length ≤ position ∧
      NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
        (runPrefix position (OracleProgram.bind program next) world).run world minimum limit} ≤
      (cap : ENNReal) * loss := by
  classical
  apply (verifier_joint_quote_lifetime_limit program next ancestor dummy ctx primitive size quota minimum limit loss calibrated).trans
  calc
    _ ≤ ∫⁻ _, (cap : ENNReal) * loss ∂law := by
      apply lintegral_mono
      intro world
      let combined := OracleProgram.bind program next
      let first := (run program world).run.2.length
      let positions := verifierColumnPositions program next ctx world
      let charge := fun position =>
        if first ≤ position then
          jointQuoteScore ancestor ctx (runPrefix position combined world).run minimum loss else 0
      change (∑' position, charge position) ≤ _
      have absent (position : ℕ) (outside : position ∉ positions) : charge position = 0 := by
        by_cases after : first ≤ position
        · let packet := (runPrefix position combined world).run
          have none : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet = none := by
            by_cases live : position < (run combined world).run.2.length
            · cases selected : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet with
              | none => rfl
              | some profile =>
                have present : (SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet).isSome = true := by
                  rw [selected]
                  rfl
                exact (outside (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨after, live⟩, present⟩)).elim
            · have finished := ProgramObservationClock.request_after_length combined world position (Nat.le_of_not_gt live)
              simp [packet, SingleOpeningProfileColumnExposure.select, CausalStreamExposure.firstRead, finished]
          change (if first ≤ position then jointQuoteScore ancestor ctx packet minimum loss else 0) = 0
          simp [after, jointQuoteScore, none]
        · simp [charge, after]
      rw [tsum_eq_sum (s := positions) absent]
      calc
        _ ≤ ∑ _ ∈ positions, loss := by
          apply Finset.sum_le_sum
          intro position _
          unfold charge jointQuoteScore
          split
          · split
            · cases NativeFinalBackwardQuote.selectPartialQuote ancestor
                (runPrefix position combined world).run minimum <;> simp
            · exact bot_le
          · exact bot_le
        _ = (positions.card : ENNReal) * loss := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul' (by exact_mod_cast
          verifierColumnPositions_le_index_budget program next ctx world cap (bounded world)) le_rfl
    _ = _ := by simp

theorem verifier_first_index_budget {A B : Type} (program : Program A) (next : A → Program B)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (limit : ℕ) (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (quota : ctx.parameters.queries.val = 128) (cap : ℕ)
    (bounded : ∀ world, IndexKeyBound (next (run program world).run.1) world cap) :
    law {world | ∃ position, (run program world).run.2.length ≤ position ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step
        (runPrefix position (OracleProgram.bind program next) world).run world} ≤ (cap : ENNReal) * rate limit := by
  apply (verifier_first_columns program next dummy ctx primitive limit size quota).trans
  calc
    _ ≤ ∫⁻ _, (cap : ENNReal) * rate limit ∂law := by
      apply lintegral_mono
      intro world
      exact mul_le_mul' (by exact_mod_cast
        verifierColumnPositions_le_index_budget program next ctx world cap (bounded world)) le_rfl
    _ = _ := by simp

theorem verifier_first_observations {A B : Type} (program : Program A) (next : A → Program B)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (limit : ℕ) (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (quota : ctx.parameters.queries.val = 128) :
    law {world | ∃ position, (run program world).run.2.length ≤ position ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step
        (runPrefix position (OracleProgram.bind program next) world).run world} ≤
      ∫⁻ world, ((run (next (run program world).run.1) world).run.2.length : ENNReal) * rate limit ∂law := by
  apply (verifier_first_columns program next dummy ctx primitive limit size quota).trans
  apply lintegral_mono
  intro world
  apply mul_le_mul' ?_ le_rfl
  have bound : (verifierColumnPositions program next ctx world).card ≤
      (run (next (run program world).run.1) world).run.2.length := by
    calc
      _ ≤ (Finset.Ico (run program world).run.2.length
          (run (OracleProgram.bind program next) world).run.2.length).card :=
        Finset.card_filter_le _ _
      _ = _ := by
        rw [Nat.card_Ico, OracleProgram.run_bind, ObservationReplay.run_bind, List.length_append]
        omega
  exact_mod_cast bound

theorem private_joint_quote_lifetime_of_rate (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (ancestor : Input → Option Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (minimum limit : ℕ) (coefficient : ENNReal)
    (calibrated : rate limit * ((1 : ENNReal) / 256^minimum) ≤ 1024 * coefficient) :
    (coins.prod law) {execution | ∃ fuel position,
      let attacker := InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel
      NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
        (runPrefix position attacker execution.2).run execution.2 minimum limit} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * coefficient := by
  let attacker := fun tape fuel => InterpreterScalarLifetime.privateProgram code publicData tape privateData fuel
  let event := fun (program : Program PrivateCoinByteMachine.State) world => ∃ position,
    NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive (runPrefix position program world).run world minimum limit
  let events := fun fuel => {execution : PrivateCoinReplay.Tape × World | event (attacker execution.1 fuel) execution.2}
  have growing : Monotone events := by
    intro first later ordered execution tested
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le ordered
    obtain ⟨position, observed⟩ := tested
    refine ⟨position, ?_⟩
    unfold attacker InterpreterScalarLifetime.privateProgram
    rw [PrivateCoinByteMachine.take_resume]
    exact joint_quote_bind _ _ execution.2 ancestor dummy ctx primitive minimum position observed
  have union : {execution : PrivateCoinReplay.Tape × World | ∃ fuel, event (attacker execution.1 fuel) execution.2} =
      ⋃ fuel, events fuel := by ext execution; simp [events]
  change (coins.prod law) {execution | ∃ fuel, event (attacker execution.1 fuel) execution.2} ≤ _
  rw [union, growing.measure_iUnion]
  apply iSup_le
  intro fuel
  let sectionEvent := fun values : Fin fuel → InputIndexedOracle.Byte => {world |
    event (attacker (PrivateCoinProgramPrefix.restore fuel values) fuel) world}
  have same (tape : PrivateCoinReplay.Tape) :
      attacker (PrivateCoinProgramPrefix.restore fuel (PrivateCoinProgramPrefix.select fuel tape)) fuel =
        attacker tape fuel := PrivateCoinProgramPrefix.selected_program code publicData privateData fuel tape
  rw [show events fuel = {execution | execution.2 ∈ sectionEvent (PrivateCoinProgramPrefix.select fuel execution.1)} by
    ext execution; simp only [events, sectionEvent, Set.mem_ofPred_eq, same]]
  apply (CountableCoinOuterBound.bound coins _ (PrivateCoinProgramPrefix.select_measurable fuel) sectionEvent
    (fun tape => ∫⁻ world, PrivateCoinByteWork.lifetimeWork code publicData privateData (tape, world) * coefficient ∂law) ?_).trans
  · calc
      _ = ∫⁻ execution, PrivateCoinByteWork.lifetimeWork code publicData privateData execution * coefficient ∂coins.prod law :=
        (lintegral_prod _ ((PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData).mul_const _).aemeasurable).symm
      _ = _ := lintegral_mul_const _ (PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData)
      _ ≤ _ := le_rfl
  · intro tape
    dsimp only [sectionEvent]
    rw [same]
    apply (joint_quote_byte_lifetime_of_rate (attacker tape fuel) ancestor dummy ctx primitive size quota minimum limit coefficient calibrated).trans
    apply lintegral_mono
    intro world
    apply mul_le_mul' ?_ le_rfl
    let state := PrivateCoinByteMachine.initialise code privateData
    have byteWork := ByteScalarLogWork.private_prefix_bytes code publicData tape fuel state world
    exact (Nat.cast_le.mpr byteWork).trans
      (le_iSup (fun index => PrivateCoinByteWork.prefixWork code publicData privateData index (tape, world)) fuel)

theorem private_joint_quote_lifetime (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (ancestor : Input → Option Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128) :
    (coins.prod law) {execution | ∃ fuel position,
      let attacker := InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel
      NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
        (runPrefix position attacker execution.2).run execution.2 8} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * ((1 : ENNReal)/2^134) := by
  apply private_joint_quote_lifetime_of_rate coins code publicData privateData ancestor dummy ctx primitive size quota 8 23
  refine (NativeFinalNoNearbyColumns.quoted_opening_eight_rate 8 le_rfl).trans_eq ?_
  have numeric : (1 : NNReal)/2^124 = 1024 * (1/2^134) := by
    rw [← NNReal.coe_inj]
    norm_num
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_one,
    ENNReal.coe_div (by positivity : (2 : NNReal)^124 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^134 ≠ 0)] using congrArg ENNReal.ofNNReal numeric

theorem private_joint_quote_before_handoff {B : Type} (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (ancestor : Input → Option Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (verify : PrivateCoinByteMachine.State → Program B) :
    (coins.prod law) {execution | ∃ fuel position,
      let attacker := InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel
      position < (run attacker execution.2).run.2.length ∧
        NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
          (runPrefix position (OracleProgram.bind attacker verify) execution.2).run execution.2 8} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * ((1 : ENNReal)/2^134) := by
  apply (measure_mono ?_).trans
    (private_joint_quote_lifetime coins code publicData privateData ancestor dummy ctx primitive size quota)
  rintro execution ⟨fuel, position, earlier, tested⟩
  exact ⟨fuel, position, joint_quote_before_handoff _ verify execution.2 ancestor dummy ctx primitive 8 position earlier tested⟩

def PrivateEvent (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (fuel : ℕ) (limit : ℕ)
    (execution : PrivateCoinReplay.Tape × World) : Prop :=
  Failure dummy ctx primitive (InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel) execution.2 limit

theorem private_prefix_expected {coins : Measure PrivateCoinReplay.Tape}
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (limit bits fuel : ℕ) (calibrated : rate limit ≤ (256 : ENNReal) * (1 / 2^bits)) :
    (coins.prod law) {execution | PrivateEvent code publicData privateData dummy ctx primitive fuel limit execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * ((1 : ENNReal)/2^bits) := by
  let select := PrivateCoinProgramPrefix.select fuel
  let sectionEvent := fun values : Fin fuel → InputIndexedOracle.Byte => {world |
    PrivateEvent code publicData privateData dummy ctx primitive fuel limit (PrivateCoinProgramPrefix.restore fuel values, world)}
  have same (tape : PrivateCoinReplay.Tape) := PrivateCoinProgramPrefix.selected_program code publicData privateData fuel tape
  have equal : {execution | PrivateEvent code publicData privateData dummy ctx primitive fuel limit execution} =
      {execution : PrivateCoinReplay.Tape × World | execution.2 ∈ sectionEvent (select execution.1)} := by
    ext execution
    simp only [sectionEvent, select, PrivateEvent, InterpreterScalarLifetime.privateProgram, same, Set.mem_ofPred_eq]
  rw [equal]
  apply (CountableCoinOuterBound.bound coins _ (PrivateCoinProgramPrefix.select_measurable fuel) sectionEvent
    (fun tape => ∫⁻ world, PrivateCoinByteWork.lifetimeWork code publicData privateData (tape, world) * ((1 : ENNReal)/2^bits) ∂law) ?_).trans
  · calc
      _ = ∫⁻ execution, PrivateCoinByteWork.lifetimeWork code publicData privateData execution *
          ((1 : ENNReal)/2^bits) ∂coins.prod law :=
        (lintegral_prod _ ((PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData).mul_const _).aemeasurable).symm
      _ = _ := lintegral_mul_const _ (PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData)
      _ ≤ _ := le_rfl
  · intro tape
    dsimp only [sectionEvent, PrivateEvent, InterpreterScalarLifetime.privateProgram]
    rw [same]
    apply (private_prefix_work dummy ctx primitive size quota code publicData tape fuel _ limit bits calibrated).trans
    apply lintegral_mono
    intro world
    apply mul_le_mul' ?_ le_rfl
    exact le_iSup (fun index => PrivateCoinByteWork.prefixWork code publicData privateData index (tape, world)) fuel

theorem private_lifetime_expected (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (limit bits : ℕ) (calibrated : rate limit ≤ (256 : ENNReal) * (1 / 2^bits)) :
    (coins.prod law) {execution | ∃ fuel, PrivateEvent code publicData privateData dummy ctx primitive fuel limit execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * ((1 : ENNReal)/2^bits) := by
  let events := fun fuel => {execution | PrivateEvent code publicData privateData dummy ctx primitive fuel limit execution}
  have growing : Monotone events := by
    intro first later ordered execution occurred
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le ordered
    change PrivateEvent code publicData privateData dummy ctx primitive (first + extra) limit execution
    change PrivateEvent code publicData privateData dummy ctx primitive first limit execution at occurred
    unfold PrivateEvent InterpreterScalarLifetime.privateProgram at occurred ⊢
    rw [PrivateCoinByteMachine.take_resume]
    exact failure_bind _ _ execution.2 dummy ctx primitive limit occurred
  have union : {execution | ∃ fuel, PrivateEvent code publicData privateData dummy ctx primitive fuel limit execution} =
      ⋃ fuel, events fuel := by ext execution; simp [events]
  rw [union, growing.measure_iUnion]
  exact iSup_le (fun fuel => private_prefix_expected code publicData privateData dummy ctx primitive size quota limit bits fuel calibrated)

/-- A confined first draw whose literal request meets the byte threshold. -/
def PrivateLongRequestEvent (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (fuel limit minBytes : ℕ)
    (execution : PrivateCoinReplay.Tape × World) : Prop :=
  let program := InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel
  ∃ position,
    let packet := (runPrefix position program execution.2).run
    minBytes ≤ ScalarEquationWork.selectedBytes OracleProgramMachine.step packet ∧
      NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step packet execution.2

theorem private_prefix_expected_of_request_coefficient {coins : Measure PrivateCoinReplay.Tape}
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (limit minBytes fuel : ℕ) (coefficient : ENNReal)
    (calibrated : rate limit ≤ (minBytes : ENNReal) * coefficient) :
    (coins.prod law) {execution | PrivateLongRequestEvent code publicData privateData dummy ctx primitive fuel limit minBytes execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * coefficient := by
  let select := PrivateCoinProgramPrefix.select fuel
  let sectionEvent := fun values : Fin fuel → InputIndexedOracle.Byte => {world |
    PrivateLongRequestEvent code publicData privateData dummy ctx primitive fuel limit minBytes (PrivateCoinProgramPrefix.restore fuel values, world)}
  have same (tape : PrivateCoinReplay.Tape) := PrivateCoinProgramPrefix.selected_program code publicData privateData fuel tape
  have equal : {execution | PrivateLongRequestEvent code publicData privateData dummy ctx primitive fuel limit minBytes execution} =
      {execution : PrivateCoinReplay.Tape × World | execution.2 ∈ sectionEvent (select execution.1)} := by
    ext execution
    simp only [sectionEvent, select, PrivateLongRequestEvent, InterpreterScalarLifetime.privateProgram, same, Set.mem_ofPred_eq]
  rw [equal]
  apply (CountableCoinOuterBound.bound coins _ (PrivateCoinProgramPrefix.select_measurable fuel) sectionEvent
    (fun tape => ∫⁻ world, PrivateCoinByteWork.lifetimeWork code publicData privateData (tape, world) * coefficient ∂law) ?_).trans
  · calc
      _ = ∫⁻ execution, PrivateCoinByteWork.lifetimeWork code publicData privateData execution *
          coefficient ∂coins.prod law :=
        (lintegral_prod _ ((PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData).mul_const _).aemeasurable).symm
      _ = _ := lintegral_mul_const _ (PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData)
      _ ≤ _ := le_rfl
  · intro tape
    dsimp only [sectionEvent, PrivateLongRequestEvent, InterpreterScalarLifetime.privateProgram]
    rw [same]
    apply (byte_lifetime_of_min_request_length _ dummy ctx primitive limit minBytes size quota _ calibrated).trans
    apply lintegral_mono
    intro world
    apply mul_le_mul' ?_ le_rfl
    apply (Nat.cast_le.mpr (ByteScalarLogWork.private_prefix_bytes code publicData tape fuel _ world)).trans
    exact le_iSup (fun index => PrivateCoinByteWork.prefixWork code publicData privateData index (tape, world)) fuel

theorem private_lifetime_expected_of_request_coefficient (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (limit minBytes : ℕ) (coefficient : ENNReal)
    (calibrated : rate limit ≤ (minBytes : ENNReal) * coefficient) :
    (coins.prod law) {execution | ∃ fuel, PrivateLongRequestEvent code publicData privateData dummy ctx primitive fuel limit minBytes execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * coefficient := by
  let events := fun fuel => {execution | PrivateLongRequestEvent code publicData privateData dummy ctx primitive fuel limit minBytes execution}
  have growing : Monotone events := by
    intro first later ordered execution occurred
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le ordered
    change PrivateLongRequestEvent code publicData privateData dummy ctx primitive (first + extra) limit minBytes execution
    change PrivateLongRequestEvent code publicData privateData dummy ctx primitive first limit minBytes execution at occurred
    unfold PrivateLongRequestEvent InterpreterScalarLifetime.privateProgram at occurred ⊢
    rw [PrivateCoinByteMachine.take_resume]
    obtain ⟨position, long, tested⟩ := occurred
    obtain ⟨again, length⟩ := event_bind_with_request_length _ _ execution.2 dummy ctx primitive limit position tested
    exact ⟨position, length.symm ▸ long, again⟩
  have union : {execution | ∃ fuel, PrivateLongRequestEvent code publicData privateData dummy ctx primitive fuel limit minBytes execution} =
      ⋃ fuel, events fuel := by ext execution; simp [events]
  rw [union, growing.measure_iUnion]
  exact iSup_le (fun fuel => private_prefix_expected_of_request_coefficient code publicData privateData dummy ctx primitive size quota limit minBytes fuel coefficient calibrated)

theorem private_prefix_expected_of_min_request_length {coins : Measure PrivateCoinReplay.Tape}
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (limit minBytes bits fuel : ℕ) (calibrated : rate limit ≤ (minBytes : ENNReal) * (1 / 2^bits)) :
    (coins.prod law) {execution | PrivateLongRequestEvent code publicData privateData dummy ctx primitive fuel limit minBytes execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * ((1 : ENNReal)/2^bits) :=
  private_prefix_expected_of_request_coefficient code publicData privateData dummy ctx primitive size quota
    limit minBytes fuel _ calibrated

theorem private_lifetime_expected_of_min_request_length (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (limit minBytes bits : ℕ) (calibrated : rate limit ≤ (minBytes : ENNReal) * (1 / 2^bits)) :
    (coins.prod law) {execution | ∃ fuel, PrivateLongRequestEvent code publicData privateData dummy ctx primitive fuel limit minBytes execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * ((1 : ENNReal)/2^bits) :=
  private_lifetime_expected_of_request_coefficient coins code publicData privateData dummy ctx primitive size quota
    limit minBytes _ calibrated

/-- The three remaining earlier supports meet the same work rate once their
literal requests reach the respective byte thresholds. -/
theorem private_long_request_conflict_work (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (limit : ℕ) (minimum : 17 ≤ limit) (maximum : limit ≤ 19) :
    (coins.prod law) {execution | ∃ fuel, PrivateLongRequestEvent code publicData privateData dummy ctx primitive
      fuel limit (2 ^ (18 + 10 * (limit - 17))) execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * ((1 : ENNReal)/2^134) := by
  let threshold : ℕ := 2 ^ (18 + 10 * (limit - 17))
  apply private_lifetime_expected_of_min_request_length coins code publicData privateData dummy ctx primitive
    size quota limit threshold 134
  have rational : ((limit : NNReal)/32)^128 ≤ (threshold : NNReal) * (1/2^134) := by
    have cases : limit = 17 ∨ limit = 18 ∨ limit = 19 := by omega
    rcases cases with rfl | rfl | rfl <;> rw [← NNReal.coe_le_coe] <;> norm_num [threshold]
  simpa only [rate, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast, ENNReal.coe_ofNat, ENNReal.coe_one,
    ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^134 ≠ 0)] using ENNReal.coe_le_coe.mpr rational

/-- Two tested first reads within a specified observation distance. -/
def NearbyTestedPair {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (left right distance : ℕ) (world : World) : Prop :=
  ∃ first offset, offset < distance ∧
    NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step
      (runPrefix first program world).run world ∧
    NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step
      (runPrefix (first + offset + 1) program world).run world

theorem nearby_tested_pair_bytes {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (left right distance : ℕ) (total : left + right ≤ 39) :
    law {world | NearbyTestedPair program dummy ctx primitive left right distance world} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) *
        ((distance : ENNReal) * ((1 : ENNReal)/2^191)) ∂law := by
  classical
  apply attacker_pair_bytes program dummy ctx primitive size quota left right distance total (fun _ offset _ => offset < distance)
  intro first world
  change (∑' offset : ℕ, {j | j < distance}.indicator (fun _ => (1 : ENNReal)) offset) ≤ _
  rw [tsum_eq_sum (s := Finset.range distance)]
  · rw [Finset.sum_congr rfl (g := fun _ => (1 : ENNReal))]
    · simp
    · intro offset inside
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left (Finset.mem_range.mp inside)]
  · intro offset outside
    have notClose : ¬ offset < distance := fun inside => outside (Finset.mem_range.mpr inside)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right notClose]

private theorem private_pair_event_expected (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input)
    (event : Program PrivateCoinByteMachine.State → World → Prop) (coefficient : ENNReal)
    (extend : ∀ program (next : PrivateCoinByteMachine.State → Program PrivateCoinByteMachine.State) world,
      event program world → event (OracleProgram.bind program next) world)
    (charged : ∀ program, law {world | event program world} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * coefficient ∂law) :
    (coins.prod law) {execution | ∃ fuel, event
      (InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel) execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * coefficient := by
  let events := fun fuel => {execution : PrivateCoinReplay.Tape × World | event
    (InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel) execution.2}
  have growing : Monotone events := by
    intro first later ordered execution occurred
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le ordered
    change event (PrivateCoinByteMachine.take code publicData execution.1 (first + extra)
      (PrivateCoinByteMachine.initialise code privateData)) execution.2
    change event (PrivateCoinByteMachine.take code publicData execution.1 first
      (PrivateCoinByteMachine.initialise code privateData)) execution.2 at occurred
    rw [PrivateCoinByteMachine.take_resume]
    exact extend _ _ _ occurred
  rw [show {execution | ∃ fuel, event
      (InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel) execution.2} =
      ⋃ fuel, events fuel by ext execution; simp [events], growing.measure_iUnion]
  refine iSup_le fun fuel => ?_
  let sectionEvent := fun values : Fin fuel → InputIndexedOracle.Byte => {world | event
    (InterpreterScalarLifetime.privateProgram code publicData (PrivateCoinProgramPrefix.restore fuel values)
      privateData fuel) world}
  have same (tape : PrivateCoinReplay.Tape) := PrivateCoinProgramPrefix.selected_program code publicData privateData fuel tape
  rw [show events fuel =
      {execution | execution.2 ∈ sectionEvent (PrivateCoinProgramPrefix.select fuel execution.1)} by
    ext execution
    simp only [events, sectionEvent, InterpreterScalarLifetime.privateProgram, same, Set.mem_ofPred_eq]]
  apply (CountableCoinOuterBound.bound coins _ (PrivateCoinProgramPrefix.select_measurable fuel) sectionEvent
    (fun tape => ∫⁻ world, PrivateCoinByteWork.lifetimeWork code publicData privateData (tape, world) * coefficient ∂law) ?_).trans
  · calc
      _ = ∫⁻ execution, PrivateCoinByteWork.lifetimeWork code publicData privateData execution * coefficient ∂coins.prod law :=
        (lintegral_prod _ ((PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData).mul_const _).aemeasurable).symm
      _ = _ := lintegral_mul_const _ (PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData)
      _ ≤ _ := le_rfl
  · intro tape
    dsimp only [sectionEvent, InterpreterScalarLifetime.privateProgram]
    rw [same]
    apply (charged _).trans
    apply lintegral_mono
    intro world
    apply mul_le_mul' ?_ le_rfl
    apply (Nat.cast_le.mpr (ByteScalarLogWork.private_prefix_bytes code publicData tape fuel _ world)).trans
    exact le_iSup (fun index => PrivateCoinByteWork.prefixWork code publicData privateData index (tape, world)) fuel

/-- The observation distance restricts the event being charged on each
execution, even for an attacker whose overall observation count is unbounded. -/
theorem private_nearby_tested_pair_expected (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (left right distance : ℕ) (total : left + right ≤ 39) :
    (coins.prod law) {execution | ∃ fuel, NearbyTestedPair
      (InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel)
      dummy ctx primitive left right distance execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData *
        ((distance : ENNReal) * ((1 : ENNReal)/2^191)) := by
  apply private_pair_event_expected coins code publicData privateData
    (fun program world => NearbyTestedPair program dummy ctx primitive left right distance world)
    _ ?_ (fun program => nearby_tested_pair_bytes program dummy ctx primitive size quota left right distance total)
  rintro program next world ⟨first, offset, close, a, b⟩
  exact ⟨first, offset, close,
    (event_bind_with_request_length program next world dummy ctx primitive left first a).1,
    (event_bind_with_request_length program next world dummy ctx primitive right (first + offset + 1) b).1⟩

/-- The continuation rank is preserved by interpreter extension, so the
byte bound for the first eligible requests holds at arbitrary fuel. -/
theorem private_short_ranked_pair_product_expected (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (marker : TranscriptFrame.Frame)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (left right cap maxBytes : ℕ) (keyCheck : Option (List NativeTranscript.Observation → Input → Input → Prop) := none) :
    (coins.prod law) {execution | ∃ fuel, ShortRankedPair
      (InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel)
      marker dummy ctx primitive left right cap maxBytes execution.2 keyCheck} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData *
        ((cap : ENNReal) * (rate left * rate right / 256)) :=
  private_pair_event_expected coins code publicData privateData
    (fun program world => ShortRankedPair program marker dummy ctx primitive left right cap maxBytes world keyCheck)
    _ (fun _ next _ pair => pair.bind next)
    (fun program => attacker_pair_product_bytes program dummy ctx primitive size quota left right cap
      (fun first => rankedContinuation program first cap (fun _ packet => ShortMarkedContinuation ctx marker dummy maxBytes first packet keyCheck))
      (fun first => rankedContinuation_budget program first cap _))

/-- A capped ranked pair whose first request pays a prescribed input length. -/
def ShortRankedPairWithRequestFloor {A : Type} (program : Program A) (marker : TranscriptFrame.Frame)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (left right cap maxBytes minimum : ℕ) (world : World) (keyCheck : Option (List NativeTranscript.Observation → Input → Input → Prop) := none) : Prop :=
  ∃ first offset, rankedContinuation program first cap
    (fun _ packet => ShortMarkedContinuation ctx marker dummy maxBytes first packet keyCheck) offset
      (runPrefix (first + offset + 1) program world).run ∧
    minimum ≤ ScalarEquationWork.selectedBytes OracleProgramMachine.step (runPrefix first program world).run ∧
    NativeFinalNoNearbyColumns.event dummy ctx primitive left OracleProgramMachine.step
      (runPrefix first program world).run world ∧
    NativeFinalNoNearbyColumns.event dummy ctx primitive right OracleProgramMachine.step
      (runPrefix (first + offset + 1) program world).run world

theorem ShortRankedPairWithRequestFloor.bind {A B : Type} {program : Program A} (next : A → Program B)
    {marker : TranscriptFrame.Frame} {dummy : Digest} {ctx : Context}
    {primitive : GoldCommonSourceTable.Primitive ctx.parameters}
    {left right cap maxBytes minimum : ℕ} {world : World}
    {keyCheck : Option (List NativeTranscript.Observation → Input → Input → Prop)}
    (pair : ShortRankedPairWithRequestFloor program marker dummy ctx primitive left right cap maxBytes minimum world keyCheck) :
    ShortRankedPairWithRequestFloor (OracleProgram.bind program next) marker dummy ctx primitive
      left right cap maxBytes minimum world keyCheck := by
  obtain ⟨first, offset, selected, long, leftTest, rightTest⟩ := pair
  have firstBound := event_bind_with_request_length program next world dummy ctx primitive left first leftTest
  rw [rankedContinuation_at_prefix] at selected
  have before : first + offset + 1 < (run program world).run.2.length := by
    obtain ⟨_, late, _, _, _, _, _, _, read, _, _⟩ := selected.1
    obtain ⟨receipt, position⟩ := ProgramStreamReadCoverage.first program world (first + offset + 1) late read
    exact position ▸ (List.getElem?_eq_some_iff.mp receipt.outputAt).1
  have same (prior : ℕ) (bound : prior ≤ offset) :=
    shortMarked_before_bind program next world ctx marker dummy maxBytes first (first + prior + 1) (by omega) keyCheck
  refine ⟨first, offset, ?_, firstBound.2.symm ▸ long, firstBound.1,
    (event_bind_with_request_length program next world dummy ctx primitive right (first + offset + 1) rightTest).1⟩
  rw [rankedContinuation_at_prefix]
  refine ⟨(same offset le_rfl).mp selected.1, ?_⟩
  convert selected.2 using 1
  apply Finset.sum_congr rfl
  intro prior member
  rw [← same prior (Finset.mem_range.mp member).le]

theorem private_short_ranked_pair_expected_with_request_floor (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (marker : TranscriptFrame.Frame)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (left right cap maxBytes minimum : ℕ) (positive : 0 < minimum)
    (keyCheck : Option (List NativeTranscript.Observation → Input → Input → Prop) := none) :
    (coins.prod law) {execution | ∃ fuel, ShortRankedPairWithRequestFloor
      (InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel)
      marker dummy ctx primitive left right cap maxBytes minimum execution.2 keyCheck} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData *
        ((cap : ENNReal) * (rate left * rate right / minimum)) :=
  private_pair_event_expected coins code publicData privateData
    (fun program world => ShortRankedPairWithRequestFloor program marker dummy ctx primitive left right cap maxBytes minimum world keyCheck)
    _ (fun _ next _ pair => pair.bind next)
    (fun program => attacker_pair_product_bytes_with_request_floor program dummy ctx primitive size quota left right cap minimum positive
      (fun first => rankedContinuation program first cap (fun _ packet => ShortMarkedContinuation ctx marker dummy maxBytes first packet keyCheck))
      (fun first => rankedContinuation_budget program first cap _))

theorem private_short_ranked_pair_expected (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (marker : TranscriptFrame.Frame)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (left right cap maxBytes : ℕ) (total : left + right ≤ 39) :
    (coins.prod law) {execution | ∃ fuel, ShortRankedPair
      (InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel)
      marker dummy ctx primitive left right cap maxBytes execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData *
        ((cap : ENNReal) * ((1 : ENNReal)/2^191)) :=
  private_pair_event_expected coins code publicData privateData
    (fun program world => ShortRankedPair program marker dummy ctx primitive left right cap maxBytes world)
    _ (fun _ next _ pair => pair.bind next)
    (fun program => short_ranked_pair_bytes program marker dummy ctx primitive size quota left right cap maxBytes total)

theorem private_lifetime_work (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (limit bits : ℕ) (calibrated : rate limit ≤ (256 : ENNReal) * (1 / 2^bits)) :
    (2 : ENNReal)^bits *
        (coins.prod law) {execution | ∃ fuel, PrivateEvent code publicData privateData dummy ctx primitive fuel limit execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData := by
  calc
    _ ≤ (2 : ENNReal)^bits *
        (PrivateCoinByteWork.expectedWork coins code publicData privateData * (1 / 2^bits)) :=
      mul_le_mul' le_rfl (private_lifetime_expected coins code publicData privateData dummy ctx primitive size quota limit bits calibrated)
    _ = PrivateCoinByteWork.expectedWork coins code publicData privateData * ((2 : ENNReal)^bits * (1 / 2^bits)) := by ac_rfl
    _ = _ := by rw [one_div, ENNReal.mul_inv_cancel (by positivity) (by finiteness), mul_one]

/-- For any verifier continuation, only the first reads before handoff
are charged to the private interpreter's expected work here. -/
theorem private_continued_work {B : Type} (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (limit bits : ℕ) (calibrated : rate limit ≤ (256 : ENNReal) * (1 / 2^bits))
    (verify : PrivateCoinByteMachine.State → Program B) :
    (2 : ENNReal)^bits *
      (coins.prod law) {execution | ∃ fuel position,
        let attacker := InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel
        position < (run attacker execution.2).run.2.length ∧
        NativeFinalNoNearbyColumns.event dummy ctx primitive limit OracleProgramMachine.step
          (runPrefix position (OracleProgram.bind attacker verify) execution.2).run execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData := by
  refine (mul_le_mul' le_rfl (measure_mono ?_)).trans
    (private_lifetime_work coins code publicData privateData dummy ctx primitive size quota limit bits calibrated)
  rintro execution ⟨fuel, position, earlier, tested⟩
  exact ⟨fuel, position, event_before_handoff _ verify execution.2 dummy ctx primitive limit position earlier tested⟩

theorem verifier_joint_quote_index_budget {A B : Type} (program : Program A) (next : A → Program B)
    (ancestor : Input → Option Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (quota : ctx.parameters.queries.val = 128) (minimum : ℕ) (loss : ENNReal)
    (calibrated : ∀ unseen, minimum ≤ unseen → rate 23 * ((1 : ENNReal) / 256^unseen) ≤ loss)
    (cap : ℕ)
    (bounded : ∀ world, IndexKeyBound (next (run program world).run.1) world cap) :
    law {world | ∃ position, (run program world).run.2.length ≤ position ∧
      NativeFinalNoNearbyColumns.JointQuoteEvent ancestor dummy ctx primitive
        (runPrefix position (OracleProgram.bind program next) world).run world minimum} ≤
      (cap : ENNReal) * loss :=
  verifier_joint_quote_index_budget_limit program next ancestor dummy ctx primitive size quota minimum 23 loss calibrated cap bounded


end
end FormalProof4FHE.HasteBoots.NativeFinalColumnWork
