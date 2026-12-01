module
public import FormalProof4FHE.HasteBoots.NativeFinalPairedAvailability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
@[expose] public section

/-! The early-receipt loss uses the literal stream key and does not depend
on an externally chosen profile metadata field. Its accumulated risk is
bounded by the expected full-program observation count. -/
namespace FormalProof4FHE.HasteBoots.NativeFinalEarlyReceipt
open InputIndexedOracle (Input World law)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open OracleProgram (Program run runPrefix)
open NativeFieldVector (State)
open MeasureTheory ProbabilityTheory
noncomputable section

private def SameStream (first second : State) : Prop :=
  first.phase.pending.input = second.phase.pending.input ∧
  first.phase.consumed = second.phase.consumed ∧ first.remaining = second.remaining ∧ first.values = second.values

private theorem advance_stream (p : ℕ) (first second : State) (world : World)
    (same : SameStream first second) :
    SameStream
      (NativeFieldVector.advance p first (CanonicalTranscriptSampler.executePrefix p 1 first.phase world).1)
      (NativeFieldVector.advance p second (CanonicalTranscriptSampler.executePrefix p 1 second.phase world).1) := by
  obtain ⟨pending, consumed, remaining, values⟩ := same
  let raw := fun state : State =>
    InputIndexedOracle.bytes world state.phase.pending.input state.phase.consumed.length (CanonicalByteSampler.byteCount p)
  let next := fun state : State => {state.phase with consumed := state.phase.consumed ++ raw state}
  have step (state : State) :
      (CanonicalTranscriptSampler.executePrefix p 1 state.phase world).1 =
        if CanonicalTranscriptSampler.candidate p (raw state) < p then
          CanonicalTranscriptSampler.completed (raw state) (next state)
        else CanonicalTranscriptSampler.prepend (raw state) (CanonicalTranscriptSampler.paused (next state)) := by
    change (if CanonicalTranscriptSampler.candidate p (raw state) < p then
        (CanonicalTranscriptSampler.completed (raw state) (next state), _)
      else (CanonicalTranscriptSampler.prepend (raw state) (CanonicalTranscriptSampler.paused (next state)), _)).1 = _
    split <;> rfl
  have rawEq : raw first = raw second := by simp only [raw, pending, consumed]
  rw [step first, step second, rawEq]
  by_cases accepted : CanonicalTranscriptSampler.candidate p (raw second) < p
  · simp only [accepted, ite_true, NativeFieldVector.advance, CanonicalTranscriptSampler.completed,
      SameStream, next, pending, consumed, remaining, values, rawEq, and_self]
  · simp only [accepted, ite_false, NativeFieldVector.advance, CanonicalTranscriptSampler.prepend,
      CanonicalTranscriptSampler.paused, SameStream, next, pending, consumed, remaining, values, rawEq, and_self]

private theorem execute_stream (p fuel : ℕ) (first second : State) (world : World)
    (same : SameStream first second) :
    SameStream (NativeFieldVector.execute p fuel first world).1 (NativeFieldVector.execute p fuel second world).1 := by
  induction fuel generalizing first second with
  | zero => exact same
  | succ fuel ih =>
    by_cases done : first.remaining = 0
    · have also : second.remaining = 0 := same.2.2.1.symm.trans done
      simpa only [NativeFieldVector.execute, done, also, ite_true] using same
    · have also : second.remaining ≠ 0 := fun eq => done (same.2.2.1.trans eq)
      simp only [NativeFieldVector.execute, done, also, ite_false]
      exact ih _ _ (advance_stream p first second world same)

theorem event_profile {S A : Type} (first second : Digest) (step : S → OracleMachine.Command S A)
    (packet : (S ⊕ A) × List Observation) (world : World) :
    SingleOpeningEarlyReceiptBound.event first step packet world ↔
      SingleOpeningEarlyReceiptBound.event second step packet world := by
  unfold SingleOpeningEarlyReceiptBound.event
  apply exists_congr
  intro fuel
  cases chosen : SingleOpeningEarlyReceiptPrefixRisk.select step packet with
  | none =>
    simp only [SingleOpeningEarlyReceiptBound.finiteEvent,
      SingleOpeningFreshReceiptDigest.run_none _ _ _ _ _ chosen, SingleOpeningEarlyReceiptBound.matching]
  | some decoded =>
    simp only [SingleOpeningEarlyReceiptBound.finiteEvent,
      SingleOpeningFreshReceiptDigest.run_some _ _ _ _ _ _ chosen, SingleOpeningEarlyReceiptBound.matching]
    have details := execute_stream NativeFields.goldilocksModulus fuel
      (NativeFieldVector.initial (decoded.field.phase first) decoded.field.count.val)
      (NativeFieldVector.initial (decoded.field.phase second) decoded.field.count.val) world
      ⟨(SingleOpeningFieldInputView.phase_input decoded.field first).trans
        (SingleOpeningFieldInputView.phase_input decoded.field second).symm, rfl, rfl, rfl⟩
    have remaining : (SingleOpeningFreshReceiptDigest.collected first fuel decoded world).1.remaining =
        (SingleOpeningFreshReceiptDigest.collected second fuel decoded world).1.remaining := details.2.2.1
    have consumed : (SingleOpeningFreshReceiptDigest.collected first fuel decoded world).1.phase.consumed =
        (SingleOpeningFreshReceiptDigest.collected second fuel decoded world).1.phase.consumed := details.2.1
    rw [remaining, consumed]

theorem field_state_profile (field : SingleOpeningFieldInputView.View) (first second : Digest)
    (fuel : ℕ) (world : World) :
    let state (profile : Digest) := (NativeFieldVector.execute NativeFields.goldilocksModulus fuel
      (NativeFieldVector.initial (field.phase profile) field.count.val) world).1
    (state first).remaining = (state second).remaining ∧ (state first).values = (state second).values := by
  have details := execute_stream NativeFields.goldilocksModulus fuel
    (NativeFieldVector.initial (field.phase first) field.count.val)
    (NativeFieldVector.initial (field.phase second) field.count.val) world
    ⟨(SingleOpeningFieldInputView.phase_input field first).trans
      (SingleOpeningFieldInputView.phase_input field second).symm, rfl, rfl, rfl⟩
  exact details.2.2

theorem field_values_profile (field : SingleOpeningFieldInputView.View) (first second : Digest)
    (fuel : ℕ) (world : World) :
    NativeFieldVectorLaw.values NativeFields.goldilocksModulus fuel field.count.val (field.phase first) world =
      NativeFieldVectorLaw.values NativeFields.goldilocksModulus fuel field.count.val (field.phase second) world := by
  obtain ⟨remaining, words⟩ := field_state_profile field first second fuel world
  simp only [NativeFieldVectorLaw.values, NativeFieldVectorValues.project, remaining, words]

private theorem prefix_length_le {A : Type} (program : Program A) (position : ℕ) (world : World) :
    (runPrefix position program world).run.2.length ≤ (run program world).run.2.length := by
  induction position generalizing program with
  | zero => cases program <;> exact Nat.zero_le _
  | succ position ih =>
    cases program with
    | pure => exact Nat.le_refl _
    | start key next => exact Nat.succ_le_succ (ih next)
    | hash key next => exact Nat.succ_le_succ (ih (next (InputIndexedOracle.sha512 world key)))
    | read key offset count next =>
      exact Nat.succ_le_succ (ih (next (InputIndexedOracle.bytes world key offset count)))

private theorem guesses_le_length (history : List Observation) :
    (NativeReceiptPrefixView.guesses 72 history).card ≤ history.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

set_option exponentiation.threshold 1024 in
private theorem short_rate :
    ((2^256 : ℕ) : ENNReal) / 2^576 + 1/2^512 ≤ (1 : ENNReal)/2^256 := by
  have rate : ((2^256 : ℕ) : NNReal) / 2^576 + 1/2^512 ≤ (1 : NNReal)/2^256 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  have cast := ENNReal.coe_le_coe.mpr rate
  simpa only [ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_one,
    ENNReal.coe_div (by positivity : (2 : NNReal)^576 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^512 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^256 ≠ 0)] using cast

set_option exponentiation.threshold 1024 in
private theorem double_rate : (1 : ENNReal)/2^256 + 1/2^256 = 1/2^255 := by
  have rate : (1 : NNReal)/2^256 + 1/2^256 = 1/2^255 := by
    apply NNReal.coe_injective
    norm_num
  have cast := congrArg ((↑) : NNReal → ENNReal) rate
  simpa only [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_one,
    ENNReal.coe_div (by positivity : (2 : NNReal)^256 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^255 ≠ 0)] using cast

private def capped {A : Type} (packet : (Program A ⊕ A) × List Observation) (world : World) : Prop :=
  packet.2.length ≤ 2^256 ∧ SingleOpeningEarlyReceiptBound.event (fun _ => 0) OracleProgramMachine.step packet world

private def score {A : Type} (packet : (Program A ⊕ A) × List Observation) : ENNReal :=
  (SingleOpeningEarlyReceiptPrefixRisk.select OracleProgramMachine.step packet).elim 0 (fun _ => 1/2^256)

private theorem conditional {A : Type} (program : Program A) (position : ℕ) (world : World) :
    let past := fun other => runPrefix position program other
    (law[|{other | (past other).run = (past world).run}])
      {other | capped (past other).run other} ≤ score (past world).run := by
  dsimp only
  let replay := OracleProgram.prefix_replay position program
  let step := @OracleProgramMachine.step A
  let profile : Digest := fun _ => 0
  by_cases short : (runPrefix position program world).run.2.length ≤ 2^256
  · rw [NativeShakeProjection.conditional_event_congr replay world
      (fun other => capped (runPrefix position program other).run other)
      (fun other => SingleOpeningEarlyReceiptBound.event profile step (runPrefix position program other).run other) (by
        intro other same
        simp only [capped, same, short, true_and, profile, step])]
    apply (SingleOpeningEarlyReceiptBound.conditional_bound replay profile step world).trans
    change _ ≤ (SingleOpeningEarlyReceiptPrefixRisk.select step (runPrefix position program world).run).elim 0 _
    cases found : SingleOpeningEarlyReceiptPrefixRisk.select step (runPrefix position program world).run with
    | none =>
      simp only [SingleOpeningEarlyReceiptBound.risk, SingleOpeningEarlyReceiptPrefixRisk.risk,
        SingleOpeningFreshReceiptLifetime.risk, found, Option.elim_none, zero_add, le_refl]
    | some view =>
      rw [SingleOpeningEarlyReceiptBound.risk_selected step _ view found]
      simp only [Option.elim_some]
      have count := (guesses_le_length (runPrefix position program world).run.2).trans short
      exact (add_le_add (ENNReal.div_le_div_right (Nat.cast_le.mpr count) _) le_rfl).trans short_rate
  · rw [NativeShakeProjection.conditional_event_congr replay world
      (fun other => capped (runPrefix position program other).run other) (fun _ => False)
      (by intro other same; simp only [capped, same, short, false_and])]
    simp only [Set.ofPred_false, measure_empty, zero_le]

private theorem capped_lifetime {A : Type} (program : Program A) :
    law {world | ∃ position, capped (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^256) ∂law := by
  have split : {world | ∃ position, capped (runPrefix position program world).run world} =
      ⋃ position : ℕ, {world | capped (runPrefix position program world).run world} := by
    ext world
    simp
  rw [split]
  apply (measure_iUnion_le _).trans
  have each (position : ℕ) : law {world | capped (runPrefix position program world).run world} ≤
      ∫⁻ world, score (runPrefix position program world).run ∂law :=
    OracleFiberOuterBound.score_bound (OracleProgram.prefix_replay position program) _ score
      (fun world => conditional program position world)
  apply (ENNReal.tsum_le_tsum each).trans
  rw [← lintegral_tsum (fun position =>
    (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) score).aemeasurable)]
  apply lintegral_mono
  intro world
  apply ProgramObservationClock.score_sum program world score
  · intro packet
    unfold score
    cases SingleOpeningEarlyReceiptPrefixRisk.select OracleProgramMachine.step packet
    · exact zero_le
    · exact le_rfl
  · intro packet absent
    simp only [score, SingleOpeningEarlyReceiptPrefixRisk.select, CausalStreamExposure.firstRead, absent,
      Option.bind_eq_bind, Option.bind_none, Option.elim_none]

theorem lifetime {A : Type} (program : Program A) :
    law {world | ∃ position profile, SingleOpeningEarlyReceiptBound.event profile OracleProgramMachine.step
      (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^255) ∂law := by
  let work := fun world => ((run program world).run.2.length : ENNReal)
  have measurable : Measurable work :=
    OracleExecutionLaw.score_measurable (OracleProgram.run_replay program) (fun packet => packet.2.length)
  let short := {world | ∃ position, capped (runPrefix position program world).run world}
  let long := {world | (2^256 : ENNReal) ≤ work world}
  have included : {world | ∃ position profile, SingleOpeningEarlyReceiptBound.event profile OracleProgramMachine.step
      (runPrefix position program world).run world} ⊆ short ∪ long := by
    rintro world ⟨position, profile, guessed⟩
    by_cases small : (runPrefix position program world).run.2.length ≤ 2^256
    · exact Or.inl ⟨position, small, (event_profile profile _ _ _ _).mp guessed⟩
    · apply Or.inr
      change (2^256 : ENNReal) ≤ ((run program world).run.2.length : ENNReal)
      have bound : 2^256 ≤ (run program world).run.2.length :=
        (le_of_lt (Nat.lt_of_not_ge small)).trans (prefix_length_le program position world)
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le.mpr bound :
        ((2^256 : ℕ) : ENNReal) ≤ ((run program world).run.2.length : ENNReal))
  have tail : law long ≤ (∫⁻ world, work world ∂law) / 2^256 :=
    meas_ge_le_lintegral_div measurable.aemeasurable (by positivity) (by simp)
  have small := capped_lifetime program
  change law short ≤ ∫⁻ world, work world * ((1 : ENNReal)/2^256) ∂law at small
  change _ ≤ ∫⁻ world, work world * ((1 : ENNReal)/2^255) ∂law
  refine ((measure_mono included).trans ((measure_union_le _ _).trans (add_le_add small tail))).trans ?_
  have workDiv : (∫⁻ world, work world ∂law) / 2^256 =
      (∫⁻ world, work world ∂law) * ((1 : ENNReal)/2^256) := by
    simp only [div_eq_mul_inv, one_mul]
  rw [lintegral_mul_const _ measurable, lintegral_mul_const _ measurable, workDiv, ← mul_add, double_rate]

/-- Every actual paired verification reaches two recovered cuts, or it
exhibits an early receipt covered by the observation bound. -/
theorem paired_dichotomy {A : Type} {program : Program A} {dummy : Digest} {world : World}
    (evidence : NativeFinalPairedAvailability.Evidence program dummy world) :
    (∃ position profile, SingleOpeningEarlyReceiptBound.event profile OracleProgramMachine.step
      (runPrefix position program world).run world) ∨
    ∃ (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world)
      (left right : NativeGoldPcsExecution.Context)
      (_ : NativeFinalPairedAvailability.AtCut program dummy world left cut.earlier)
      (_ : NativeFinalPairedAvailability.AtCut program dummy world right
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label NativeFinalColumnOverlap.domain
          NativeFinalColumnOverlap.count)),
      left.parameters = right.parameters ∧ left.root = right.root ∧
      NativeFinalColumnOverlapLifetime.nativeDraw cut.earlier world = cut.firstDraw ∧
      NativeFirstIndexSelector.selectMarked NativeGoldKeySwitchInputAncestor.marker
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label NativeFinalColumnOverlap.domain
          NativeFinalColumnOverlap.count) = some cut.earlier := by
  obtain ⟨cut, actual, selected, early | paired⟩ := evidence
  · exact Or.inl early
  · obtain ⟨left, right, first, second, parameters, root⟩ := paired
    exact Or.inr ⟨cut, left, right, first, second, parameters, root, actual, selected⟩

end
end FormalProof4FHE.HasteBoots.NativeFinalEarlyReceipt
