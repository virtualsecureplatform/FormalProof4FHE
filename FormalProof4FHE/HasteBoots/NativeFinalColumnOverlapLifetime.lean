module
public import FormalProof4FHE.HasteBoots.NativeFinalColumnOverlap
public import FormalProof4FHE.HasteBoots.OracleFiberOuterBound
public import FormalProof4FHE.HasteBoots.ProgramObservationClock
@[expose] public section

/-! A prefix-selected final column key is charged at its actual first
positive read. The ancestor selector is a deterministic function of the
literal key. -/
namespace FormalProof4FHE.HasteBoots.NativeFinalColumnOverlapLifetime
open InputIndexedOracle (Input World law)
open NativeTranscript (Observation)
open OracleProgram (Program run runPrefix)
open NativeFinalColumnOverlap (Draw domain count)
open MeasureTheory ProbabilityTheory OracleSpec OracleComp
noncomputable section

def nativeDraw (key : Input) (world : World) : Draw :=
  NativeIndexRequest.typedDraws 5 128 (InputIndexedOracle.block world key 0 (128*8))

theorem nativeDraw_value (parent : NativeTranscript.Transcript) (label : Input) (world : World) :
    NativeIndexFirstReadLaw.values 5 parent label domain count world =
      some (nativeDraw (NativePrequeryIndexLaw.requestInput parent label domain count) world) :=
  NativeIndexFirstReadLaw.values_run 5 parent label domain count (by decide +kernel) rfl world

theorem raw_conditional {A : Type} (program : Program A) (position : ℕ) (world : World)
    (key : Input) (chosen : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run = some key)
    (test : Draw → Prop) :
    (law[|{other | (runPrefix position program other).run = (runPrefix position program world).run}])
      {other | test (nativeDraw key other)} = Pr{let draw ← $ᵗ Draw}[test draw] := by
  unfold nativeDraw
  rw [NativePrequeryIndexLaw.conditional_event (OracleProgram.prefix_replay position program) world key 0 5 128]
  have fresh := CausalStreamExposure.firstRead_fresh OracleProgramMachine.step (runPrefix position program world).run key chosen world 0
  have identity : CachedOracleResponse.mask (ObservationReplay.footprint (runPrefix position program world).run.2) world
      (CachedOracleResponse.shakeCoordinates key 0 (128*8)) = id := by
    funext bytes index
    unfold CachedOracleResponse.mask
    apply ite_eq_right
    have absent := fresh index.val (by omega)
    unfold NativeShakeKernel.observed at absent
    split at absent
    · contradiction
    · simpa only [CachedOracleResponse.shakeCoordinates, Nat.zero_add] using
        (by assumption : Sum.inl (key, index.val) ∉ ObservationReplay.footprint (runPrefix position program world).run.2)
  simp only [identity, id_eq]
  exact NativeAtomicIndexLaw.uniform_draws 5 128 (by decide) test

def select {A : Type} (ancestor : Input → Option Input) (packet : (Program A ⊕ A) × List Observation) :
    Option (Input × Draw) := do
  let key ← CausalStreamExposure.firstRead OracleProgramMachine.step packet
  let earlier ← ancestor key
  let first ← NativeIndexQuoteView.draw 5 128 earlier key
  if 25 ≤ (Finset.univ.image first).card then some (key, first) else none

def score {A : Type} (ancestor : Input → Option Input) (packet : (Program A ⊕ A) × List Observation) : ENNReal :=
  if (select ancestor packet).isSome then (1 : ENNReal)/2^133 else 0

def event {A : Type} (ancestor : Input → Option Input) (packet : (Program A ⊕ A) × List Observation) (world : World) : Prop :=
  (select ancestor packet).elim False (fun (key, first) =>
    (Finset.univ.image first ∩ Finset.univ.image (nativeDraw key world)).card < 8)

theorem conditional {A : Type} (program : Program A) (position : ℕ) (world : World)
    (ancestor : Input → Option Input) :
    let packet := (runPrefix position program world).run
    (law[|{other | (runPrefix position program other).run = packet}])
        {other | event ancestor (runPrefix position program other).run other} ≤ score ancestor packet := by
  dsimp only
  rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position program) world
    (fun other => event ancestor (runPrefix position program other).run other)
    (fun other => event ancestor (runPrefix position program world).run other) (by intro other same; rw [same])]
  cases selected : select ancestor (runPrefix position program world).run with
  | none => simp only [event, score, selected, Option.elim_none, Set.ofPred_false, measure_empty, Option.isSome_none,
      Bool.false_eq_true, ite_false, le_refl]
  | some chosen =>
    obtain ⟨key, first⟩ := chosen
    have found := selected
    unfold select at found
    simp only [Option.bind_eq_bind] at found
    obtain ⟨input, firstRead, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨earlier, _, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨draw, _, found⟩ := Option.bind_eq_some_iff.mp found
    split at found
    next enough =>
      cases found
      simp only [event, score, selected, Option.elim_some, Option.isSome_some, ite_true]
      rw [raw_conditional program position world key firstRead
        (fun later => (Finset.univ.image first ∩ Finset.univ.image later).card < 8)]
      exact BalancedTwoOpeningColumns.final_known_coverage _ enough
    next => contradiction

/-- The large-support case pays at most one charge per original program
observation. The selected events permit arbitrary adaptive request bytes. -/
theorem lifetime {A : Type} (program : Program A) (ancestor : Input → Option Input) :
    law {world | ∃ position, event ancestor (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^133) ∂law := by
  have split : {world | ∃ position, event ancestor (runPrefix position program world).run world} =
      ⋃ position : ℕ, {world | event ancestor (runPrefix position program world).run world} := by ext world; simp
  rw [split]
  apply (measure_iUnion_le _).trans
  have each (position : ℕ) : law {world | event ancestor (runPrefix position program world).run world} ≤
      ∫⁻ world, score ancestor (runPrefix position program world).run ∂law :=
    OracleFiberOuterBound.score_bound (OracleProgram.prefix_replay position program) _ (score ancestor)
      (fun world => conditional program position world ancestor)
  apply (ENNReal.tsum_le_tsum each).trans
  rw [←lintegral_tsum (fun position =>
    (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) (score ancestor)).aemeasurable)]
  apply lintegral_mono
  intro world
  apply ProgramObservationClock.score_sum program world (score ancestor)
  · intro packet
    unfold score
    split
    · exact le_rfl
    · exact bot_le
  · intro packet absent
    simp only [score, select, CausalStreamExposure.firstRead, absent, Option.bind_eq_bind, Option.bind_none,
      Option.isSome_none, Bool.false_eq_true, ite_false]

def firstReadPacketTest {A : Type} (test : ((Program A ⊕ A) × List Observation) → Input → Draw → Prop) (packet : (Program A ⊕ A) × List Observation) (world : World) :
    Prop :=
  (CausalStreamExposure.firstRead OracleProgramMachine.step packet).elim False (fun key => test packet key (nativeDraw key world))

/-- A test of the initial 1024 bytes is charged once per fresh stream,
even when the first positive read starts at a different offset. -/
theorem first_read_packet_test_lifetime {A : Type} (program : Program A)
    (test : ((Program A ⊕ A) × List Observation) → Input → Draw → Prop) (rate : ENNReal)
    (bound : ∀ packet key, Pr{let draw ← $ᵗ Draw}[test packet key draw] ≤ rate) :
    law {world | ∃ position, firstReadPacketTest test (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * rate ∂law := by
  let score := fun packet : (Program A ⊕ A) × List Observation =>
    (CausalStreamExposure.firstRead OracleProgramMachine.step packet).elim 0 (fun _ => rate)
  have split : {world | ∃ position, firstReadPacketTest test (runPrefix position program world).run world} =
      ⋃ position : ℕ, {world | firstReadPacketTest test (runPrefix position program world).run world} := by
    ext world
    simp
  rw [split]
  apply (measure_iUnion_le _).trans
  have each (position : ℕ) :
      law {world | firstReadPacketTest test (runPrefix position program world).run world} ≤
      ∫⁻ world, score (runPrefix position program world).run ∂law := by
    apply OracleFiberOuterBound.score_bound (OracleProgram.prefix_replay position program) _ score
    intro world
    rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position program) world
      (fun other => firstReadPacketTest test (runPrefix position program other).run other)
      (fun other => firstReadPacketTest test (runPrefix position program world).run other)
      (by intro other same; rw [same])]
    cases selected : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run with
    | none => simp only [firstReadPacketTest, score, selected, Option.elim_none, Set.ofPred_false, measure_empty, le_refl]
    | some key =>
      simp only [firstReadPacketTest, score, selected, Option.elim_some]
      exact (raw_conditional program position world key selected (test (runPrefix position program world).run key)).le.trans
        (bound _ _)
  apply (ENNReal.tsum_le_tsum each).trans
  rw [← lintegral_tsum (fun position =>
    (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) score).aemeasurable)]
  apply lintegral_mono
  intro world
  apply ProgramObservationClock.score_sum program world score
  · intro packet
    unfold score
    cases CausalStreamExposure.firstRead OracleProgramMachine.step packet
    · exact bot_le
    · exact le_rfl
  · intro packet absent
    simp only [score, CausalStreamExposure.firstRead, absent, Option.elim_none]

def firstReadTest {A : Type} (test : Draw → Prop) (packet : (Program A ⊕ A) × List Observation) (world : World) :
    Prop :=
  firstReadPacketTest (fun _ _ => test) packet world

theorem first_read_test_lifetime {A : Type} (program : Program A)
    (test : Draw → Prop) (rate : ENNReal) (bound : Pr{let draw ← $ᵗ Draw}[test draw] ≤ rate) :
    law {world | ∃ position, firstReadTest test (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * rate ∂law :=
  first_read_packet_test_lifetime program (fun _ _ => test) rate (fun _ _ => bound)

/-- Fewer than the eight distinct columns needed by the reconstruction step. -/
theorem final_support_at_most_seven [SampleableType Draw] :
    Pr{let draw ← $ᵗ Draw}[(Finset.univ.image draw).card ≤ 7] ≤ (1 : ENNReal) / 2^258 := by
  have coverage := BalancedTwoOpeningColumns.final_known_coverage_of_minimum Finset.univ 32 7 (by simp) (by decide)
  have rational : (Nat.choose 32 7 : NNReal) * BalancedTwoOpeningColumns.miss 32 128 25 ≤ 1 / 2^258 := by
    rw [← NNReal.coe_le_coe]
    rw [show (258 : ℕ) = 129 + 129 by decide, pow_add]
    norm_num [BalancedTwoOpeningColumns.miss, show Nat.choose 32 7 = 3365856 by decide]
  have rate := ENNReal.coe_le_coe.mpr rational
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, BalancedTwoOpeningColumns.coe_miss 32 128 25 (by decide),
    ENNReal.coe_div (by positivity : (2 : NNReal)^258 ≠ 0), ENNReal.coe_one,
    ENNReal.coe_pow, ENNReal.coe_ofNat] at rate
  simpa only [Finset.univ_inter] using coverage.trans (by
    simpa only [ColumnOpening.missBound, Fintype.card_fin] using rate)

theorem support_at_most_seven_lifetime {A : Type} (program : Program A) :
    law {world | ∃ position, firstReadTest (fun draw => (Finset.univ.image draw).card ≤ 7)
      (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law :=
  first_read_test_lifetime program _ _ final_support_at_most_seven

theorem thin_support_lifetime {A : Type} (program : Program A) :
    law {world | ∃ position, firstReadTest (fun draw => (Finset.univ.image draw).card ≤ 13)
      (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^137) ∂law :=
  first_read_test_lifetime program _ _ BalancedTwoOpeningColumns.final_support_at_most_thirteen

end
end FormalProof4FHE.HasteBoots.NativeFinalColumnOverlapLifetime
