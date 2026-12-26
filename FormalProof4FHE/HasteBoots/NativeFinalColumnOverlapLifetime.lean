module
public import FormalProof4FHE.HasteBoots.NativeFinalColumnOverlap
public import FormalProof4FHE.HasteBoots.FinalSourceNoNearbyPair
public import FormalProof4FHE.HasteBoots.ProgramStreamReadCoverage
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

theorem raw_conditional_replay {A : Type} {past : World → NativeTranscript.Execution (Program A ⊕ A)}
    (replay : ObservationReplay.Replayable past) (world : World)
    (key : Input) (chosen : CausalStreamExposure.firstRead OracleProgramMachine.step (past world).run = some key)
    (test : Draw → Prop) :
    (law[|{other | (past other).run = (past world).run}])
      {other | test (nativeDraw key other)} = Pr{let draw ← $ᵗ Draw}[test draw] := by
  unfold nativeDraw
  rw [NativePrequeryIndexLaw.conditional_event replay world key 0 5 128]
  have fresh := CausalStreamExposure.firstRead_fresh OracleProgramMachine.step (past world).run key chosen world 0
  have identity : CachedOracleResponse.mask (ObservationReplay.footprint (past world).run.2) world
      (CachedOracleResponse.shakeCoordinates key 0 (128*8)) = id := by
    funext bytes index
    unfold CachedOracleResponse.mask
    apply ite_eq_right
    have absent := fresh index.val (by omega)
    unfold NativeShakeKernel.observed at absent
    split at absent
    · contradiction
    · simpa only [CachedOracleResponse.shakeCoordinates, Nat.zero_add] using
        (by assumption : Sum.inl (key, index.val) ∉ ObservationReplay.footprint (past world).run.2)
  simp only [identity, id_eq]
  exact NativeAtomicIndexLaw.uniform_draws 5 128 (by decide) test

theorem raw_conditional {A : Type} (program : Program A) (position : ℕ) (world : World)
    (key : Input) (chosen : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run = some key)
    (test : Draw → Prop) :
    (law[|{other | (runPrefix position program other).run = (runPrefix position program world).run}])
      {other | test (nativeDraw key other)} = Pr{let draw ← $ᵗ Draw}[test draw] :=
  raw_conditional_replay (OracleProgram.prefix_replay position program) world key chosen test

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
  apply (tsum_le_tsum each).trans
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
theorem first_read_packet_test_score {A : Type} (program : Program A)
    (test : ((Program A ⊕ A) × List Observation) → Input → Draw → Prop) (rate : ((Program A ⊕ A) × List Observation) → Input → ENNReal)
    (bound : ∀ packet key, Pr{let draw ← $ᵗ Draw}[test packet key draw] ≤ rate packet key) :
    law {world | ∃ position, firstReadPacketTest test (runPrefix position program world).run world} ≤
      ∫⁻ world, (∑' position : ℕ, (CausalStreamExposure.firstRead OracleProgramMachine.step
        (runPrefix position program world).run).elim 0 (rate (runPrefix position program world).run)) ∂law := by
  let score := fun packet : (Program A ⊕ A) × List Observation =>
    (CausalStreamExposure.firstRead OracleProgramMachine.step packet).elim 0 (rate packet)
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
  apply (tsum_le_tsum each).trans
  rw [← lintegral_tsum (fun position =>
    (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) score).aemeasurable)]

/-- A test of the initial 1024 bytes is charged once per fresh stream,
even when the first positive read starts at a different offset. -/
theorem first_read_packet_test_lifetime {A : Type} (program : Program A)
    (test : ((Program A ⊕ A) × List Observation) → Input → Draw → Prop) (rate : ENNReal)
    (bound : ∀ packet key, Pr{let draw ← $ᵗ Draw}[test packet key draw] ≤ rate) :
    law {world | ∃ position, firstReadPacketTest test (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * rate ∂law := by
  let score := fun packet : (Program A ⊕ A) × List Observation =>
    (CausalStreamExposure.firstRead OracleProgramMachine.step packet).elim 0 (fun _ => rate)
  apply (first_read_packet_test_score program test (fun _ _ => rate) bound).trans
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

/-- The earlier draw may depend on the observed prefix and on the selected key.
Each fresh stream contributes the uniform overlap probability for that earlier draw. -/
theorem adaptive_overlap_score {A : Type} (program : Program A)
    (earlier : ((Program A ⊕ A) × List Observation) → Input → Draw) :
    let defect := fun packet key (later : Draw) =>
      (Finset.univ.image (earlier packet key) ∩ Finset.univ.image later).card < 8
    law {world | ∃ position, firstReadPacketTest defect (runPrefix position program world).run world} ≤
      ∫⁻ world, (∑' position : ℕ, let packet := (runPrefix position program world).run
        (CausalStreamExposure.firstRead OracleProgramMachine.step packet).elim 0
          (fun key => Pr{let later ← $ᵗ Draw}[defect packet key later])) ∂law := by
  intro defect
  exact first_read_packet_test_score program defect
    (fun packet key => Pr{let later ← $ᵗ Draw}[defect packet key later]) (fun _ _ => le_rfl)

/-- A fixed inspection time may choose the second stream after learning the first
draw. Its overlap loss uses only the marginal law of the earlier packet value. -/
theorem adaptive_overlap_at_cut {A : Type} {past : World → NativeTranscript.Execution (Program A ⊕ A)}
    (replay : ObservationReplay.Replayable past)
    (earlier : ((Program A ⊕ A) × List Observation) → Draw)
    (uniform : law.map (fun w => earlier (past w).run) =
      uniformOn Set.univ) :
    law {world | firstReadPacketTest (fun packet _ later =>
      (Finset.univ.image (earlier packet) ∩ Finset.univ.image later).card < 8)
      (past world).run world} ≤ (1 : ENNReal)/2^135 := by
  let few := fun (a b : Draw) => (Finset.univ.image a ∩ Finset.univ.image b).card < 8
  let risk := fun a : Draw => Pr{let later ← $ᵗ Draw}[few a later]
  let test := fun (packet : (Program A ⊕ A) × List Observation) (_ : Input) => few (earlier packet)
  apply (OracleFiberOuterBound.score_bound replay _ (fun packet => risk (earlier packet)) ?_).trans
  · have measurable : Measurable (fun w => earlier (past w).run) :=
      fun event _ => OracleExecutionLaw.event_measurable replay (fun packet => earlier packet ∈ event)
    rw [← lintegral_map Measurable.of_discrete measurable, uniform,
      ← SampleableType.evalDist_uniformSample]
    let next := fun a : Draw => (do
      let b ← $ᵗ Draw
      pure (a, b) : ProbComp (Draw × Draw))
    have transfer := prEvent_bind_eq_lintegral_of_discrete ($ᵗ Draw) next (fun pair => few pair.1 pair.2)
    simp only [next, prEvent_norm] at transfer
    change (∫⁻ a, Pr{let b ← $ᵗ Draw}[few a b] ∂𝒟[$ᵗ Draw]) ≤ _
    rw [← transfer]
    exact BalancedTwoOpeningColumns.final_shared_draws_coverage
  · intro world
    change (law[|{other | (past other).run = (past world).run}])
      {other | firstReadPacketTest test (past other).run other} ≤ _
    rw [NativeShakeProjection.conditional_event_congr replay world
      (fun other => firstReadPacketTest test (past other).run other)
      (fun other => firstReadPacketTest test (past world).run other)
      (by intro other same; rw [same])]
    cases selected : CausalStreamExposure.firstRead OracleProgramMachine.step (past world).run with
    | none => simp only [firstReadPacketTest, selected, Option.elim_none, Set.ofPred_false, measure_empty, zero_le]
    | some key =>
      simp only [firstReadPacketTest, selected, Option.elim_some]
      exact (raw_conditional_replay replay world key selected _).le

theorem adaptive_overlap_at_position {A : Type} (program : Program A) (position : ℕ)
    (earlier : ((Program A ⊕ A) × List Observation) → Draw)
    (uniform : law.map (fun w => earlier (runPrefix position program w).run) =
      uniformOn Set.univ) :
    law {world | firstReadPacketTest (fun packet _ later =>
      (Finset.univ.image (earlier packet) ∩ Finset.univ.image later).card < 8)
      (runPrefix position program world).run world} ≤ (1 : ENNReal)/2^135 :=
  adaptive_overlap_at_cut (OracleProgram.prefix_replay position program) earlier uniform

theorem nativeDraw_uniform (key : Input) : law.map (nativeDraw key) = uniformOn Set.univ := by
  have blockLaw : law.map (fun w => InputIndexedOracle.block w key 0 (128*8)) =
      uniformOn Set.univ := InputIndexedOracle.finite_coordinates_uniform _
        (CachedOracleResponse.shake_distinct key 0 (128*8))
  change law.map ((NativeIndexRequest.typedDraws 5 128) ∘ _) = _
  rw [← Measure.map_map Measurable.of_discrete (InputIndexedOracle.block_measurable key 0 (128*8)), blockLaw]
  ext event he
  rw [Measure.map_apply Measurable.of_discrete he]
  have decoded := NativeAtomicIndexLaw.uniform_draws 5 128 (by decide) (fun a => a ∈ event)
  simpa [prEvent_eq_evalDist_of_discrete, SampleableType.evalDist_uniformSample, Set.preimage] using decoded

theorem adaptive_overlap_fixed_predecessor {A : Type} (program : Program A) (position : ℕ)
    (key : Input) (earlier : ((Program A ⊕ A) × List Observation) → Draw)
    (recovered : ∀ w, earlier (runPrefix position program w).run = nativeDraw key w) :
    law {world | firstReadPacketTest (fun _ _ later =>
      (Finset.univ.image (nativeDraw key world) ∩ Finset.univ.image later).card < 8)
      (runPrefix position program world).run world} ≤ (1 : ENNReal)/2^135 := by
  have dist := nativeDraw_uniform key
  have bound := adaptive_overlap_at_position program position earlier (by simpa only [recovered] using dist)
  refine (measure_mono ?_).trans bound
  intro world hit
  simp only [Set.mem_ofPred_eq, firstReadPacketTest, recovered] at hit ⊢
  exact hit

/-- A stopped branch may omit either request. Recovery is required only on
branches where the second packet actually records a predecessor. -/
theorem optional_two_read_overlap_weighted {A B : Type} {first : World → NativeTranscript.Execution (Program A ⊕ A)}
    {second : World → NativeTranscript.Execution (Program B ⊕ B)}
    (firstReplay : ObservationReplay.Replayable first) (secondReplay : ObservationReplay.Replayable second)
    (earlier : ((Program B ⊕ B) × List Observation) → Option Draw)
    (selected : ∀ w a, earlier (second w).run = some a → ∃ key,
      CausalStreamExposure.firstRead OracleProgramMachine.step (first w).run = some key ∧ a = nativeDraw key w) :
    law {w | ∃ a, earlier (second w).run = some a ∧ firstReadPacketTest (fun _ _ b =>
      (Finset.univ.image a ∩ Finset.univ.image b).card < 8) (second w).run w} ≤
      law {w | (CausalStreamExposure.firstRead OracleProgramMachine.step (first w).run).isSome} * ((1 : ENNReal)/2^135) := by
  classical
  let few := fun (a b : Draw) => (Finset.univ.image a ∩ Finset.univ.image b).card < 8
  have localRisk {T : Type} {past : World → NativeTranscript.Execution (Program T ⊕ T)}
      (replay : ObservationReplay.Replayable past) (w : World) (test : Draw → Prop) :
      (law[|{v | (past v).run = (past w).run}])
        {v | firstReadPacketTest (fun _ _ => test) (past v).run v} ≤ Pr{let b ← $ᵗ Draw}[test b] := by
    rw [NativeShakeProjection.conditional_event_congr replay w _
      (fun v => firstReadPacketTest (fun _ _ => test) (past w).run v) (by intro v same; rw [same])]
    cases choice : CausalStreamExposure.firstRead OracleProgramMachine.step (past w).run with
    | none => simp only [firstReadPacketTest, choice, Option.elim_none, Set.ofPred_false, measure_empty, zero_le]
    | some k =>
      simp only [firstReadPacketTest, choice, Option.elim_some]
      exact (raw_conditional_replay replay w k choice test).le
  let recorded := fun a : Draw => {w : World | earlier (second w).run = some a}
  let active := fun packet : (Program A ⊕ A) × List Observation =>
    (CausalStreamExposure.firstRead OracleProgramMachine.step packet).isSome = true
  let mass := law {w | active (first w).run}
  have marginal (a : Draw) : law (recorded a) ≤ mass * Pr{let b ← $ᵗ Draw}[b = a] := by
    let rate := Pr{let b ← $ᵗ Draw}[b = a]
    let score := fun p => if active p then rate else 0
    have incl : recorded a ⊆ {w | firstReadPacketTest (fun _ _ b => b = a) (first w).run w} := by
      intro w hit
      obtain ⟨k, choice, eqn⟩ := selected w a hit
      simp [firstReadPacketTest, choice, eqn]
    apply (measure_mono incl).trans ((OracleFiberOuterBound.score_bound firstReplay _ score ?_).trans ?_)
    · intro w
      by_cases hit : active (first w).run
      · simpa only [score, hit, ite_true] using localRisk firstReplay w (· = a)
      · have absent : CausalStreamExposure.firstRead OracleProgramMachine.step (first w).run = none := by
          cases eqn : CausalStreamExposure.firstRead OracleProgramMachine.step (first w).run with
          | none => rfl
          | some k => exact False.elim (hit (by simp only [active, eqn, Option.isSome_some]))
        rw [NativeShakeProjection.conditional_event_congr firstReplay w _
          (fun v => firstReadPacketTest (fun _ _ b => b = a) (first w).run v) (by intro v same; rw [same])]
        simp only [firstReadPacketTest, absent, Option.elim_none, Set.ofPred_false, measure_empty, zero_le]
    · have ind : (fun w => score (first w).run) = {w | active (first w).run}.indicator (fun _ => rate) := by
        funext w
        by_cases h : active (first w).run <;> simp [Set.indicator, score, h]
      rw [ind, lintegral_indicator_const (OracleExecutionLaw.event_measurable firstReplay active), mul_comm]
  let bad := fun a : Draw => {w : World | firstReadPacketTest (fun _ _ => few a) (second w).run w}
  have each (a : Draw) : law (recorded a ∩ bad a) ≤ mass * Pr{let b ← $ᵗ Draw}[b = a] * Pr{let b ← $ᵗ Draw}[few a b] := by
    let rate := Pr{let b ← $ᵗ Draw}[few a b]
    let score := fun packet : (Program B ⊕ B) × List Observation => if earlier packet = some a then rate else 0
    apply (OracleFiberOuterBound.score_bound secondReplay _ score ?_).trans
    · have ind : (fun w => score (second w).run) = (recorded a).indicator (fun _ => rate) := by
        funext w
        by_cases h : earlier (second w).run = some a <;> simp [Set.indicator, recorded, score, h]
      rw [ind, lintegral_indicator_const (OracleExecutionLaw.event_measurable secondReplay (fun p => earlier p = some a)), mul_comm]
      exact mul_le_mul' (marginal a) le_rfl
    · intro w
      by_cases yes : earlier (second w).run = some a
      · simpa only [score, yes, ite_true] using
          (measure_mono (Set.inter_subset_right : recorded a ∩ bad a ⊆ bad a)).trans (localRisk secondReplay w (few a))
      · simp only [score, yes, ite_false]
        rw [ProbabilityTheory.cond_apply (ObservationReplay.fiber_measurable secondReplay w)]
        have empty : {v | (second v).run = (second w).run} ∩ (recorded a ∩ bad a) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro v ⟨same, hit, _⟩
          exact yes (same ▸ hit : earlier (second w).run = some a)
        simp [empty]
  have cover : {w | ∃ a, earlier (second w).run = some a ∧ firstReadPacketTest (fun _ _ => few a) (second w).run w} =
      ⋃ a, recorded a ∩ bad a := by ext w; simp [recorded, bad]
  change law {w | ∃ a, earlier (second w).run = some a ∧ firstReadPacketTest (fun _ _ => few a) (second w).run w} ≤ _
  rw [cover]
  apply (measure_iUnion_le _).trans ((tsum_le_tsum each).trans ?_)
  have ideal := BalancedTwoOpeningColumns.final_shared_draws_coverage
  rw [prEvent_bind_eq_tsum_prEvent] at ideal
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (by simpa only [prEvent_norm, few] using ideal)

theorem optional_two_read_overlap {A : Type} {first second : World → NativeTranscript.Execution (Program A ⊕ A)}
    (firstReplay : ObservationReplay.Replayable first) (secondReplay : ObservationReplay.Replayable second)
    (earlier : ((Program A ⊕ A) × List Observation) → Option Draw)
    (selected : ∀ w a, earlier (second w).run = some a → ∃ key,
      CausalStreamExposure.firstRead OracleProgramMachine.step (first w).run = some key ∧ a = nativeDraw key w) :
    law {w | ∃ a, earlier (second w).run = some a ∧ firstReadPacketTest (fun _ _ b =>
      (Finset.univ.image a ∩ Finset.univ.image b).card < 8) (second w).run w} ≤ (1 : ENNReal)/2^135 := by
  apply (optional_two_read_overlap_weighted firstReplay secondReplay earlier selected).trans
  simpa only [one_mul] using mul_le_mul' (prob_le_one : law _ ≤ 1) (le_rfl : (1 : ENNReal)/2^135 ≤ _)

theorem nativeDraw_low_byte (key : Input) (w : World) (i : Fin 128) :
    (nativeDraw key w i).val = (w (.inl (key, 8*i.val))).val % 32 := by
  let raw := fun j : Fin 8 => w (.inl (key, 8*i.val + j.val))
  simp only [nativeDraw, NativeIndexRequest.typedDraws, InputIndexedOracle.block,
    InputIndexedOracle.shake, Nat.zero_add, CanonicalByteMask.low]
  change CanonicalByteMask.decode raw % 32 = _
  rw [CanonicalByteMask.decode_eq_sum, Fin.sum_univ_succ]
  have divisible : 32 ∣ ∑ j : Fin 7, (raw j.succ).val * 256^j.succ.val := by
    apply Finset.dvd_sum
    intro j _
    rw [show j.succ.val = j.val + 1 from rfl, pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by decide : 32 ∣ (256 : ℕ)) _) _
  simp only [Fin.val_zero, pow_zero, Nat.mul_one]
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd divisible, Nat.add_zero, Nat.mod_mod]
  rfl

/-- An earlier first read is recoverable once the second history contains
the earlier observations and the low byte of each column draw. Either read may be absent. -/
theorem observed_two_read_overlap_weighted {A B : Type} {first : World → NativeTranscript.Execution (Program A ⊕ A)}
    {second : World → NativeTranscript.Execution (Program B ⊕ B)}
    (firstReplay : ObservationReplay.Replayable first) (secondReplay : ObservationReplay.Replayable second) :
    law {w | ∃ k, CausalStreamExposure.firstRead OracleProgramMachine.step (first w).run = some k ∧
      ObservationReplay.footprint (first w).run.2 ⊆ ObservationReplay.footprint (second w).run.2 ∧
      (∀ i : Fin 128, Sum.inl (k, 8*i.val) ∈ ObservationReplay.footprint (second w).run.2) ∧
      firstReadPacketTest (fun _ _ b => (Finset.univ.image (nativeDraw k w) ∩ Finset.univ.image b).card < 8)
        (second w).run w} ≤
      law {w | (CausalStreamExposure.firstRead OracleProgramMachine.step (first w).run).isSome} * ((1 : ENNReal)/2^135) := by
  classical
  let valid := fun (packet : (Program B ⊕ B) × List Observation) (a : Draw) =>
    ∃ v k, (second v).run = packet ∧ CausalStreamExposure.firstRead OracleProgramMachine.step (first v).run = some k ∧
      ObservationReplay.footprint (first v).run.2 ⊆ ObservationReplay.footprint packet.2 ∧
      (∀ i : Fin 128, Sum.inl (k, 8*i.val) ∈ ObservationReplay.footprint packet.2) ∧
      a = nativeDraw k v
  let earlier := fun packet => if h : ∃ a, valid packet a then some h.choose else none
  have recovered (w : World) (a : Draw) (hit : earlier (second w).run = some a) :
      ∃ k, CausalStreamExposure.firstRead OracleProgramMachine.step (first w).run = some k ∧ a = nativeDraw k w := by
    unfold earlier at hit
    split at hit
    next h =>
      cases hit
      obtain ⟨v, k, same, fresh, subset, bytes, eqn⟩ := h.choose_spec
      have coordinates : ∀ c ∈ ObservationReplay.footprint (second v).run.2, w c = v c := by
        have member : w ∈ {u | (second u).run = (second v).run} := same.symm
        rwa [ObservationReplay.fiber_eq_assignment secondReplay v] at member
      rw [← same] at subset bytes
      have prev := ObservationReplay.replay_of_same firstReplay v w (fun c hc => coordinates c (subset hc))
      refine ⟨k, prev ▸ fresh, eqn.trans ?_⟩
      funext i
      apply Fin.ext
      rw [nativeDraw_low_byte, nativeDraw_low_byte, coordinates _ (bytes i)]
    next => contradiction
  refine (measure_mono ?_).trans (optional_two_read_overlap_weighted firstReplay secondReplay earlier recovered)
  rintro w ⟨k, fresh, subset, bytes, bad⟩
  have h : ∃ a, valid (second w).run a := ⟨_, w, k, rfl, fresh, subset, bytes, rfl⟩
  have hit : earlier (second w).run = some h.choose := dite_eq_left h
  obtain ⟨key, choice, eqn⟩ := recovered w _ hit
  rw [fresh] at choice
  cases choice
  exact ⟨_, hit, eqn.symm ▸ bad⟩

theorem observed_two_read_overlap {A : Type} {first second : World → NativeTranscript.Execution (Program A ⊕ A)}
    (firstReplay : ObservationReplay.Replayable first) (secondReplay : ObservationReplay.Replayable second) :
    law {w | ∃ k, CausalStreamExposure.firstRead OracleProgramMachine.step (first w).run = some k ∧
      ObservationReplay.footprint (first w).run.2 ⊆ ObservationReplay.footprint (second w).run.2 ∧
      (∀ i : Fin 128, Sum.inl (k, 8*i.val) ∈ ObservationReplay.footprint (second w).run.2) ∧
      firstReadPacketTest (fun _ _ b => (Finset.univ.image (nativeDraw k w) ∩ Finset.univ.image b).card < 8)
        (second w).run w} ≤ (1 : ENNReal)/2^135 := by
  apply (observed_two_read_overlap_weighted firstReplay secondReplay).trans
  simpa only [one_mul] using mul_le_mul' (prob_le_one : law _ ≤ 1) (le_rfl : (1 : ENNReal)/2^135 ≤ _)

/-- Each fresh predecessor funds one replayable later inspection. Sum over
all predecessor positions, including runs with an unbounded observation count. -/
theorem observed_two_read_lifetime {A B : Type} (program : Program A)
    (later : ℕ → World → NativeTranscript.Execution (Program B ⊕ B))
    (replay : ∀ n, ObservationReplay.Replayable (later n)) :
    law {w | ∃ n k, CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix n program w).run = some k ∧
      ObservationReplay.footprint (runPrefix n program w).run.2 ⊆ ObservationReplay.footprint (later n w).run.2 ∧
      (∀ i : Fin 128, Sum.inl (k, 8*i.val) ∈ ObservationReplay.footprint (later n w).run.2) ∧
      firstReadPacketTest (fun _ _ b => (Finset.univ.image (nativeDraw k w) ∩ Finset.univ.image b).card < 8)
        (later n w).run w} ≤ ∫⁻ w, ((run program w).run.2.length : ENNReal) * ((1 : ENNReal)/2^135) ∂law := by
  classical
  let rate := (1 : ENNReal)/2^135
  let active := fun packet : (Program A ⊕ A) × List Observation =>
    (CausalStreamExposure.firstRead OracleProgramMachine.step packet).isSome = true
  let score := fun packet => if active packet then rate else 0
  rw [Set.ofPred_exists]
  apply (measure_iUnion_le _).trans
  have charge (n : ℕ) : law {w | active (runPrefix n program w).run} * rate =
      ∫⁻ w, score (runPrefix n program w).run ∂law := by
    have ind : (fun w => score (runPrefix n program w).run) =
        {w | active (runPrefix n program w).run}.indicator (fun _ => rate) := by
      funext w
      by_cases h : active (runPrefix n program w).run <;> simp [Set.indicator, score, h]
    rw [ind, lintegral_indicator_const (OracleExecutionLaw.event_measurable (OracleProgram.prefix_replay n program) active), mul_comm]
  apply (tsum_le_tsum (fun n => (observed_two_read_overlap_weighted
    (OracleProgram.prefix_replay n program) (replay n)).trans_eq (charge n))).trans
  rw [← lintegral_tsum (fun n => (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay n program) score).aemeasurable)]
  apply lintegral_mono
  intro w
  apply ProgramObservationClock.score_sum program w score
  · intro packet
    simp only [score]
    split
    · exact le_rfl
    · exact zero_le
  · intro packet absent
    simp [score, active, CausalStreamExposure.firstRead, absent]

def ObservedTableFamily {A F Row : Type} [Field F] {width : ℕ}
    (program : Program A) (points : Fin 32 ↪ F)
    (later : Fin 128 → ℕ → World → NativeTranscript.Execution (Program A ⊕ A))
    (w : World) : Prop :=
  ∃ j n k l,
      CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix n program w).run = some k ∧
      CausalStreamExposure.firstRead OracleProgramMachine.step (later j n w).run = some l ∧
      ObservationReplay.footprint (runPrefix n program w).run.2 ⊆ ObservationReplay.footprint (later j n w).run.2 ∧
      (∀ i : Fin 128, Sum.inl (k, 8*i.val) ∈ ObservationReplay.footprint (later j n w).run.2) ∧
      ∃ (raw : Fin 32 → Row → Fin width → F) (a b : Row → Fin 8 → Fin width → F),
        a ≠ b ∧ (∀ i row, let col := nativeDraw k w i
          BlockEncoder.encode points (a row) col = raw col row) ∧
        ∀ i row, let col := nativeDraw l w i
          BlockEncoder.encode points (b row) col = raw col row

/-- With at most 128 replayable successor inspections per predecessor, the
table-disagreement event costs at least 2^128 observations per unit of probability. -/
theorem observed_table_family_work {A F Row : Type} [Field F] {width : ℕ}
    (program : Program A) (points : Fin 32 ↪ F)
    (later : Fin 128 → ℕ → World → NativeTranscript.Execution (Program A ⊕ A))
    (replay : ∀ j n, ObservationReplay.Replayable (later j n)) :
    (2 : ENNReal)^128 * law {w | ObservedTableFamily (Row := Row) (width := width) program points later w} ≤
      ∫⁻ w, ((run program w).run.2.length : ENNReal) ∂law := by
  unfold ObservedTableFamily
  rw [Set.ofPred_exists]
  apply (mul_le_mul' le_rfl (measure_iUnion_le _)).trans
  have cover (j : Fin 128) := observed_two_read_lifetime program (later j) (replay j)
  apply (mul_le_mul' le_rfl (tsum_le_tsum (fun j => (measure_mono ?_).trans (cover j)))).trans
  · rw [tsum_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [lintegral_mul_const _ (OracleExecutionLaw.score_measurable (OracleProgram.run_replay program)
      (fun p => (p.2.length : ENNReal)))]
    let cost := ∫⁻ w, ((run program w).run.2.length : ENNReal) ∂law
    change 2^128 * (128 * (cost * (1/2^135))) ≤ cost
    rw [show (2 : ENNReal)^128 * (128 * (cost * (1/2^135))) =
      cost * ((2^128 * 128) * (1/2^135)) by ac_rfl]
    rw [show (2 : ENNReal)^128 * 128 = 2^135 by norm_num, one_div,
      ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]
  · rintro w ⟨n, k, l, first, second, history, bytes, raw, a, b, different, fitA, fitB⟩
    refine ⟨n, k, first, history, bytes, ?_⟩
    simp only [firstReadPacketTest, second, Option.elim_some]
    by_contra! enough
    exact different (FinalSourceNoNearbyPair.common_coefficients points raw a b _ _ fitA fitB enough)

/-- The closed byte interpreter pays the observation charge out of its work counter. -/
theorem observed_table_family_interpreter_work {F Row : Type} [Field F] {width : ℕ}
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input) (tape : PrivateCoinReplay.Tape)
    (fuel : ℕ) (state : PrivateCoinByteMachine.State) (points : Fin 32 ↪ F)
    (later : Fin 128 → ℕ → World → NativeTranscript.Execution
      (Program PrivateCoinByteMachine.State ⊕ PrivateCoinByteMachine.State))
    (replay : ∀ j n, ObservationReplay.Replayable (later j n)) :
    let program := PrivateCoinByteMachine.take code publicData tape fuel state
    (2 : ENNReal)^128 * law {w | ObservedTableFamily (Row := Row) (width := width) program points later w} ≤
      ∫⁻ w, ((run program w).run.1.work : ENNReal) ∂law := by
  intro program
  apply (observed_table_family_work program points later replay).trans
  apply lintegral_mono
  intro w
  exact Nat.cast_le.mpr (PrivateCoinByteLogWork.log_le_work code publicData tape fuel state w)

/-- A measurable verifier event covered by the table-disagreement family
on each private tape is bounded by the interpreter's expected lifetime work. -/
theorem observed_table_family_expected_work {F Row : Type} [Field F] {width : ℕ}
    (coins : Measure PrivateCoinReplay.Tape) (code : List PrivateCoinByteMachine.Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (points : Fin 32 ↪ F)
    (bad : Set (PrivateCoinReplay.Tape × World)) (measurable : MeasurableSet bad)
    (covered : ∀ tape, ∃ fuel later, (∀ j n, ObservationReplay.Replayable (later j n)) ∧
      ∀ w, (tape, w) ∈ bad → ObservedTableFamily (Row := Row) (width := width)
        (PrivateCoinByteMachine.take code publicData tape fuel (PrivateCoinByteMachine.initialise code privateData))
        points later w) :
    (2 : ENNReal)^128 * (coins.prod law) bad ≤ PrivateCoinByteWork.expectedWork coins code publicData privateData := by
  rw [Measure.prod_apply measurable, ← lintegral_const_mul' ((2 : ENNReal)^128) _ (by simp),
    PrivateCoinByteWork.expectedWork_prod]
  apply lintegral_mono
  intro tape
  obtain ⟨fuel, later, replay, included⟩ := covered tape
  apply (mul_le_mul' le_rfl (measure_mono (t := {w | ObservedTableFamily (Row := Row) (width := width)
    (PrivateCoinByteMachine.take code publicData tape fuel (PrivateCoinByteMachine.initialise code privateData))
    points later w}) (fun w hit => included w hit))).trans
  apply (observed_table_family_interpreter_work code publicData tape fuel _ points later replay).trans
  apply lintegral_mono
  intro w
  exact le_iSup (fun n => PrivateCoinByteWork.prefixWork code publicData privateData n (tape, w)) fuel

theorem observed_table_disagreement_at_positions {A F Row : Type} [Field F] {width : ℕ}
    (program : Program A) (first second : ℕ) (ordered : first ≤ second) (points : Fin 32 ↪ F) :
    law {w | ∃ k l, CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix first program w).run = some k ∧
      CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix second program w).run = some l ∧
      (∀ i : Fin 128, Sum.inl (k, 8*i.val) ∈ ObservationReplay.footprint (runPrefix second program w).run.2) ∧
      ∃ (raw : Fin 32 → Row → Fin width → F) (a b : Row → Fin 8 → Fin width → F),
        a ≠ b ∧ (∀ i row, let col := nativeDraw k w i
          BlockEncoder.encode points (a row) col = raw col row) ∧
        ∀ i row, let col := nativeDraw l w i
          BlockEncoder.encode points (b row) col = raw col row} ≤ (1 : ENNReal)/2^135 := by
  refine (measure_mono ?_).trans (observed_two_read_overlap
    (OracleProgram.prefix_replay first program) (OracleProgram.prefix_replay second program))
  rintro w ⟨k, l, left, right, bytes, raw, a, b, different, firstFit, secondFit⟩
  have logPrefix : (runPrefix first program w).run.2.IsPrefix (runPrefix second program w).run.2 := by
    rw [show second = first + (second - first) by omega]
    simp only [← OracleProgramMachine.take_run, OracleMachine.take_resume OracleProgramMachine.step,
      OracleProgram.run_bind, ObservationReplay.run_bind]
    exact List.prefix_append _ _
  refine ⟨k, left, ?_, bytes, ?_⟩
  · intro c hc
    obtain ⟨entry, member, part⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_biUnion.mpr ⟨entry, List.mem_toFinset.mpr
      (logPrefix.sublist.subset (List.mem_toFinset.mp member)), part⟩
  · simp only [firstReadPacketTest, right, Option.elim_some]
    by_contra! enough
    exact different (FinalSourceNoNearbyPair.common_coefficients points raw a b _ _ firstFit secondFit enough)

/-- The predecessor stream may itself be selected adaptively at a first read.
The later packet recovers its draw, and may use it to select the second stream. -/
theorem adaptive_overlap_two_first_reads {A : Type} {first second : World → NativeTranscript.Execution (Program A ⊕ A)}
    (firstReplay : ObservationReplay.Replayable first) (secondReplay : ObservationReplay.Replayable second)
    (earlier : ((Program A ⊕ A) × List Observation) → Draw)
    (selected : ∀ w, ∃ key, CausalStreamExposure.firstRead OracleProgramMachine.step
      (first w).run = some key ∧
      earlier (second w).run = nativeDraw key w) :
    law {world | firstReadPacketTest (fun packet _ later =>
      (Finset.univ.image (earlier packet) ∩ Finset.univ.image later).card < 8)
      (second world).run world} ≤ (1 : ENNReal)/2^135 := by
  have bound := optional_two_read_overlap firstReplay secondReplay (fun packet => some (earlier packet))
    (fun w a eqn => by cases eqn; exact selected w)
  refine (measure_mono ?_).trans bound
  intro w hit
  exact ⟨_, rfl, hit⟩

/-- If both openings fit the same authenticated word, a disagreeing pair of
recovered coefficient tables forces the adaptive overlap event. -/
theorem adaptive_two_read_table_disagreement {A F Row : Type} [Field F] {width : ℕ}
    {first second : World → NativeTranscript.Execution (Program A ⊕ A)}
    (firstReplay : ObservationReplay.Replayable first) (secondReplay : ObservationReplay.Replayable second)
    (earlier : ((Program A ⊕ A) × List Observation) → Draw)
    (selected : ∀ w, ∃ key, CausalStreamExposure.firstRead OracleProgramMachine.step (first w).run =
      some key ∧ earlier (second w).run = nativeDraw key w) (points : Fin 32 ↪ F) :
    law {world | ∃ key, CausalStreamExposure.firstRead OracleProgramMachine.step (second world).run = some key ∧
      ∃ (raw : Fin 32 → Row → Fin width → F) (a b : Row → Fin 8 → Fin width → F),
        a ≠ b ∧ (∀ i row, let col := earlier (second world).run i
          BlockEncoder.encode points (a row) col = raw col row) ∧
        ∀ i row, let col := nativeDraw key world i
          BlockEncoder.encode points (b row) col = raw col row} ≤ (1 : ENNReal)/2^135 := by
  refine (measure_mono ?_).trans (adaptive_overlap_two_first_reads firstReplay secondReplay earlier selected)
  rintro world ⟨key, chosen, raw, a, b, ne, left, right⟩
  simp only [Set.mem_ofPred_eq, firstReadPacketTest, chosen, Option.elim_some]
  by_contra! enough
  exact ne (FinalSourceNoNearbyPair.common_coefficients points raw a b _ _ left right enough)

def firstReadTest {A : Type} (test : Draw → Prop) (packet : (Program A ⊕ A) × List Observation) (world : World) :
    Prop :=
  firstReadPacketTest (fun _ _ => test) packet world

theorem first_read_test_lifetime {A : Type} (program : Program A)
    (test : Draw → Prop) (rate : ENNReal) (bound : Pr{let draw ← $ᵗ Draw}[test draw] ≤ rate) :
    law {world | ∃ position, firstReadTest test (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * rate ∂law :=
  first_read_packet_test_lifetime program (fun _ _ => test) rate (fun _ _ => bound)

/-- Fewer than the eight distinct columns needed by the reconstruction step. -/
theorem final_support_at_most_seven :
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

/-- Even a request selected after the complete run cannot support distinct
interpolants on the same authenticated word unless its one draw visits at
most seven columns. Reusing its bytes requires only one first-read charge. -/
theorem reused_request_table_disagreement {A F Row : Type} [Field F] {width : ℕ}
    (program : Program A) (points : Fin 32 ↪ F) :
    law {world | ∃ key, CausalStreamExposure.seen (run program world).run.2 key = true ∧
      ∃ (raw : Fin 32 → Row → Fin width → F) (a b : Row → Fin 8 → Fin width → F),
        a ≠ b ∧ (∀ i row, BlockEncoder.encode points (a row) (nativeDraw key world i) =
          raw (nativeDraw key world i) row) ∧
        ∀ i row, BlockEncoder.encode points (b row) (nativeDraw key world i) =
          raw (nativeDraw key world i) row} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^258) ∂law := by
  refine (measure_mono ?_).trans (support_at_most_seven_lifetime program)
  rintro world ⟨key, seen, raw, a, b, different, firstFit, secondFit⟩
  obtain ⟨position, _, selected, _⟩ := ProgramStreamReadCoverage.coverage program world key seen
  refine ⟨position, ?_⟩
  simp only [firstReadTest, firstReadPacketTest, selected, Option.elim_some]
  by_contra! large
  apply different
  apply FinalSourceNoNearbyPair.common_coefficients points raw a b
    (nativeDraw key world) (nativeDraw key world) firstFit secondFit
  rw [Finset.inter_self]
  omega

/-- For a quoted predecessor covering at least 25 positions, even tables
chosen after both reads must coincide on the recovered word, up to the
original first-read overlap charge. -/
theorem quoted_request_table_disagreement {A F Row : Type} [Field F] {width : ℕ}
    (program : Program A) (ancestor : Input → Option Input) (points : Fin 32 ↪ F) :
    law {world | ∃ position key first,
      select ancestor (runPrefix position program world).run = some (key, first) ∧
      ∃ (raw : Fin 32 → Row → Fin width → F) (a b : Row → Fin 8 → Fin width → F),
        a ≠ b ∧ (∀ i row, BlockEncoder.encode points (a row) (first i) = raw (first i) row) ∧
        ∀ i row, BlockEncoder.encode points (b row) (nativeDraw key world i) =
          raw (nativeDraw key world i) row} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^133) ∂law := by
  refine (measure_mono ?_).trans (lifetime program ancestor)
  rintro world ⟨position, key, first, chosen, raw, a, b, different, firstFit, secondFit⟩
  refine ⟨position, ?_⟩
  simp only [event, chosen, Option.elim_some]
  by_contra! enough
  exact different (FinalSourceNoNearbyPair.common_coefficients points raw a b first
    (nativeDraw key world) firstFit secondFit enough)

theorem thin_support_lifetime {A : Type} (program : Program A) :
    law {world | ∃ position, firstReadTest (fun draw => (Finset.univ.image draw).card ≤ 13)
      (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^137) ∂law :=
  first_read_test_lifetime program _ _ BalancedTwoOpeningColumns.final_support_at_most_thirteen

end
end FormalProof4FHE.HasteBoots.NativeFinalColumnOverlapLifetime
