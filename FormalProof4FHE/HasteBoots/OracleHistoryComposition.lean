module

public import FormalProof4FHE.HasteBoots.OracleHistoryCharge

@[expose] public section

/-! Exact averaging and refinement of complete oracle-history conditionals.
All attainable histories remain present, including zero-mass fibers under a
further restriction. No query cutoff or successful-completion floor is used. -/
namespace FormalProof4FHE.HasteBoots.OracleHistoryComposition

open MeasureTheory ProbabilityTheory
open InputIndexedOracle (World law)
open NativeTranscript (Execution Observation)
open OracleHistoryCharge (Histories fiber)

noncomputable section

/-- The actual complete histories partition any measure on the original world
sigma algebra, not only its initial product measure. -/
theorem measure_sum_fibers {A : Type} {past : World → Execution A}
    (replay : ObservationReplay.Replayable past) (measure : Measure World) :
    measure = Measure.sum (fun history : Histories past => measure.restrict (fiber past history)) := by
  let := OracleHistoryCharge.histories_countable replay
  have partition := Measure.restrict_iUnion (μ := measure) (OracleHistoryCharge.fibers_disjoint past)
    (OracleHistoryCharge.fiber_measurable replay)
  rw [OracleHistoryCharge.fibers_cover,Measure.restrict_univ] at partition
  exact partition

/-- Exact total probability over full finite histories. Finiteness is required
of the measure, not of the history space, computation or response type. -/
theorem average_event {A : Type} {past : World → Execution A}
    (replay : ObservationReplay.Replayable past) (measure : Measure World) [IsFiniteMeasure measure]
    (event : Set World) (measurable : MeasurableSet event) :
    measure event = ∫⁻ world,
      (measure[|{other | (past other).run = (past world).run}]) event ∂measure := by
  let := OracleHistoryCharge.histories_countable replay
  have integral (history : Histories past) :
      (∫⁻ world, (measure[|{other | (past other).run = (past world).run}]) event
        ∂measure.restrict (fiber past history)) =
      measure (fiber past history) * (measure[|fiber past history]) event := by
    calc _ = ∫⁻ _, (measure[|fiber past history]) event ∂measure.restrict (fiber past history) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem (OracleHistoryCharge.fiber_measurable replay history)] with world same
          change (past world).run = history.val at same
          rw [same]
          rfl
         _ = _ := by simp [mul_comm]
  calc measure event = ∑' history : Histories past, measure (fiber past history ∩ event) := by
          conv_lhs => rw [measure_sum_fibers replay measure]
          rw [Measure.sum_apply _ measurable]
          congr 1
          funext history
          rw [Measure.restrict_apply measurable,Set.inter_comm]
       _ = ∑' history : Histories past,
          ∫⁻ world, (measure[|{other | (past other).run = (past world).run}]) event
            ∂measure.restrict (fiber past history) := by
          congr 1
          funext history
          rw [integral,← cond_mul_eq_inter (OracleHistoryCharge.fiber_measurable replay history) event measure,
            mul_comm]
       _ = _ := by rw [← lintegral_sum_measure,← measure_sum_fibers replay measure]

/-- A packet-dependent charge bounds even an outer-measure event.
Countably many attainable measurable fibers suffice for this inequality. -/
theorem event_le_packetCharge {A : Type} {past : World → Execution A}
    (replay : ObservationReplay.Replayable past) (measure : Measure World) [IsFiniteMeasure measure]
    (event : Set World) (charge : A × List Observation → ENNReal)
    (bounded : ∀ world, (measure[|{other | (past other).run = (past world).run}]) event ≤
      charge (past world).run) :
    measure event ≤ ∫⁻ world, charge (past world).run ∂measure := by
  let := OracleHistoryCharge.histories_countable replay
  have cover : event = ⋃ history : Histories past, fiber past history ∩ event := by
    ext world
    constructor
    · intro member
      exact Set.mem_iUnion.mpr ⟨⟨(past world).run, ⟨world, rfl⟩⟩, rfl, member⟩
    · intro member
      obtain ⟨history, _, eventMember⟩ := Set.mem_iUnion.mp member
      exact eventMember
  have charged (history : Histories past) :
      measure (fiber past history ∩ event) ≤
      ∫⁻ world, charge (past world).run ∂measure.restrict (fiber past history) := by
    have measurable := OracleHistoryCharge.fiber_measurable replay history
    obtain ⟨world, realized⟩ := history.property
    have limit : (measure[|fiber past history]) event ≤ charge history.val := by
      simpa only [fiber, realized] using bounded world
    rw [← cond_mul_eq_inter measurable event measure]
    calc
      _ ≤ charge history.val * measure (fiber past history) := mul_le_mul' limit le_rfl
      _ = ∫⁻ world, charge history.val ∂measure.restrict (fiber past history) := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurable] with world same
        change (past world).run = history.val at same
        rw [same]
  calc
    _ ≤ ∑' history : Histories past, measure (fiber past history ∩ event) := by
      conv_lhs => rw [cover]
      exact measure_iUnion_le _
    _ ≤ ∑' history : Histories past,
        ∫⁻ world, charge (past world).run ∂measure.restrict (fiber past history) := ENNReal.tsum_le_tsum charged
    _ = _ := by rw [← lintegral_sum_measure, ← measure_sum_fibers replay measure]

/-- A later full history determines the earlier one. Conditioning on the
later history therefore composes exactly inside the earlier posterior. -/
theorem refinement_event {A B : Type} {past : World → Execution A} {later : World → Execution B}
    (pastReplay : ObservationReplay.Replayable past) (laterReplay : ObservationReplay.Replayable later)
    (earlier : B × List Observation → A × List Observation)
    (refines : ∀ world, earlier (later world).run = (past world).run)
    (world : World) (event : Set World) (measurable : MeasurableSet event) :
    (law[|{other | (past other).run = (past world).run}]) event =
      ∫⁻ current, (law[|{other | (later other).run = (later current).run}]) event
        ∂law[|{other | (past other).run = (past world).run}] := by
  rw [average_event laterReplay _ event measurable]
  apply lintegral_congr_ae
  filter_upwards [ae_cond_mem (μ := law) (ObservationReplay.fiber_measurable pastReplay world)] with current same
  have subset : {other | (later other).run = (later current).run} ⊆
      {other | (past other).run = (past world).run} := by
    intro other equal
    change (past other).run = (past world).run
    rw [← refines other,equal,refines current]
    exact same
  rw [cond_cond_eq_cond_inter (ObservationReplay.fiber_measurable pastReplay world)
    (ObservationReplay.fiber_measurable laterReplay current) law,Set.inter_eq_right.mpr subset]

/-- A success already recorded in the later history can be charged at the
conditional rate of a subsequent event on that history. -/
theorem recorded_inter_score {A B : Type} {past : World → Execution A} {later : World → Execution B}
    (pastReplay : ObservationReplay.Replayable past) (laterReplay : ObservationReplay.Replayable later)
    (earlier : B × List Observation → A × List Observation)
    (refines : ∀ world, earlier (later world).run = (past world).run)
    (world : World) (recorded : B × List Observation → Prop) (event : Set World)
    (measurable : MeasurableSet event) (risk : ENNReal)
    (localBound : ∀ current, recorded (later current).run →
      (law[|{other | (later other).run = (later current).run}]) event ≤ risk) :
    (law[|{other | (past other).run = (past world).run}])
        ({current | recorded (later current).run} ∩ event) ≤
      ∫⁻ current, {candidate | recorded (later candidate).run}.indicator (fun _ => risk) current
        ∂law[|{other | (past other).run = (past world).run}] := by
  classical
  let accepted := {current | recorded (later current).run}
  have recordedMeasurable : MeasurableSet accepted := OracleExecutionLaw.event_measurable laterReplay recorded
  rw [refinement_event pastReplay laterReplay earlier refines world _ (recordedMeasurable.inter measurable)]
  apply lintegral_mono
  intro current
  change (law[|{other | (later other).run = (later current).run}])
    {other | recorded (later other).run ∧ other ∈ event} ≤ accepted.indicator (fun _ => risk) current
  have equal : {other | (later other).run = (later current).run} ∩
      {other | recorded (later other).run ∧ other ∈ event} =
      {other | (later other).run = (later current).run} ∩
      {other | recorded (later current).run ∧ other ∈ event} := by
    ext other
    constructor
    · rintro ⟨same, yes, present⟩
      exact ⟨same, same ▸ yes, present⟩
    · rintro ⟨same, yes, present⟩
      exact ⟨same, same.symm ▸ yes, present⟩
  rw [cond_apply (ObservationReplay.fiber_measurable laterReplay current), equal,
    ← cond_apply (ObservationReplay.fiber_measurable laterReplay current)]
  by_cases yes : recorded (later current).run
  · simpa [yes, accepted] using localBound current yes
  · simp [yes, accepted]

theorem recorded_inter_le {A B : Type} {past : World → Execution A} {later : World → Execution B}
    (pastReplay : ObservationReplay.Replayable past) (laterReplay : ObservationReplay.Replayable later)
    (earlier : B × List Observation → A × List Observation)
    (refines : ∀ world, earlier (later world).run = (past world).run)
    (world : World) (recorded : B × List Observation → Prop) (event : Set World)
    (measurable : MeasurableSet event) (risk : ENNReal)
    (localBound : ∀ current, recorded (later current).run →
      (law[|{other | (later other).run = (later current).run}]) event ≤ risk) :
    (law[|{other | (past other).run = (past world).run}])
        ({current | recorded (later current).run} ∩ event) ≤
      risk * (law[|{other | (past other).run = (past world).run}]) {current | recorded (later current).run} := by
  classical
  have bound := recorded_inter_score pastReplay laterReplay earlier refines world recorded event measurable risk localBound
  rw [lintegral_indicator_const (OracleExecutionLaw.event_measurable laterReplay recorded)] at bound
  exact bound

/-- Conditional bounds at later selecting histories compose with a single
earlier event. The eligibility count may vary between executions. -/
theorem refinement_union_mul_le {A B : Type}
    {past : World → Execution A} {later : ℕ → World → Execution B}
    (pastReplay : ObservationReplay.Replayable past)
    (laterReplay : ∀ index, ObservationReplay.Replayable (later index))
    (earlier : ℕ → B × List Observation → A × List Observation)
    (refines : ∀ index world, earlier index (later index world).run = (past world).run)
    (world : World) (first : Set World) (firstMeasurable : MeasurableSet first)
    (eligible event : ℕ → Set World)
    (eligibleMeasurable : ∀ index, MeasurableSet (eligible index))
    (eventMeasurable : ∀ index, MeasurableSet (event index))
    (risk cap : ENNReal)
    (count : ∀ current, (∑' index, (eligible index).indicator (fun _ => (1 : ENNReal)) current) ≤ cap)
    (localBound : ∀ index current,
      (law[|{other | (later index other).run = (later index current).run}]) (event index) ≤
        risk * (law[|{other | (later index other).run = (later index current).run}]) (first ∩ eligible index)) :
    (law[|{other | (past other).run = (past world).run}]) (⋃ index, event index) ≤
      risk * cap * (law[|{other | (past other).run = (past world).run}]) first := by
  let posterior := law[|{other | (past other).run = (past world).run}]
  have each (index : ℕ) : posterior (event index) ≤ risk * posterior (first ∩ eligible index) := by
    let continuation := fun current =>
      (law[|{other | (later index other).run = (later index current).run}]) (first ∩ eligible index)
    have measured : Measurable continuation :=
      OracleExecutionLaw.score_measurable (laterReplay index) (fun packet =>
        (law[|{other | (later index other).run = packet}]) (first ∩ eligible index))
    change _ ≤ _
    rw [refinement_event pastReplay (laterReplay index) (earlier index) (refines index) world _
      (eventMeasurable index), refinement_event pastReplay (laterReplay index) (earlier index) (refines index) world _
      (firstMeasurable.inter (eligibleMeasurable index))]
    change _ ≤ risk * ∫⁻ current, continuation current ∂posterior
    rw [← lintegral_const_mul risk measured]
    exact lintegral_mono (localBound index)
  let indicator := fun index => (first ∩ eligible index).indicator (fun _ => (1 : ENNReal))
  have sum : (∑' index, posterior (first ∩ eligible index)) ≤ cap * posterior first := by
    calc
      _ = ∑' index, ∫⁻ current, indicator index current ∂posterior := by
        simp only [indicator, lintegral_indicator_const (firstMeasurable.inter (eligibleMeasurable _)), one_mul]
      _ = ∫⁻ current, ∑' index, indicator index current ∂posterior := by
        rw [lintegral_tsum]
        intro index
        exact (measurable_const.indicator (firstMeasurable.inter (eligibleMeasurable index))).aemeasurable
      _ ≤ ∫⁻ current, first.indicator (fun _ => cap) current ∂posterior := by
        apply lintegral_mono
        intro current
        by_cases yes : current ∈ first
        · rw [Set.indicator_of_mem yes]
          refine (ENNReal.tsum_le_tsum fun index => ?_).trans (count current)
          by_cases selected : current ∈ eligible index
          · have both : current ∈ first ∩ eligible index := ⟨yes, selected⟩
            simp only [indicator, Set.indicator_of_mem both, Set.indicator_of_mem selected, le_refl]
          · have absent : current ∉ first ∩ eligible index := fun present => selected present.2
            simp only [indicator, Set.indicator_of_notMem absent, zero_le]
        · have absent (index : ℕ) : current ∉ first ∩ eligible index := fun present => yes present.1
          simp only [indicator, Set.indicator_of_notMem (absent _), Set.indicator_of_notMem yes, tsum_zero, le_refl]
      _ = _ := lintegral_indicator_const firstMeasurable _
  calc
    _ ≤ ∑' index, posterior (event index) := measure_iUnion_le _
    _ ≤ ∑' index, risk * posterior (first ∩ eligible index) := ENNReal.tsum_le_tsum each
    _ = risk * ∑' index, posterior (first ∩ eligible index) := ENNReal.tsum_mul_left
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl sum


end
end FormalProof4FHE.HasteBoots.OracleHistoryComposition
