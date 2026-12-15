module
public import FormalProof4FHE.HasteBoots.WhirLifetimeSearch
public import FormalProof4FHE.HasteBoots.WhirCompactSelection

@[expose] public section
/-! Exact adaptive selection risk from replays on a common background tape.
Fix only one candidate log's coordinates. Charge the log on this tape
only if selection on the modified tape still nominates it. -/
namespace FormalProof4FHE.HasteBoots.WhirForcedSelection
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Trace Case record chosen fixed seen)
open WhirLifetimeSearch (path member on_path value)
open WhirAdaptiveSearch (reachable charged residualTest residual_hit success)
open WhirSelectionBias (force force_measurable)
open WhirAuxFinish (cell)
open WhirPreludeCases (logs)
open WhirSharedMachine (shared)
open OracleProgram (Program run)
open scoped Classical
noncomputable section

variable {A : Type} (p : Program A) (targets : A → Finset Trace)

def selected (r : Trace) : Set World :=
  {w | r ∈ targets (run p (shared w)).run.1}

def paths (r : Trace) :=
  (logs (record p)).filter fun l => r ∈ targets (chosen p l)

theorem cover (r : Trace) :
    selected p targets r = ⋃ l ∈ paths p targets r, cell l := by
  ext w
  constructor
  · intro h
    have m := member p w
    exact Set.mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨m,by rw [value]; exact h⟩,
      (on_path p _ m w).mpr rfl⟩
  · intro h
    obtain ⟨l,hl,hw⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨m,ok⟩ := Finset.mem_filter.mp hl
    rw [← fixed p _ m w hw] at ok
    exact ok

theorem measurable (r : Trace) : MeasurableSet (selected p targets r) := by
  rw [cover]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => assignment_measurable _ _

theorem mass (r : Trace) (μ : Measure World) :
    μ (selected p targets r) = ∑ l ∈ paths p targets r, μ (cell l) := by
  have dis : Set.PairwiseDisjoint ↑(paths p targets r) cell := by
    intro l hl j hj ne
    refine Set.disjoint_left.mpr fun w a b => ne ?_
    exact ((on_path p _ (Finset.mem_filter.mp hl).1 w).mp a).symm.trans
      ((on_path p _ (Finset.mem_filter.mp hj).1 w).mp b)
  rw [cover,measure_biUnion_finset dis (fun _ _ => assignment_measurable _ _)]

theorem condition (r : Trace) :
    law (selected p targets r ∩ cell r) =
      law (force r ⁻¹' selected p targets r) * law (cell r) := by
  have a := mass p targets r (law.restrict (cell r))
  rw [Measure.restrict_apply' (show MeasurableSet (cell r) from assignment_measurable _ _)] at a
  have b := mass p targets r (law.map (force r))
  rw [Measure.map_apply (force_measurable r) (measurable p targets r)] at b
  rw [a,b,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  have meas : MeasurableSet (cell l) := assignment_measurable _ _
  rw [Measure.restrict_apply meas,Measure.map_apply (force_measurable r) meas,WhirSelectionBias.pair]

private theorem reach {K : Type} (ts : A → Finset K) (w : World) {k : K}
    (m : k ∈ ts (run p (shared w)).run.1) : k ∈ reachable p ts :=
  Finset.mem_biUnion.mpr ⟨_,member p w,by rw [value]; exact m⟩

def live (w : World) :=
  (reachable p targets).filter fun r => force r w ∈ selected p targets r

theorem live_iff (w : World) (r : Trace) :
    r ∈ live p targets w ↔ r ∈ targets (run p (shared (force r w))).run.1 := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  exact reach p targets _ h

/-- This removes touched alternatives that the replay cannot select. -/
theorem subset (w : World) :
    live p targets w ⊆ charged p targets residualTest (path p w) := by
  intro r h
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,?_⟩
  by_cases dis : Disjoint (seen (path p w)) (seen r)
  · left
    have hw := (on_path p _ (member p w) w).mpr rfl
    have same : force r w ∈ cell (path p w) := fun i hi =>
      (show force r w i = w i from ite_eq_right (Finset.disjoint_left.mp dis hi)).trans (hw i hi)
    rw [← fixed p _ (member p w) _ same]
    exact (live_iff p targets w r).mp h
  · exact .inr dis

def cost (w : World) := ∑ r ∈ live p targets w, law (cell r)

theorem expand :
    cost p targets = fun w => ∑ r ∈ reachable p targets,
      (force r ⁻¹' selected p targets r).indicator (fun _ => law (cell r)) w := by
  funext w
  simp only [cost,live,Finset.sum_filter,Set.indicator,Set.mem_preimage]

theorem cost_measurable : Measurable (cost p targets) := by
  rw [expand]
  exact Finset.measurable_fun_sum _ fun r _ => measurable_const.indicator
    ((measurable p targets r).preimage (force_measurable r))

theorem expectation :
    (∫⁻ w, cost p targets w ∂law) =
      ∑ r ∈ reachable p targets, law (selected p targets r ∩ cell r) := by
  rw [expand,lintegral_finsetSum (f := fun r => (force r ⁻¹' selected p targets r).indicator
    (fun _ => law (cell r))) _ (fun r _ => measurable_const.indicator
      ((measurable p targets r).preimage (force_measurable r)))]
  apply Finset.sum_congr rfl
  intro r _
  rw [lintegral_indicator_const ((measurable p targets r).preimage (force_measurable r)),
    condition,mul_comm]

def Unique := ∀ a, Set.PairwiseDisjoint ↑(targets a) cell

theorem exact_mass (unique : Unique targets) :
    law (success p targets residualTest) = ∫⁻ w, cost p targets w ∂law := by
  have eq : success p targets residualTest =
      ⋃ r ∈ reachable p targets, selected p targets r ∩ cell r := by
    ext w
    simp only [success,Set.mem_ofPred_eq,residual_hit]
    constructor
    · rintro ⟨r,m,hit⟩
      exact Set.mem_iUnion₂.mpr ⟨r,reach p targets w m,m,hit⟩
    · intro h
      obtain ⟨r,_,m,hit⟩ := Set.mem_iUnion₂.mp h
      exact ⟨r,m,hit⟩
  have dis : Set.PairwiseDisjoint ↑(reachable p targets)
      (fun r => selected p targets r ∩ cell r) := by
    intro r _ t _ ne
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨m,hit⟩ ⟨n,yes⟩
    exact Set.disjoint_left.mp (unique (run p (shared w)).run.1 m n ne) hit yes
  rw [expectation,eq,measure_biUnion_finset dis (fun r _ =>
    (measurable p targets r).inter (assignment_measurable _ _))]

theorem residual_unique : Unique Case.residual := by
  intro c r hr t ht ne
  exact Set.disjoint_left.mpr fun w a b =>
    ne ((c.trace_eq r hr w a).symm.trans (c.trace_eq t ht w b))

end
end FormalProof4FHE.HasteBoots.WhirForcedSelection
