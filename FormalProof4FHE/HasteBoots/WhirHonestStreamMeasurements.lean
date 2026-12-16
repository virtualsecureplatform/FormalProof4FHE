module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamJoint
public import FormalProof4FHE.HasteBoots.WhirHonestStreamFilter
import all FormalProof4FHE.HasteBoots.WhirHonestStreamInfluence

@[expose] public section
/-! Identify accepting logs where the GKR witness exists but no witness meets both measurements. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamMeasurements
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestAdaptivePlan (value result)
open WhirHonestSelectedVerifier (audit check)
open WhirHonestStreamDesign (Request)
open WhirLifetimeSearch (path)
open WhirSharedMachine (shared)
open WhirLookupRegistration (monitor monitored)
open WhirHonestWideSelection (installed selector)
open WhirStatement (verifier holds)
open WhirHonestStreamFoundation (foundation failure)
open WhirHonestStreamIntegrity (loss)
open WhirHonestStreamRouting (program)
open WhirHonestStreamInfluence (Audit select choices leads reachable joint)
open WhirHonestStreamDensity (cost transfer)
open WhirLogSelection (Trace)
open WhirPreludeCases (tape)
open scoped Classical
noncomputable section

variable (p : Program Fixed)

private def inspect (f : Fixed) := monitor (verifier (compiled f)) fun _ v =>
  decide (∃ a t o, v = some (a,t,o) ∧ ¬ foundation (compiled f) a o)

private theorem tested (f : Fixed) (w : World) :
    value (inspect f) w = true ↔ w ∈ failure (compiled f) := by
  unfold inspect value
  rw [monitored]
  exact decide_eq_true_iff

private theorem hit (f : Fixed) (w : World) :
    (∃ g, value (check f) w = some g ∧ w ∈ failure (compiled g)) ↔
      w ∈ failure (compiled f) := by
  unfold check value
  rw [monitored]
  dsimp only
  cases eq : (run (verifier (compiled f)) (shared w)).run.1 with
  | none =>
    constructor
    · rintro ⟨_,h,_⟩
      cases h
    · rintro ⟨a,t,o,h,_⟩
      unfold value at h
      rw [eq] at h
      cases h
  | some v => simp

private theorem selected (w : World) :
    w ∈ loss (audit p) ↔ w ∈ failure (compiled (value p w)) := by
  simp only [loss,Set.mem_ofPred_eq,audit,result]
  exact hit _ _

private theorem samePath (w : World) :
    path (OracleProgram.bind p inspect) w = path (audit p) w := by
  unfold path audit
  rw [OracleProgram.run_bind,OracleProgram.run_bind,ObservationReplay.run_bind,
    ObservationReplay.run_bind]
  simp only [inspect,check,monitored]

private theorem stable (w v : World) (eq : path (audit p) w = path (audit p) v) :
    w ∈ loss (audit p) ↔ v ∈ loss (audit p) := by
  rw [← samePath,← samePath] at eq
  have e := congrArg (WhirLogSelection.chosen (OracleProgram.bind p inspect)) eq
  rw [WhirLifetimeSearch.value,WhirLifetimeSearch.value] at e
  change value (OracleProgram.bind p inspect) w = value (OracleProgram.bind p inspect) v at e
  rw [result,result] at e
  rw [selected,selected,← tested,← tested,e]

theorem determined (r : Request) (w v : World)
    (eq : path (WhirHonestStreamDesign.audit r) w = path (WhirHonestStreamDesign.audit r) v) :
    w ∈ loss (WhirHonestStreamDesign.audit r) ↔ v ∈ loss (WhirHonestStreamDesign.audit r) := by
  revert eq
  unfold WhirHonestStreamDesign.audit installed selector WhirHonestGateVerifier.guard
  split <;> split
  · exact stable _ w v
  · simp [loss,value,run]
  · exact stable _ w v
  · simp [loss,value,run]

def gap (q : Audit) := WhirHonestStreamVerdict.loss q \ loss q

theorem meaning (q : Audit) (w : World) : w ∈ gap q ↔
    ∃ f, value q w = some f ∧ ∃ a t o,
      value (verifier (compiled f)) w = some (a,t,o) ∧
      foundation (compiled f) a o ∧ ¬ holds (compiled f) a o := by
  constructor
  · rintro ⟨⟨f,ok,a,t,o,h,no⟩,safe⟩
    exact ⟨f,ok,a,t,o,h,Classical.byContradiction fun bad => safe ⟨f,ok,a,t,o,h,bad⟩,no⟩
  · rintro ⟨f,ok,a,t,o,h,valid,no⟩
    refine ⟨⟨f,ok,a,t,o,h,no⟩,?_⟩
    rintro ⟨g,hg,b,s,v,hv,bad⟩
    cases Option.some.inj (ok.symm.trans hg)
    cases Option.some.inj (h.symm.trans hv)
    exact bad valid

def flagged (q : Audit) (t : Trace) := tape t ∈ gap q

private theorem flag (r : Request) (w : World) :
    flagged (WhirHonestStreamDesign.audit r) (path (WhirHonestStreamDesign.audit r) w) ↔
      w ∈ gap (WhirHonestStreamDesign.audit r) := by
  have eq := congrArg Prod.snd (WhirAcceptTransfer.replay (WhirHonestStreamDesign.audit r) w)
  exact and_congr (WhirHonestStreamVerdict.determined r _ _ eq)
    (not_congr (determined r _ _ eq))

variable {X : Type} (pre : Program X) (route : X → Request) (k : ENNReal)

def penalty := cost pre route k flagged

theorem reduced : penalty pre route k ≤ WhirHonestStreamFilter.penalty pre route k := by
  refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun t _ => ?_
  rw [ite_eq_left (show True from trivial)]
  split
  · exact le_rfl
  · exact zero_le

theorem exactGap : law (gap (program pre route)) = penalty pre route 0 := by
  let μ := law.restrict (gap (program pre route))
  have cover : (⋃ q ∈ choices pre route, leads pre route q) = Set.univ :=
    Set.eq_univ_of_forall fun w => Set.mem_iUnion₂.mpr ⟨_,reachable pre route w,rfl⟩
  have partition : law (gap (program pre route)) =
      ∑ q ∈ choices pre route, μ (leads pre route q) := by
    rw [← measure_biUnion_finset,cover]
    · rw [Measure.restrict_apply_univ]
    · intro a _ b _ h
      exact Set.disjoint_left.mpr fun _ ha hb => h (Eq.trans (Eq.symm ha) hb)
    · exact fun q _ => WhirHonestStreamInfluence.measurable pre route q
  rw [partition]
  refine Finset.sum_congr rfl fun q hq => ?_
  have m := WhirHonestStreamInfluence.measurable pre route q
  have same : leads pre route q ∩ gap (program pre route) = gap q ∩ leads pre route q := by
    rw [Set.inter_comm (gap q)]
    ext w
    simp only [Set.mem_inter_iff]
    refine and_congr_right fun h => ?_
    have eq : value (program pre route) w = value q w := by
      rw [program,result]
      exact congrArg (fun x => value x w) (show select pre route w = q from h)
    simp only [meaning,eq]
  unfold μ
  rw [Measure.restrict_apply m,same,← Measure.restrict_apply' m]
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hq
  rw [WhirAuxFinish.sum_mass _ _ _ (flag _)
    (fun _ h => by obtain ⟨f,yes,_⟩ := h.1; exact Option.ne_none_iff_exists'.mpr ⟨f,yes⟩),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Measure.restrict_apply' m,Set.inter_comm,joint,zero_mul,tsub_zero]
  rfl

theorem measurements : law (gap (program pre route)) ≤ k * (1 / 2^78) + penalty pre route k := by
  refine (measure_mono ?_).trans (transfer pre route k flagged WhirHonestStreamVerdict.loss
    WhirHonestStreamVerdict.determined ?_ _ WhirHonestStreamVerdict.risk)
  · intro w h
    obtain ⟨f,ok,rest⟩ := (meaning _ w).mp h
    rw [program,result] at ok
    have h' := (meaning (select pre route w) w).mpr ⟨f,ok,rest⟩
    exact ⟨h'.1,(flag _ w).mpr h'⟩
  · rintro r w ⟨f,h,_⟩
    exact Option.ne_none_iff_exists'.mpr ⟨f,h⟩

theorem statement :
    law (WhirHonestStreamVerdict.loss (program pre route)) ≤
      WhirHonestStreamJoint.risk (WhirHonestViewScan.view pre) (fun s => s.image route) +
      (k * (1 / 2^78) + penalty pre route k) := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (WhirHonestStreamJoint.unrestricted pre route) (measurements pre route k)))
  intro w h
  by_cases bad : w ∈ loss (program pre route)
  · exact Or.inl bad
  · exact Or.inr ⟨h,bad⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamMeasurements
