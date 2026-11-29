module
public import FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle
@[expose] public section

/-! Construction receipts without the separate calibrated security admission.
The original descriptor, constructor runs and allocated objects are retained.
In particular, no query quota is enlarged by this interface. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRoleConstruction
open ClassicalGoldDescriptor (Specification Plans prepare invocations)
open NativeGoldParameterStore (Entry GoodEntry Reachable)
open ConstructedGoldObjectSetup (Job allocate)
open ConstructedGoldConstructorSetup (jobs job)
open ConstructedGoldAllocationOrder (entryJob)
open ClassicalGoldRoleBundle (Stage roleIndex)
noncomputable section

/-- Successful allocation preserves constructor reachability independently of
the security classifier. This also permits warm stores and repeated jobs. -/
theorem allocation_reachable (before : List Entry) (prior : Reachable before)
    (requests : List Job)
    (constructed : ∀ request ∈ requests,
      NativeGoldBlockCodeProgram.Reachable request.request request.config)
    (after : List Entry) (executed : allocate before requests = some (.ok after)) :
    Reachable after := by
  induction requests generalizing before with
  | nil => cases executed; exact prior
  | cons request rest ih =>
    simp only [allocate] at executed
    cases allocated : NativeGoldParameterStore.allocate before request.request request.header request.config with
    | none => simp only [allocated] at executed; cases executed
    | some result =>
      cases result with
      | error error => simp only [allocated] at executed; cases executed
      | ok next =>
        simp only [allocated] at executed
        exact ih next.entries (.allocate before request.request request.header request.config next prior
          (constructed request (by simp)) allocated)
          (fun later member => constructed later (List.mem_cons_of_mem _ member)) executed

structure Bundle where
  specification : Specification
  plans : Plans
  prepared : prepare specification = .ok plans
  steps : Fin 4 → ℕ
  entries : List Entry
  allocated : allocate [] (jobs (invocations plans steps)) = some (.ok entries)

def jobAt (bundle : Bundle) (index : Fin 4) : Job :=
  job ⟨(bundle.plans.at index).request,(bundle.plans.at index).header,bundle.steps index⟩

theorem jobs_lookup (bundle : Bundle) (index : Fin 4) :
    (jobs (invocations bundle.plans bundle.steps))[index.val]? = some (jobAt bundle index) := by
  fin_cases index <;> rfl

theorem allocated_slot (bundle : Bundle) (index : Fin 4) :
    ∃ entry, bundle.entries[index.val]? = some entry ∧ entryJob entry = jobAt bundle index :=
  ConstructedGoldAllocationOrder.initial_lookup _ bundle.entries bundle.allocated index.val _ (jobs_lookup bundle index)

theorem entries_length (bundle : Bundle) : bundle.entries.length = 4 := by
  have size := ConstructedGoldObjectSetup.allocation_length [] _ bundle.entries bundle.allocated
  simpa only [List.length_nil, zero_add, jobs, invocations, List.length_map, List.length_cons] using size

def entry (bundle : Bundle) (index : Fin 4) : Entry :=
  bundle.entries.get ⟨index.val, by rw [entries_length]; exact index.isLt⟩

theorem entry_spec (bundle : Bundle) (index : Fin 4) :
    bundle.entries[index.val]? = some (entry bundle index) ∧ entryJob (entry bundle index) = jobAt bundle index := by
  have actual : bundle.entries[index.val]? = some (entry bundle index) :=
    List.getElem?_eq_getElem (by rw [entries_length]; exact index.isLt)
  obtain ⟨stored, found, source⟩ := allocated_slot bundle index
  have same : stored = entry bundle index := Option.some.inj (found.symm.trans actual)
  rw [same] at source
  exact ⟨actual,source⟩

theorem entry_request (bundle : Bundle) (index : Fin 4) :
    (entry bundle index).request = (bundle.plans.at index).request :=
  congrArg Job.request (entry_spec bundle index).2

theorem entry_header (bundle : Bundle) (index : Fin 4) :
    (entry bundle index).header = (bundle.plans.at index).header :=
  congrArg Job.header (entry_spec bundle index).2

theorem reachable (bundle : Bundle) : Reachable bundle.entries :=
  allocation_reachable [] .empty _ (ConstructedGoldConstructorSetup.jobs_reachable _)
    bundle.entries bundle.allocated

theorem entry_good (bundle : Bundle) (index : Fin 4) : GoodEntry (entry bundle index) :=
  NativeGoldParameterStore.reachable_good bundle.entries (reachable bundle) _
    (List.mem_of_getElem? (entry_spec bundle index).1)

theorem header_fields (bundle : Bundle) (index : Fin 4) :
    (entry bundle index).initialized.parameters.numVariables = (bundle.plans.at index).header.numVariables ∧
    (entry bundle index).initialized.parameters.width = (bundle.plans.at index).header.width ∧
    (entry bundle index).initialized.parameters.leftVariables = (bundle.plans.at index).header.leftVariables ∧
    (entry bundle index).initialized.parameters.queries = (bundle.plans.at index).header.queries := by
  obtain ⟨result, _, encoded⟩ := NativeGoldParameterInitialization.finish_origin _ _ _ (entry_good bundle index).2
  have retained := NativeGoldEncodedParameters.header_fields _ result.code _ encoded
  rwa [entry_header] at retained

theorem entry_descriptor (bundle : Bundle) (index : Fin 4) :
    (entry bundle index).initialized.parameters.numVariables = (bundle.specification.roles index).numVariables ∧
    (entry bundle index).initialized.parameters.width = (bundle.specification.roles index).width ∧
    (entry bundle index).initialized.parameters.queries = (bundle.specification.roles index).queries := by
  have retained := header_fields bundle index
  have projected := ClassicalGoldDescriptor.project_fields bundle.specification index (bundle.plans.at index)
    (ClassicalGoldDescriptor.prepare_at bundle.specification bundle.plans bundle.prepared index)
  exact ⟨retained.1.trans projected.1, retained.2.1.trans projected.2.1, retained.2.2.2.trans projected.2.2.1⟩

def parameters (bundle : Bundle) (stage : Stage) :=
  (entry bundle (roleIndex stage)).initialized.parameters

theorem queries_exact (bundle : Bundle) (stage : Stage) :
    (parameters bundle stage).queries = (bundle.specification.roles (roleIndex stage)).queries :=
  (entry_descriptor bundle _).2.2

/-- A native 128-query descriptor retains that quota at every borrowed stage. -/
theorem queries_128 (bundle : Bundle)
    (quota : ∀ index, (bundle.specification.roles index).queries.val = 128) (stage : Stage) :
    (parameters bundle stage).queries.val = 128 := by
  rw [queries_exact]
  exact quota _

/-- This only rejects the existing conservative classifier. It does not prove
an attack or rule out a sharper soundness argument for the native quota. -/
theorem below_calibration (bundle : Bundle) (index : Fin 4)
    (quota : (bundle.specification.roles index).queries.val < 544) :
    ClassicalGoldDescriptor.admitted bundle.specification = false := by
  cases accepted : ClassicalGoldDescriptor.admitted bundle.specification with
  | false => rfl
  | true =>
    have lower := (ClassicalGoldDescriptor.descriptor_geometry bundle.specification bundle.plans
      bundle.prepared accepted index).2.2.1
    omega

/-- Even identical code geometry cannot identify a native 128-query object
with one of the currently admitted objects: their full parameters differ. -/
theorem native128_ne_calibrated (bundle : Bundle) (stage : Stage)
    (quota : (parameters bundle stage).queries.val = 128)
    (calibrated : ClassicalGoldRoleBundle.Bundle) (calibratedStage : Stage) :
    parameters bundle stage ≠ ClassicalGoldRoleBundle.parameters calibrated calibratedStage := by
  intro same
  have queries := congrArg (fun value : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored =>
    value.queries.val) same
  have lower := (ClassicalGoldRoleBundle.stage_geometry calibrated calibratedStage).2.2.2
  omega

/-- Forget security admission while retaining the full allocation receipt. -/
def ofCalibrated (bundle : ClassicalGoldRoleBundle.Bundle) : Bundle :=
  ⟨bundle.specification,bundle.plans,bundle.prepared,bundle.steps,bundle.entries,bundle.allocated⟩

theorem calibrated_entry (bundle : ClassicalGoldRoleBundle.Bundle) (index : Fin 4) :
    entry (ofCalibrated bundle) index = ClassicalGoldRoleBundle.entry bundle index := rfl

theorem calibrated_parameters (bundle : ClassicalGoldRoleBundle.Bundle) (stage : Stage) :
    parameters (ofCalibrated bundle) stage = ClassicalGoldRoleBundle.parameters bundle stage := rfl

end
end FormalProof4FHE.HasteBoots.NativeGoldRoleConstruction
