module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource
public import FormalProof4FHE.HasteBoots.AllocatedLookupContext
public import FormalProof4FHE.HasteBoots.AllocatedSourceClaimFraming
public import FormalProof4FHE.HasteBoots.AllocatedLookupExecution
@[expose] public section

/-! Assemble the native lookup caller from the retained Gold role objects.
Every original root, alias, unused slot, runtime table and proof is preserved;
parameter collection and helper borrowing are actual assembly conclusions. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext
open ClassicalGoldRoleBundle (Bundle Stage roleIndex entry parameters)
open ConstructedGoldNativeScalarSource (Original)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeGoldParameterStore (Reference)
open NativeGoldHelperVerification (Context)
noncomputable section

def helperStage (stage : Stage) : Stage := if roleIndex stage = 0 then .helper else .finalHelper

def references (stage : Stage) (roots : Vector Digest) : Vector Reference :=
  ⟨roots.val.map (fun root => ⟨(roleIndex stage).val,root⟩),by simpa only [List.length_map] using roots.property⟩

def registry (bundle : Bundle) (stage : Stage) (roots : Vector Digest) :
    Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) :=
  ⟨roots.val.map (fun root => ⟨parameters bundle stage,root⟩),by simpa only [List.length_map] using roots.property⟩

theorem registry_collected (bundle : Bundle) (stage : Stage) (roots : Vector Digest) :
    NativeGoldParameterStore.registry bundle.entries (references stage roots) = some (registry bundle stage roots) := by
  have collected (values : List Digest) : NativeGoldParameterStore.collect bundle.entries
      (values.map (fun root => (⟨(roleIndex stage).val,root⟩ : Reference))) =
        some (values.map (fun root => (⟨parameters bundle stage,root⟩ : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored))) := by
    induction values with
    | nil => rfl
    | cons root rest ih =>
      simp only [List.map_cons,NativeGoldParameterStore.collect,(ClassicalGoldRoleBundle.entry_spec bundle (roleIndex stage)).1,
        ih,Option.map_some]
      rfl
  unfold NativeGoldParameterStore.registry references registry
  split
  · rename_i missing
    have present := collected roots.val
    rw [missing] at present
    contradiction
  · rename_i values found
    have same : values = roots.val.map (fun root =>
        (⟨parameters bundle stage,root⟩ : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)) :=
      Option.some.inj (found.symm.trans (collected roots.val))
    subst values
    rfl

/-- The runtime context keeps all caller data; only retained source/helper
parameter borrows and their original ordered roots are installed. -/
def context {B : Type} (bundle : Bundle) (stage : Stage) (roots : Vector Digest) (template : Context B) : Context B :=
  {template with registry := registry bundle stage roots,helper := parameters bundle (helperStage stage)}

theorem assembled {B : Type} (bundle : Bundle) (stage : Stage) (roots : Vector Digest) (template : Context B) :
    AllocatedLookupContext.assemble bundle.entries (roleIndex (helperStage stage)).val (references stage roots) template =
      some (context bundle stage roots template) := by
  rw [AllocatedLookupContext.assemble,registry_collected,Option.bind_some,AllocatedHelperContext.borrow,
    (ClassicalGoldRoleBundle.entry_spec bundle (roleIndex (helperStage stage))).1,Option.map_some]
  rfl

theorem runtime_preserved {B : Type} (bundle : Bundle) (stage : Stage) (roots : Vector Digest) (template : Context B) :
    (context bundle stage roots template).tables = template.tables ∧
    (context bundle stage roots template).parent = template.parent ∧
    (context bundle stage roots template).requests = template.requests ∧
    (context bundle stage roots template).proof = template.proof ∧
    (context bundle stage roots template).lookupFuel = template.lookupFuel ∧
    (context bundle stage roots template).equalityFuel = template.equalityFuel ∧
    (context bundle stage roots template).scalarFuel = template.scalarFuel ∧
    (context bundle stage roots template).fieldFuel = template.fieldFuel ∧
    (context bundle stage roots template).workerFuel = template.workerFuel :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem registry_parameters (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (slot : Fin (registry bundle stage roots).val.length) :
    ((registry bundle stage roots).val.get slot).parameters = parameters bundle stage := by
  change ((roots.val.map (fun root =>
    (⟨parameters bundle stage,root⟩ : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)))[slot.val]'slot.isLt).parameters = _
  erw [List.getElem_map]

theorem registry_roots (bundle : Bundle) (stage : Stage) (roots : Vector Digest) :
    (registry bundle stage roots).val.map (fun oracle => oracle.root) = roots.val := by
  simp only [registry,List.map_map,Function.comp_def]
  exact List.map_id _

theorem helper_widths (bundle : Bundle) (stage : Stage) :
    (parameters bundle (helperStage stage)).width.val = 3 ∧
      (parameters bundle (helperStage stage)).code.blockWidth.val = 4 := by
  apply ConstructedGoldRoleSourceDescriptors.helper_widths
  unfold helperStage
  split <;> simp only [roleIndex] <;> simp

theorem source_width (bundle : Bundle) (stage : Stage) (original : Original stage)
    (roots : Vector Digest) (slot : Fin (registry bundle stage roots).val.length) :
    ((registry bundle stage roots).val.get slot).parameters.width.val = 4 := by
  rw [registry_parameters]
  exact ConstructedGoldRoleSourceDescriptors.source_width bundle stage original

/-- The actual original allocation supplies all source header-size bounds. -/
theorem registry_small (bundle : Bundle) (stage : Stage) (original : Original stage) (roots : Vector Digest) :
    AllocatedSourceClaimFraming.RegistrySmall (registry bundle stage roots) := by
  intro slot
  rw [registry_parameters]
  refine ⟨le_of_eq (ConstructedGoldRoleSourceDescriptors.source_width bundle stage original),?_⟩
  rw [(ClassicalGoldRoleBundle.stage_geometry bundle stage).1]
  rcases original with first | final
  · rw [first]
    decide +kernel
  · rw [final]
    decide +kernel

/-- The actual allocated entry point executes this native caller, with the
same complete observations and both verifier schedulers' original memory. -/
theorem run_allocated {Memory : Type} (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (template : Context (Vector NativeGoldBatchOpening.Opening))
    (chooseHelper : NativeGoldPcsProgram.Scheduler Memory) (chooseBatch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : InputIndexedOracle.World) :
    (OracleProgram.run (AllocatedLookupExecution.program bundle.entries (roleIndex (helperStage stage)).val
      (references stage roots) template chooseHelper chooseBatch memory) world).run =
      (AllocatedLookupExecution.Outcome.verification (context bundle stage roots template)
        (OracleProgram.run (NativeGoldLookupVerification.program (context bundle stage roots template)
          chooseHelper chooseBatch memory) world).run.1,
       (OracleProgram.run (NativeGoldLookupVerification.program (context bundle stage roots template)
          chooseHelper chooseBatch memory) world).run.2) := by
  simp only [AllocatedLookupExecution.program,assembled,OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext
