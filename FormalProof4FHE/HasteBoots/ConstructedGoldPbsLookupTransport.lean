module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources
@[expose] public section

/-! Transport of original tuple nonmembership to the canonical job of a
constructed native lookup caller.

Claimed: `OriginalGoldLookupMembership.Nonmember` does not depend on the
recovered job of its ordinal (`nonmember_job`; the tuples use the job only
through its slot map, which the request fixes); on the history of the caller's
ambient program, nonmembership of the original job at the caller's origin is
`CanonicalLookupMembership.Nonmember` of the caller's own job data
(`canonical`), because the allocated source tables are the constructed
descriptor tables (`ConstructedGoldNativeLookupSources.sources_eq_logical`).

Not claimed: existence of a caller; any probability bound. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupTransport
open ClassicalGoldRoleBundle (Bundle Stage parameters roleIndex)
open ConstructedGoldNativeIdentityWork (Caller)
open NativeGoldHelperVerification (Context)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

section Job
variable {bundle : Bundle} {sourceStage helperStage : Stage}
    {helperRole : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3}
    {ctx : Context (Vector Opening)} {world : World} {body : NativeSharedLookupBody.Bound}
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.registry (parameters bundle sourceStage))
    (sameHelper : ctx.helper = parameters bundle helperStage)
    (index : Fin origin.ready.jobs.length)

/-- Two recovered jobs of one ordinal have the same slot map. -/
theorem slots_job (first second : LookupExecutionJob.Job origin index) : first.slots.slot = second.slots.slot := by
  funext column
  apply Fin.ext
  have same := first.slots.ordered.trans second.slots.ordered.symm
  exact congrFun (List.ofFn_injective same) column

/-- Original tuple nonmembership does not depend on the recovered job. -/
theorem nonmember_job (first second : LookupExecutionJob.Job origin index) (dummy : Digest) (history : List Observation)
    (bad : OriginalGoldLookupMembership.Nonmember
      (⟨origin,roles,sameHelper,index,first⟩ : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world body)
      dummy history) :
    OriginalGoldLookupMembership.Nonmember
      (⟨origin,roles,sameHelper,index,second⟩ : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world body)
      dummy history := by
  have slots := slots_job origin index first second
  obtain ⟨position,outside⟩ := bad
  refine ⟨position,fun row => ?_⟩
  have value := outside row
  change LookupTupleTest.tuples _ _ _ (fun column => OriginalGoldLookupFactors.sourceAt bundle sourceStage ctx origin roles dummy history
    (first.slots.slot column)) position ≠ _ at value
  rw [slots] at value
  exact value

end Job

variable {Memory : Type} {bundle : Bundle} {stage : Stage} {roots : Vector Digest}
    {template : Context (Vector Opening)} {A : Type} {program : Program A} {world : World}

local notation "Ctx" => ConstructedGoldNativeLookupContext.context bundle stage roots template

/-- Nonmembership of the original job at the caller's origin, on the history
of the ambient program, is canonical nonmembership of the caller's job data. -/
theorem canonical (caller : Caller Memory bundle stage roots template program world) {helperStage : Stage}
    (helperRole : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform (Ctx).registry (parameters bundle stage))
    (sameHelper : (Ctx).helper = parameters bundle helperStage)
    (index : Fin caller.origin.ready.jobs.length) (job : LookupExecutionJob.Job caller.origin index) (dummy : Digest)
    (bad : OriginalGoldLookupMembership.Nonmember
      (⟨caller.origin,roles,sameHelper,index,job⟩ :
        OriginalGoldLookupInitial.Job bundle stage helperStage helperRole Ctx world caller.lookup.body)
      dummy (run program world).run.2) :
    CanonicalLookupMembership.Nonmember (caller.data index) dummy := by
  obtain ⟨position,outside⟩ := nonmember_job (helperRole := helperRole) caller.origin roles sameHelper index job (caller.job index)
    dummy (run program world).run.2 bad
  have sources : CanonicalAllocatedJob.sources (caller.data index) dummy =
      fun column => OriginalGoldLookupFactors.sourceAt bundle stage Ctx caller.origin roles dummy (run program world).run.2
        ((caller.job index).slots.slot column) :=
    ConstructedGoldNativeLookupSources.sources_eq_logical bundle stage roots template caller.origin index (caller.job index)
      (caller.data index).geometry dummy (run program world).run.2
  refine ⟨position,fun row => ?_⟩
  change LookupTupleTest.tuples _ _ _ (CanonicalAllocatedJob.sources (caller.data index) dummy) position ≠ _
  rw [sources]
  exact outside row

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupTransport
