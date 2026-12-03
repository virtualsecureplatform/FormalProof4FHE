module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupTransport
@[expose] public section

/-! A rebuilt constructed lookup caller from a completed native lookup run
whose context already carries the bundle's source and helper parameter objects.

Claimed: if `context bundle stage roots template = template`, a completed
`NativeGoldLookupVerification.program template` run observed in an ambient
program, with the parent framing, the three serialization domains and a
request rebuild, is a `RebuiltCaller` with the same prepared lookup
(`caller`, `caller_lookup`); if every native origin of that run has an original
job with `OriginalGoldLookupMembership.Nonmember` on the ambient history, the
caller has a canonical nonmember job (`nonmember`).

Not claimed: any of the listed premises; any probability bound. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupCaller
open ClassicalGoldRoleBundle (Bundle Stage parameters roleIndex)
open ConstructedGoldNativeLookupChallengeWork (RebuiltCaller)
open ConstructedGoldNativeScalarSource (Original)
open NativeGoldHelperVerification (Context)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

variable {Memory : Type} (bundle : Bundle) (stage : Stage) (roots : Vector Digest) (template : Context (Vector Opening))
    (same : ConstructedGoldNativeLookupContext.context bundle stage roots template = template)
    (chooseHelper : NativeGoldPcsProgram.Scheduler Memory) (chooseBatch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (progress : NativeSharedSourceClaims.Progress) (after : NativeDeferredBatchVerification.Progress Memory)
    (executed : (run (NativeGoldLookupVerification.program template chooseHelper chooseBatch memory) world).run.1.phase =
      .batches lookup progress (.verification (.done after)))
    (original : Original stage) {A : Type} (program : Program A)
    (observed : (run (NativeGoldLookupVerification.program template chooseHelper chooseBatch memory) world).run.2.Sublist
      (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed template.parent)
    (parentDomain : NativeLookupParentFraming.Domain template.registry.val template.requests)
    (registryFits : ∀ sources : Vector NativeCanonicalLookupWire.Source,
      (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row template.registry.val) world).run.1 = some sources.val →
        (NativeCanonicalLookupWire.sourcesCodec.encode sources).length < TranscriptFrame.lengthLimit)
    (proofDomain : SharedProofSerializationDomain.Domain template.proof)
    (policy : NativeSharedLookupValues.Policy) (requests : Vector NativeLookupRequestWire.Request)
    (rebuilt : LookupRequestRebuild.rebuild policy requests = some template.requests)

/-- The rebuilt caller of a completed lookup run on a context that already
carries the bundle's parameter objects. -/
def caller : RebuiltCaller Memory bundle stage roots template program world where
  chooseHelper := chooseHelper
  chooseBatch := chooseBatch
  memory := memory
  lookup := lookup
  progress := progress
  after := after
  executed := by rw [same]; exact executed
  original := original
  observed := by rw [same]; exact observed
  framed := by rw [same]; exact framed
  parentDomain := by rw [same]; exact parentDomain
  registryFits := by rw [same]; exact registryFits
  proofDomain := by rw [same]; exact proofDomain
  policy := policy
  requests := requests
  rebuilt := by rw [same]; exact rebuilt

theorem caller_lookup :
    (caller bundle stage roots template same chooseHelper chooseBatch memory world lookup progress after executed original program
      observed framed parentDomain registryFits proofDomain policy requests rebuilt).lookup = lookup := rfl

private theorem moved {body : NativeSharedLookupBody.Bound} (first second : Context (Vector Opening)) (equal : first = second)
    (property : (ctx : Context (Vector Opening)) → AllocatedLookupIdentity.NativeOrigin ctx world body → Prop)
    (all : ∀ origin : AllocatedLookupIdentity.NativeOrigin second world body, property second origin)
    (origin : AllocatedLookupIdentity.NativeOrigin first world body) : property first origin := by
  subst equal
  exact all origin

/-- If every native origin of the run has an original nonmember job on the
ambient history, the caller has a canonical nonmember job. -/
theorem nonmember {helperStage : Stage} (helperRole : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3) (dummy : Digest)
    (bad : ∀ origin : AllocatedLookupIdentity.NativeOrigin template world lookup.body,
      ∃ (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform template.registry (parameters bundle stage))
        (sameHelper : template.helper = parameters bundle helperStage)
        (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index),
        OriginalGoldLookupMembership.Nonmember
          (⟨origin,roles,sameHelper,index,job⟩ : OriginalGoldLookupInitial.Job bundle stage helperStage helperRole template world lookup.body)
          dummy (run program world).run.2) :
    ∃ index : Fin (caller bundle stage roots template same chooseHelper chooseBatch memory world lookup progress after executed
        original program observed framed parentDomain registryFits proofDomain policy requests rebuilt).toCaller.origin.ready.jobs.length,
      CanonicalLookupMembership.Nonmember
        ((caller bundle stage roots template same chooseHelper chooseBatch memory world lookup progress after executed
          original program observed framed parentDomain registryFits proofDomain policy requests rebuilt).toCaller.data index) dummy := by
  let built := caller bundle stage roots template same chooseHelper chooseBatch memory world lookup progress after executed
    original program observed framed parentDomain registryFits proofDomain policy requests rebuilt
  obtain ⟨roles,sameHelper,index,job,outside⟩ := moved world (ConstructedGoldNativeLookupContext.context bundle stage roots template)
    template same
    (fun ctx origin => ∃ (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.registry (parameters bundle stage))
      (sameHelper : ctx.helper = parameters bundle helperStage)
      (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index),
      OriginalGoldLookupMembership.Nonmember
        (⟨origin,roles,sameHelper,index,job⟩ : OriginalGoldLookupInitial.Job bundle stage helperStage helperRole ctx world lookup.body)
        dummy (run program world).run.2) bad built.toCaller.origin
  exact ⟨index,ConstructedGoldPbsLookupTransport.canonical built.toCaller helperRole roles sameHelper index job dummy outside⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupCaller
