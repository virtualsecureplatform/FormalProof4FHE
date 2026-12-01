module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues
@[expose] public section

/-! Original decoder factors use a common actual first-read history. These
are same-world history identities for the recovered native job; they do not
assert cross-world measurability of its producer/equality metadata. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts
open ClassicalGoldRoleBundle (Bundle Stage parameters roleIndex)
open NativeGoldHelperVerification (Context)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
open OriginalGoldLookupFactors
noncomputable section

variable {A : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage)
    (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (ctx : Context (Vector Opening)) (world : World) (body : NativeSharedLookupBody.Bound)
    (program : Program A) (dummy : Digest) (origin : AllocatedLookupIdentity.NativeOrigin ctx world body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.registry (parameters bundle sourceStage))
    (sameHelper : ctx.helper = parameters bundle helperStage)

theorem sourceAt_cut
    (cuts : ConstructedGoldClassicalLookupDecoderCut.RegistryDecoderCut program world ctx.registry body bundle sourceStage original)
    (reader : NativeScalarBatchVerifier.CompletedRound) (member : reader ∈ body.machine.completed)
    (first : ProgramFirstStreamRead.First program world reader.coefficients.phase.pending.input) (slot : Fin ctx.registry.val.length) :
    sourceAt bundle sourceStage ctx origin roles dummy (run program world).run.2 slot =
      sourceAt bundle sourceStage ctx origin roles dummy (runPrefix first.position program world).run.2 slot := by
  obtain ⟨_,_,entries⟩ := cuts
  obtain ⟨key,_,root,_,computed,selected,_⟩ := entries reader member first slot
  rw [GoldContextCollision.context_run] at computed
  have digest : key.1 = InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle sourceStage)) := (Option.some.inj computed).symm
  unfold sourceAt
  rw [←digest,←root]
  unfold ConstructedGoldNativeSource.logical
  rw [selected.2.1]

theorem helperAt_cut
    (cuts : ConstructedGoldClassicalHelperAtFirst.DecoderCuts program world ctx.helper ctx.proof.roots.val body bundle helperStage)
    (index : Fin origin.ready.jobs.length) (reader : NativeScalarBatchVerifier.CompletedRound) (member : reader ∈ body.machine.completed)
    (first : ProgramFirstStreamRead.First program world reader.coefficients.phase.pending.input) :
    helperAt bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2 =
      helperAt bundle helperStage helper ctx origin sameHelper index dummy (runPrefix first.position program world).run.2 := by
  obtain ⟨same,digest,computed,_,entries⟩ := cuts
  have selected := (entries reader member first (helperRoot ctx origin index)
    (List.mem_of_getElem? (helperRoot_original ctx origin index))).1
  rw [same,GoldContextCollision.context_run] at computed
  have context : digest = InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle helperStage)) := (Option.some.inj computed).symm
  unfold helperAt
  rw [←context]
  unfold ConstructedGoldNativeSource.logical
  rw [selected.2.1]

variable (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index)

def Stable : Prop :=
  ∀ reader ∈ body.machine.completed,
    ∀ first : ProgramFirstStreamRead.First program world reader.coefficients.phase.pending.input,
      (∀ slot : Fin ctx.registry.val.length, sourceAt bundle sourceStage ctx origin roles dummy (run program world).run.2 slot =
        sourceAt bundle sourceStage ctx origin roles dummy (runPrefix first.position program world).run.2 slot) ∧
      helperAt bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2 =
        helperAt bundle helperStage helper ctx origin sameHelper index dummy (runPrefix first.position program world).run.2 ∧
      partialFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2 =
        partialFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (runPrefix first.position program world).run.2 ∧
      fullFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2 =
        fullFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (runPrefix first.position program world).run.2 ∧
      sumPolynomial bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2 reader =
        sumPolynomial bundle helperStage helper ctx origin sameHelper index dummy (runPrefix first.position program world).run.2 reader ∧
      partialPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2 reader =
        partialPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (runPrefix first.position program world).run.2 reader ∧
      fullPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2 reader =
        fullPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (runPrefix first.position program world).run.2 reader

theorem stable
    (sources : ConstructedGoldClassicalLookupDecoderCut.RegistryDecoderCut program world ctx.registry body bundle sourceStage original)
    (helpers : ConstructedGoldClassicalHelperAtFirst.DecoderCuts program world ctx.helper ctx.proof.roots.val body bundle helperStage) :
    Stable bundle sourceStage helperStage helper ctx world body program dummy origin roles sameHelper index job := by
  intro reader member first
  have sourceFixed := sourceAt_cut bundle sourceStage original ctx world body program dummy origin roles sources reader member first
  have helperFixed := helperAt_cut bundle helperStage helper ctx world body program dummy origin sameHelper helpers index reader member first
  have family : (fun column => sourceAt bundle sourceStage ctx origin roles dummy (run program world).run.2 (job.slots.slot column)) =
      (fun column => sourceAt bundle sourceStage ctx origin roles dummy (runPrefix first.position program world).run.2 (job.slots.slot column)) := by
    funext column
    exact sourceFixed (job.slots.slot column)
  have partialFixed : partialFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2 =
      partialFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (runPrefix first.position program world).run.2 := by
    unfold partialFactors
    rw [family,helperFixed]
  have full : fullFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2 =
      fullFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (runPrefix first.position program world).run.2 := by
    unfold fullFactors
    rw [family,helperFixed]
  refine ⟨sourceFixed,helperFixed,partialFixed,full,?_,?_,?_⟩
  · unfold sumPolynomial
    rw [helperFixed]
  · unfold partialPolynomial
    rw [partialFixed]
  · unfold fullPolynomial
    rw [full]

end
noncomputable section

/-- One recovered native origin and job family retains all original source
and helper value witnesses, exact native slots, dimensions and decoder cuts. -/
def Models {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (ctx : Context (Vector Opening)) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (after : NativeDeferredBatchVerification.Progress Memory) (program : Program A) (dummy : Digest) : Prop :=
  OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst bundle sourceStage original program world dummy ctx lookup after ∧
    OriginalGoldLookupHelperValues.ValuesAtFirst bundle helperStage helper ctx world lookup program dummy ∧
    ∃ origin : AllocatedLookupIdentity.NativeOrigin ctx world lookup.body,
      ∃ roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.registry (parameters bundle sourceStage),
        ∃ sameHelper : ctx.helper = parameters bundle helperStage, origin.padding = 1 ∧
          (∀ slot : Fin ctx.registry.val.length, (ctx.registry.val.get slot).parameters = parameters bundle sourceStage ∧
            (parameters bundle sourceStage).numVariables.val = lookup.body.sourceVariables) ∧
          ∀ index : Fin origin.ready.jobs.length, ∃ job : LookupExecutionJob.Job origin index,
            (parameters bundle helperStage).numVariables.val = NativeScalarQueryShape.laneBits (3+origin.padding)+lookup.body.sourceVariables ∧
            Stable bundle sourceStage helperStage helper ctx world lookup.body program dummy origin roles sameHelper index job ∧
            origin.ready.statement.infos.val[2*index.val]? = some (LookupScalarGrammar.sumInfo origin.geometry.geometry.1) ∧
            origin.ready.statement.infos.val[2*index.val+1]? = some (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request) ∧
            ∀ reader ∈ lookup.body.machine.completed,
              (sumPolynomial bundle helperStage helper ctx origin sameHelper index dummy (run program world).run.2 reader).natDegree ≤
                (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val ∧
              (((origin.ready.jobs.get index).tag.request.terminal.logicalLength.val ≠ 2^origin.geometry.geometry.1.val) →
                (partialPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2 reader).natDegree ≤
                  (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val) ∧
              (((origin.ready.jobs.get index).tag.request.terminal.logicalLength.val = 2^origin.geometry.geometry.1.val) →
                (fullPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy (run program world).run.2 reader).natDegree ≤
                  (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val)

theorem models {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (ctx : Context (Vector Opening)) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (after : NativeDeferredBatchVerification.Progress Memory) (program : Program A) (dummy : Digest)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.registry (parameters bundle sourceStage))
    (sources : OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst bundle sourceStage original program world dummy ctx lookup after)
    (helpers : OriginalGoldLookupHelperValues.ValuesAtFirst bundle helperStage helper ctx world lookup program dummy) :
    Models bundle sourceStage helperStage original helper ctx world lookup after program dummy := by
  obtain ⟨origin,jobs⟩ := sources.2
  let sameHelper := helpers.2.1
  refine ⟨sources,helpers,origin,roles,sameHelper,padding_eq_one bundle sourceStage ctx origin roles original,
    (fun slot => ⟨roles (ctx.registry.val.get slot) (List.get_mem _ _),source_rows bundle sourceStage ctx origin roles slot⟩),?_⟩
  intro index
  obtain ⟨job,_⟩ := jobs index
  have grammarAt := grammar ctx origin index
  refine ⟨job,helper_rows bundle helperStage ctx origin sameHelper index job,
    stable bundle sourceStage helperStage original helper ctx world lookup.body program dummy origin roles sameHelper index job sources.1 helpers.1,
    grammarAt.1,grammarAt.2,?_⟩
  intro reader _
  exact ⟨sum_degree bundle helperStage helper ctx origin sameHelper index dummy _ reader,
    partial_degree bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy _ reader,
    full_degree bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy _ reader⟩

end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts
