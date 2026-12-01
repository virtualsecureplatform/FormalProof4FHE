module
import all FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts
import all FormalProof4FHETest.HasteBootsOriginalGoldLookupHelperValuesAudit
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.sourceAt_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.sourceAt_cut

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.helperAt_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.helperAt_cut

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.Stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.Stable

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.stable

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.Models' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.Models

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.models' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.models

open Lean Elab Command Meta

private partial def constants (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constants arg (constants fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constants body (constants type counts)
  | .letE _ type value body _ => constants body (constants value (constants type counts))
  | .mdata _ body | .proj _ _ body => constants body counts
  | _ => counts

private def body (name : Name) : CommandElabM Expr := do
  match ← getConstInfo name with
  | .defnInfo info => pure info.value
  | .thmInfo info => pure info.value
  | _ => throwError "native packed declaration has no inspectable body"

private def requires (name : Name) (dependencies : List Name) : CommandElabM Unit := do
  let scope := name.getPrefix
  let mut counts := constants (← body name)
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := [name]
  while !pending.isEmpty do
    let some helper := pending.head? | break
    pending := pending.tail!
    if (scope.isPrefixOf helper || helper.toString.contains (scope.toString ++ ".")) && !visited.contains helper then
      visited := helper :: visited
      let declaration ← getConstInfo helper
      let value := match declaration with
        | .defnInfo info => some info.value
        | .thmInfo info => some info.value
        | _ => none
      if let some expression := value then
        let added := constants expression
        for (dependency, count) in added.toList do
          counts := counts.insert dependency (counts.getD dependency 0 + count)
          pending := dependency :: pending
  for dependency in dependencies do
    unless counts.getD dependency 0 > 0 do
      throwError "{name} must derive its result through {dependency}"


run_cmd do
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.sourceAt_cut
    [``FormalProof4FHE.HasteBoots.GoldContextCollision.context_run, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.RegistryDecoderCut, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sourceAt]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.helperAt_cut
    [``FormalProof4FHE.HasteBoots.GoldContextCollision.context_run, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.helperRoot_original, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.DecoderCuts, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.helperAt]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.Stable
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sourceAt, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.helperAt, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.partialPolynomial, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.fullPolynomial, ``FormalProof4FHE.HasteBoots.OracleProgram.runPrefix, ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.stable
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.sourceAt_cut, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.helperAt_cut, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.partialFactors, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.fullFactors]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.Models
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.ValuesAtFirst, ``FormalProof4FHE.HasteBoots.AllocatedLookupIdentity.NativeOrigin, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.Stable, ``FormalProof4FHE.HasteBoots.LookupExecutionJob.Job, ``FormalProof4FHE.HasteBoots.LookupScalarGrammar.identityInfo]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.models
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.padding_eq_one, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.source_rows, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.helper_rows, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.grammar, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.stable, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sum_degree, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.partial_degree, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.full_degree]

noncomputable section
namespace OriginalFactorModelCases
open FormalProof4FHE.HasteBoots
open ClassicalGoldRoleBundle (Bundle parameters)
/-- Empty reader lists cannot erase the original main helper point. -/
example {A Memory : Type} (bundle : Bundle)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (world : InputIndexedOracle.World) (lookup : NativeGoldLookupVerification.Prepared Memory) (after : NativeDeferredBatchVerification.Progress Memory)
    (program : OracleProgram.Program A) (dummy : NativeRootMessage.Digest) (checked : NativeSharedLookupGuard.Checked)
    (member : checked ∈ lookup.body.terminal.checked) (short : lookup.body.terminal.point.length = 20) :
    lookup.body.machine.completed = [] →
      ¬OriginalGoldLookupFactorCuts.Models bundle .coefficients .helper (Or.inl rfl) (Or.inl rfl) ctx world lookup after program dummy := by
  intro _ models
  have verified := models.2.1.2.2 checked member
  have length := HelperValueShapeCases.point_length bundle .helper (Or.inl rfl) ctx world lookup program dummy checked verified
  have arityBound := (ClassicalGoldRoleBundle.stage_geometry bundle .helper).1
  change (parameters bundle .helper).numVariables.val = 21 at arityBound
  omega
example {A Memory : Type} (bundle : Bundle)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (world : InputIndexedOracle.World) (lookup : NativeGoldLookupVerification.Prepared Memory) (after : NativeDeferredBatchVerification.Progress Memory)
    (program : OracleProgram.Program A) (dummy : NativeRootMessage.Digest) (checked : NativeSharedLookupGuard.Checked)
    (member : checked ∈ lookup.body.terminal.checked) (short : lookup.body.terminal.point.length = 10) :
    lookup.body.machine.completed = [] →
      ¬OriginalGoldLookupFactorCuts.Models bundle .finalCoefficients .finalHelper (Or.inr rfl) (Or.inr rfl) ctx world lookup after program dummy := by
  intro _ models
  have verified := models.2.1.2.2 checked member
  have length := HelperValueShapeCases.point_length bundle .finalHelper (Or.inr rfl) ctx world lookup program dummy checked verified
  have arityBound := (ClassicalGoldRoleBundle.stage_geometry bundle .finalHelper).1
  change (parameters bundle .finalHelper).numVariables.val = 11 at arityBound
  omega
/-- Full original parameters are retained even when no checked entry is read. -/
example {A Memory : Type} (bundle : Bundle)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (world : InputIndexedOracle.World) (lookup : NativeGoldLookupVerification.Prepared Memory) (after : NativeDeferredBatchVerification.Progress Memory)
    (program : OracleProgram.Program A) (dummy : NativeRootMessage.Digest) (changed : ctx.helper.queries.val = 0) :
    lookup.body.terminal.checked = [] →
      ¬OriginalGoldLookupFactorCuts.Models bundle .coefficients .helper (Or.inl rfl) (Or.inl rfl) ctx world lookup after program dummy := by
  intro _ models
  have same := congrArg (fun pp : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored => pp.queries.val) models.2.1.2.1
  have admitted := (ClassicalGoldRoleBundle.stage_geometry bundle .helper).2.2.2
  omega
end OriginalFactorModelCases
end
