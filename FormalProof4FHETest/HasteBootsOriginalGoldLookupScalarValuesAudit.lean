module
import all FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.actualOrigin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.actualOrigin

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.actualOrigin_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.actualOrigin_data

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Covered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.ScalarOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.ScalarOutcome

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Verified

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.source_truth_or_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.source_truth_or_covered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Values

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.all_values_or_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.all_values_or_bad

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.radix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.radix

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.actualOrigin
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.origin]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.actualOrigin_data
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.actualOrigin]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Covered
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.actualOrigin, ``FormalProof4FHE.HasteBoots.AcceptedBatchAdaptiveCoverage.Covered, ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.ScalarOutcome
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar, ``FormalProof4FHE.HasteBoots.ExtensionQuery.evaluate, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Covered, ``FormalProof4FHE.HasteBoots.OracleProgram.run]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Verified
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.Terminal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.ScalarOutcome, ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.source_truth_or_covered
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.source_terminal_no_bad, ``FormalProof4FHE.HasteBoots.SourceOpeningObligationLifetime.preparation, ``FormalProof4FHE.HasteBoots.SourceOpeningLifetimeWitness.accepted, ``FormalProof4FHE.HasteBoots.NativeGoldBatchPreparedChallenge.prepared_link, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.terminal_truth_or_covered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.actualOrigin]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Values
    [``FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, ``FormalProof4FHE.HasteBoots.LookupExecutionJob.Job, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Verified]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.all_values_or_bad
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.origin, ``FormalProof4FHE.HasteBoots.LookupExecutionJob.recover, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.source_truth_or_covered]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.radix
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.completion_spec, ``FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead.lookup_log, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.all_values_or_bad]
  for name in [``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.actualOrigin, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.actualOrigin_data, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Covered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.ScalarOutcome, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Verified, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.source_truth_or_covered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Values, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.all_values_or_bad, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.radix] do
    let counts := constants (← body name)
    for forbidden in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.context, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry] do
      unless counts.getD forbidden 0 = 0 do
        throwError "scalar values must preserve the actual original caller and registry"
  let covered ← body ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Covered
  liftTermElabM do
    lambdaTelescope covered fun _ expression => do
      let expression ← whnf expression
      unless expression.isAppOfArity ``Exists 2 do
        throwError "actual coverage must choose only the parameter identity proof"
      unless ← isProp expression.getAppArgs[0]! do
        throwError "actual coverage must use its fixed constructor origin, not choose origin data"
  for name in [``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Covered,
      ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.ScalarOutcome,
      ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Verified,
      ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Values] do
    let counts := constants (← body name)
    unless counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.context 0 = 0 do
      throwError "coverage and value predicates must use the actual batch context"

noncomputable section
namespace ActualScalarValueCases
open FormalProof4FHE.HasteBoots
open ClassicalGoldRoleBundle (Bundle Stage parameters)
private theorem wrong_quota {A : Type} (bundle : Bundle) (stage : Stage) (program : OracleProgram.Program A)
    (world : InputIndexedOracle.World) (dummy : NativeRootMessage.Digest) (runtime : NativeGoldBatchPcsProgram.Context) :
    ¬OriginalGoldLookupScalarValues.Covered bundle stage program world dummy
      {runtime with parameters := {parameters bundle stage with queries := 0}} := by
  rintro ⟨same,_⟩
  have quota := (ClassicalGoldRoleBundle.stage_geometry bundle stage).2.2.2
  have equal := congrArg (fun pp : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored => pp.queries.val) same
  change 0 = (parameters bundle stage).queries.val at equal
  omega
example {A : Type} (bundle : Bundle) (program : OracleProgram.Program A) (world : InputIndexedOracle.World)
    (dummy : NativeRootMessage.Digest) (runtime : NativeGoldBatchPcsProgram.Context) :
    ¬OriginalGoldLookupScalarValues.Covered bundle .coefficients program world dummy
      {runtime with parameters := {parameters bundle .coefficients with queries := 0}} :=
  wrong_quota bundle .coefficients program world dummy runtime
example {A : Type} (bundle : Bundle) (program : OracleProgram.Program A) (world : InputIndexedOracle.World)
    (dummy : NativeRootMessage.Digest) (runtime : NativeGoldBatchPcsProgram.Context) :
    ¬OriginalGoldLookupScalarValues.Covered bundle .finalCoefficients program world dummy
      {runtime with parameters := {parameters bundle .finalCoefficients with queries := 0}} :=
  wrong_quota bundle .finalCoefficients program world dummy runtime
/-- Public root changes do not choose a different constructor or completed code. -/
example (bundle : Bundle) (stage : Stage) (runtime : NativeGoldBatchPcsProgram.Context) :
    let first := OriginalGoldLookupScalarValues.actualOrigin bundle stage
      {runtime with parameters := parameters bundle stage,root := fun _ => 0} rfl
    let second := OriginalGoldLookupScalarValues.actualOrigin bundle stage
      {runtime with parameters := parameters bundle stage,root := fun _ => 1} rfl
    first.request = second.request ∧ first.config = second.config ∧ first.result = second.result := ⟨rfl,rfl,rfl⟩
/-- The PCS coverage branch cannot bypass the actual terminal's native point shape. -/
example {A Memory : Type} (bundle : Bundle)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (world : InputIndexedOracle.World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (after : NativeDeferredBatchVerification.Progress Memory) (program : OracleProgram.Program A) (dummy : NativeRootMessage.Digest)
    (slot : Fin ctx.registry.val.length) (row : List NativeFieldRepresentation.GoldWord)
    (malformed : lookup.body.terminal.point.length = 20) :
    ¬OriginalGoldLookupScalarValues.Verified bundle .coefficients ctx world lookup after (Or.inl rfl) program dummy slot row := by
  intro verified
  obtain ⟨receipt,_,_,_,terminal,pointEq,_,_,_,_⟩ := verified
  have checked := NativeGoldScalarQuery.scalarQuery_checked _ _ _ _ terminal.built
  have length := NativeScalarQueryShape.checked_length _ _ _ checked
  rw [pointEq,(ClassicalGoldRoleBundle.stage_geometry bundle .coefficients).1] at length
  change 21 = lookup.body.terminal.point.length at length
  omega
end ActualScalarValueCases

end
