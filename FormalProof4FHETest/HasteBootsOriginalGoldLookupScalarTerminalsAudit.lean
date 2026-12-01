module
import all FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.origin

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.Recovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.Recovered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.source_terminal_no_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.source_terminal_no_bad

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.Terminals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.Terminals

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.all_terminals_or_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.all_terminals_or_bad

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.radix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.radix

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.origin
    [``FormalProof4FHE.HasteBoots.LookupExecutionOrigin.recover, ``FormalProof4FHE.HasteBoots.NativeGoldLookupSourceInvariant.prepared_native, ``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.program_batches_origin]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.Recovered
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.Terminal, ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.source_terminal_no_bad
    [``FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin.registry_dimensions, ``FormalProof4FHE.HasteBoots.ConstructedGoldRoleSourceDescriptors.source_width, ``FormalProof4FHE.HasteBoots.NativeSharedLookupGuard.guard_spec, ``FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts.job_projection, ``FormalProof4FHE.HasteBoots.LookupSourceParameterAssociation.associated_no_bad, ``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.prepare_spec]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.Terminals
    [``FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, ``FormalProof4FHE.HasteBoots.LookupExecutionJob.Job, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.Recovered]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.all_terminals_or_bad
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.origin, ``FormalProof4FHE.HasteBoots.LookupExecutionJob.recover, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.source_terminal_no_bad]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.radix
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.completion_spec, ``FormalProof4FHE.HasteBoots.OracleProgram.run_replay, ``FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead.lookup_log, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.all_terminals_or_bad]
  for name in [``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.origin, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.Recovered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.source_terminal_no_bad, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.Terminals, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.all_terminals_or_bad, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.radix] do
    let counts := constants (← body name)
    for forbidden in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.context, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry] do
      unless counts.getD forbidden 0 = 0 do
        throwError "terminal recovery must retain the actual original context and registry"

noncomputable section
namespace ActualScalarTerminalCases
open FormalProof4FHE.HasteBoots
open ClassicalGoldRoleBundle (Bundle Stage parameters)
private theorem point_length {Memory : Type} (bundle : Bundle) (stage : Stage)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (lookup : NativeGoldLookupVerification.Prepared Memory) (after : NativeDeferredBatchVerification.Progress Memory)
    (slot : Fin ctx.registry.val.length) (row : List NativeFieldRepresentation.GoldWord)
    (recovered : OriginalGoldLookupScalarTerminals.Recovered bundle stage ctx lookup after slot row) :
    lookup.body.terminal.point.length = 2+(parameters bundle stage).numVariables.val := by
  obtain ⟨receipt,_,_,_,terminal,pointEq,_,_,_⟩ := recovered
  have checked := NativeGoldScalarQuery.scalarQuery_checked _ _ _ _ terminal.built
  have length := NativeScalarQueryShape.checked_length _ _ _ checked
  rw [pointEq] at length
  exact length.symm
/-- A 20-coordinate point cannot be recovered as the original main terminal. -/
example {Memory : Type} (bundle : Bundle)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (lookup : NativeGoldLookupVerification.Prepared Memory) (after : NativeDeferredBatchVerification.Progress Memory)
    (slot : Fin ctx.registry.val.length) (row : List NativeFieldRepresentation.GoldWord)
    (malformed : lookup.body.terminal.point.length = 20) :
    ¬OriginalGoldLookupScalarTerminals.Recovered bundle .coefficients ctx lookup after slot row := by
  intro recovered
  have length := point_length bundle .coefficients ctx lookup after slot row recovered
  rw [(ClassicalGoldRoleBundle.stage_geometry bundle .coefficients).1] at length
  change lookup.body.terminal.point.length = 21 at length
  omega
/-- The final original allocation has nine row bits plus two lane bits. -/
example {Memory : Type} (bundle : Bundle)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (lookup : NativeGoldLookupVerification.Prepared Memory) (after : NativeDeferredBatchVerification.Progress Memory)
    (slot : Fin ctx.registry.val.length) (row : List NativeFieldRepresentation.GoldWord)
    (malformed : lookup.body.terminal.point.length = 10) :
    ¬OriginalGoldLookupScalarTerminals.Recovered bundle .finalCoefficients ctx lookup after slot row := by
  intro recovered
  have length := point_length bundle .finalCoefficients ctx lookup after slot row recovered
  rw [(ClassicalGoldRoleBundle.stage_geometry bundle .finalCoefficients).1] at length
  change lookup.body.terminal.point.length = 11 at length
  omega
example : (NativeGoldPostMap.project 4 none [1,2,3,0]).map
    (fun word => List.ofFn (fun i => (word i).val)) = some [1,2,3] := by decide +kernel
example : (NativeGoldPostMap.project 4 none [1,2,3,1]).isNone = true := by decide +kernel
end ActualScalarTerminalCases

end
