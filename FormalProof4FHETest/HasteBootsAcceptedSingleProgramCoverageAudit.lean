module
import all FormalProof4FHE.HasteBoots.AcceptedSingleProgramCoverage
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.AcceptedSingleProgramCoverage.Covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.AcceptedSingleProgramCoverage.Covered

/-- info: 'FormalProof4FHE.HasteBoots.AcceptedSingleProgramCoverage.accepted_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.AcceptedSingleProgramCoverage.accepted_coverage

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
  requires ``FormalProof4FHE.HasteBoots.AcceptedSingleProgramCoverage.Covered
    [``FormalProof4FHE.HasteBoots.SingleOpeningEarlyReceiptBound.event, ``FormalProof4FHE.HasteBoots.SingleOpeningFieldProximity.event, ``FormalProof4FHE.HasteBoots.SingleOpeningProfileColumnExposure.event, ``FormalProof4FHE.HasteBoots.NativeGoldBatchFamilyAvailability.reconstructed, ``FormalProof4FHE.HasteBoots.OracleProgram.runPrefix]
  requires ``FormalProof4FHE.HasteBoots.AcceptedSingleProgramCoverage.accepted_coverage
    [``FormalProof4FHE.HasteBoots.ProgramStreamReadCoverage.coverage, ``FormalProof4FHE.HasteBoots.ProgramStreamReadCoverage.prefix_coverage, ``FormalProof4FHE.HasteBoots.SingleOpeningFirstColumnCoverage.accepted_first_column_cover, ``FormalProof4FHE.HasteBoots.SingleOpeningFieldProximityCoverage.later_proximity, ``FormalProof4FHE.HasteBoots.SingleOpeningFirstFieldSource.recover_append, ``FormalProof4FHE.HasteBoots.SingleOpeningChallengeHistory.accepted_exposures, ``FormalProof4FHE.HasteBoots.OracleProgram.run_replay]
