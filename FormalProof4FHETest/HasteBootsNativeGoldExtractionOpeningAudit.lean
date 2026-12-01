module
import all FormalProof4FHE.HasteBoots.NativeGoldExtractionOpening
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldExtractionObligationsAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionOpening.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionOpening.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionOpening.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.prepare_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.advance_spec]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldExtractionOpening.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.NativeGoldMatrixWeights.QueryValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.TerminalEquation,
              `FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.WrongValue,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized extraction assumes an independent source, query, polynomial, geometry, draw, authentication or security certificate"

namespace NativeGoldExtractionOpeningCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldExtractionEventCases
private def choose : NativeGoldPcsProgram.Scheduler Unit := fun _ _ memory => .pure (none,memory)
-- Stopping before authentication still retains the exact ZeroCheck parent.
example : (match (OracleProgram.run (NativeGoldKeySwitchExtraction.openings (context 0) (work 0) choose ()) world).run.1 with
    | .stopped before call _ => (before.parent.input,call.index,call.source.root)
    | .done _ => ([],99,digest)) = ((work 0).machine.inner.state.transcript.input,0,digest) := by decide +kernel
example : (match (OracleProgram.run (NativeGoldKeySwitchExtraction.openings (context 0) (work 0) choose ()) world).run.1 with
    | .stopped before _ _ => before.receipts.length
    | .done _ => 99) = 0 := by decide +kernel
example : (match (OracleProgram.run (NativeGoldKeySwitchExtraction.openings (context 3) (work 3) choose ()) world).run.1 with
    | .stopped _ call _ => call.query.models
    | .done _ => []) = (work 3).claim.query := by decide +kernel
example : (match (OracleProgram.run (NativeGoldKeySwitchExtraction.openings (context 3) (work 3) choose ()) world).run.1 with
    | .stopped _ call _ => call.value.val
    | .done _ => []) = (context 3).input.proof.extraction.value.val := by decide +kernel
end NativeGoldExtractionOpeningCases
