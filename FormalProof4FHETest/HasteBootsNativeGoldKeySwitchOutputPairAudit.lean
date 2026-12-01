module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputPair
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputPair.extraction_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputPair.extraction_receipt

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputPair.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputPair.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputPair.extraction_receipt
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace.done_calls, ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace.receipts]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputPair.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory.initialized, ``FormalProof4FHE.HasteBoots.NativeGoldNttCoefficientReceipt.initialized, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.prepare_spec, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputPair.extraction_receipt]
  for (name, arity) in [(``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputPair.extraction_receipt, 8),
      (``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputPair.initialized, 10)] do
    let declaration ← getConstInfo name
    let counts := constants declaration.type
    unless counts.getD ``FormalProof4FHE.HasteBoots.OracleProgram.run 0 > 0 do
      throwError "paired openings must come from an actual native run"
    for forbidden in [``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.Bundle,
        ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches] do
      unless counts.getD forbidden 0 == 0 do
        throwError "native output pairing must not require calibrated query admission"
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        unless arguments.size == arity do
          throwError "native output pairing gained an independent receipt, origin or source certificate"
  let pair ← getConstInfo ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputPair.initialized
  let counts := constants pair.type
  for required in [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Call.source,
      ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Call.source,
      ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Checked,
      ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked] do
    unless counts.getD required 0 > 0 do
      throwError "both accepted native receipts must retain whole source objects"
