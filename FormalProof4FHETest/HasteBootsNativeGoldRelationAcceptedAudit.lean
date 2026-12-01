module
import all FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.source_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.source_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.algebra_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.algebra_contract

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.opening_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.opening_order

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.opening_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.opening_count

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.receipts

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.source_origin
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationVerification.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationPreflight.begin_origin,
     ``FormalProof4FHE.HasteBoots.NativeRegistryAncestry.contexts_order]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.algebra_contract
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationVerification.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationTerminal.terminal_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned.returned,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsWire.fromPairs_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.opening_order
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace.done_calls]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.opening_count
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.source_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.opening_order,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationPreflight.initialCheck_iff]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.receipts
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace.receipts,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationVerification.program_observations]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.source_origin, ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.algebra_contract, ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.opening_order, ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.opening_count, ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.receipts] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "single initialized endpoint assumes an independent geometry, progress, draw, polynomial, authentication or security certificate"
