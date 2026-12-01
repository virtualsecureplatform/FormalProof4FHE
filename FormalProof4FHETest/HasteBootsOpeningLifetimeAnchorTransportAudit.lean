module
import all FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.witness

/-- info: 'FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.witness_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.witness_preserved

/-- info: 'FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.single

/-- info: 'FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.pcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.pcs

open Lean Elab Command Meta

private partial def constantCounts (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constantCounts arg (constantCounts fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constantCounts body (constantCounts type counts)
  | .letE _ type value body _ => constantCounts body (constantCounts value (constantCounts type counts))
  | .mdata _ body | .proj _ _ body => constantCounts body counts
  | _ => counts

/-- Include Lean's generated proof fields when inspecting the public constructor. -/
private def proofFieldCounts (scope : Name) (expression : Expr) : CommandElabM (Std.HashMap Name Nat) := do
  let mut counts := constantCounts expression
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := []
  while !pending.isEmpty do
    let some name := pending.head? | break
    pending := pending.tail!
    if scope.isPrefixOf name && name.toString.contains "._proof_" && !visited.contains name then
      visited := name :: visited
      let declaration ← getConstInfo name
      let value ← match declaration with
        | .thmInfo info => pure info.value
        | .defnInfo info => pure info.value
        | _ => throwError "generated proof field has no inspectable body"
      let added := constantCounts value
      for (dependency, count) in added.toList do
        counts := counts.insert dependency (counts.getD dependency 0 + count)
        pending := dependency :: pending
  return counts

run_cmd do
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.witness,
        [(``FormalProof4FHE.HasteBoots.SingleOpeningLifetimeSoundness.Witness.mk,1),
         (``Eq.trans,2)]),
       (``FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.single,
        [(``FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.witness,1)]),
       (``FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.pcs,
        [(``FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.single,1)])] do
    let declaration ← getConstInfo name
    let value ← match declaration with
      | .thmInfo info => pure info.value
      | .defnInfo info => pure info.value
      | _ => throwError "lifetime anchor transport is not inspectable"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport value
    for (dependency, expected) in required do
      unless counts.getD dependency 0 = expected do
        throwError "lifetime anchor transport must use {dependency} {expected} time(s), found {counts.getD dependency 0}"
  let preserved ← getConstInfo ``FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.witness_preserved
  liftTermElabM do
    forallTelescope preserved.type fun _ conclusion => do
      let counts := constantCounts conclusion
      unless counts.getD ``And 0 = 6 && counts.getD ``HEq 0 = 2 && counts.getD ``Eq 0 = 5 do
        throwError "helper reanchoring must preserve the seven original candidate/origin/scheduler/work/sample/receipt/claim components"
      unless counts.getD ``FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport.witness 0 ≥ 7 do
        throwError "preservation must refer to the actual transported witness"
