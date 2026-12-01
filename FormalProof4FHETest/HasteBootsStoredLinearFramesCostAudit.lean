module
import all FormalProof4FHE.HasteBoots.StoredLinearFramesCost
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearFramesCost.label' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearFramesCost.label

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearFramesCost.linearView' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearFramesCost.linearView

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearFramesCost.frameLinear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearFramesCost.frameLinear

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearFramesCost.frameLinear_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearFramesCost.frameLinear_value

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearFramesCost.linear_sources_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearFramesCost.linear_sources_value

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearFramesCost.frameLinear_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearFramesCost.frameLinear_cost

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
  requires ``FormalProof4FHE.HasteBoots.StoredLinearFramesCost.label
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearMessage.label]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearFramesCost.linearView
    [``FormalProof4FHE.HasteBoots.NativeExactCodec.read, ``FormalProof4FHE.HasteBoots.NativeGoldLinearMessage.codec]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearFramesCost.frameLinear
    [``FormalProof4FHE.HasteBoots.BytePrefixMatchCost.equal, ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.decode]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearFramesCost.frameLinear_value
    [``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.decode_value]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearFramesCost.linear_sources_value
    [``FormalProof4FHE.HasteBoots.StoredLinearFramesCost.frameLinear_value, ``FormalProof4FHE.HasteBoots.NativeRootInputView.frameSources]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearFramesCost.frameLinear_cost
    [``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.decode_cost]
