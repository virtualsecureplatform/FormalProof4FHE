module
import all FormalProof4FHE.HasteBoots.StoredLinearMessageCost
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.Stored' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.Stored

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.view' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.view

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.read

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.read_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.read_value

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.read_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.read_size

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.read_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.read_cost

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.encode' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.encode

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.encode_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.encode_value

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.encode_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.encode_cost

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.parse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.parse

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.parse_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.parse_cost

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.parse_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.parse_size

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.decode

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.decode_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.decode_value

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.decode_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.decode_cost

/-- info: 'FormalProof4FHE.HasteBoots.StoredLinearMessageCost.Stored.mk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.StoredLinearMessageCost.Stored.mk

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
  requires ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.view
    [``FormalProof4FHE.HasteBoots.StoredSourceVectorReadCost.view, ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.Stored.relations]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.read
    [``FormalProof4FHE.HasteBoots.StoredSourceVectorReadCost.read, ``FormalProof4FHE.HasteBoots.StoredLinearRelationsCost.read]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.read_value
    [``FormalProof4FHE.HasteBoots.StoredSourceVectorReadCost.read_value, ``FormalProof4FHE.HasteBoots.StoredLinearRelationsCost.read_value]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.read_size
    [``FormalProof4FHE.HasteBoots.StoredSourceVectorReadCost.read_size, ``FormalProof4FHE.HasteBoots.StoredLinearRelationsCost.read_size]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.read_cost
    [``FormalProof4FHE.HasteBoots.StoredSourceVectorReadCost.read_cost, ``FormalProof4FHE.HasteBoots.StoredLinearRelationsCost.read_cost]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.encode
    [``FormalProof4FHE.HasteBoots.StoredSourceVectorCost.encode, ``FormalProof4FHE.HasteBoots.StoredLinearRelationsCost.encode, ``FormalProof4FHE.HasteBoots.RowEncodingCost.append]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.encode_value
    [``FormalProof4FHE.HasteBoots.StoredSourceVectorCost.encode_value, ``FormalProof4FHE.HasteBoots.StoredLinearRelationsCost.encode_value]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.encode_cost
    [``FormalProof4FHE.HasteBoots.StoredSourceVectorCost.encode_cost, ``FormalProof4FHE.HasteBoots.StoredLinearRelationsCost.encode_cost]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.parse
    [``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.read]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.decode
    [``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.parse, ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.encode, ``FormalProof4FHE.HasteBoots.BytePrefixMatchCost.equal]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.decode_value
    [``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.read_value, ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.encode_value, ``FormalProof4FHE.HasteBoots.BytePrefixMatchCost.equal_value]
  requires ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.decode_cost
    [``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.parse_cost, ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.parse_size, ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.encode_cost, ``FormalProof4FHE.HasteBoots.BytePrefixMatchCost.equal_cost]
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.StoredLinearMessageCost.Stored.mk
  let counts := constants declaration.type
  unless counts.getD ``FormalProof4FHE.HasteBoots.StoredSourceVectorReadCost.Sources 0 == 1 &&
      counts.getD ``FormalProof4FHE.HasteBoots.StoredLinearRelationsCost.Relations 0 == 1 do
    throwError "stored linear messages must retain raw sources and the complete relation suffix"
