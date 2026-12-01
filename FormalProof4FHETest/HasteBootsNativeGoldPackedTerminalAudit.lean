module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.identity

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.check

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.identity_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.identity_iff

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.accepted

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.lane_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.lane_checked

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.identity
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.mul,
     ``FormalProof4FHE.HasteBoots.NativeFieldRepresentation.goldCanonical,
     ``List.zip]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.check
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.evaluate,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.identity]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.accepted
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedExpression.evaluate_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.identity_iff]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.lane_checked
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.accepted,
     ``List.forall₂_iff_get]

namespace NativeGoldRelationCases
open FormalProof4FHE.HasteBoots
open NativeGoldPackedZeroWire (Row Statement First)
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroVerifier (Subclaim)
private def p : NativeFieldRepresentation.GoldWord := 18446744069414584321
private def rowA : Row := ⟨[2,3],by decide⟩
private def rowB : Row := ⟨[5,7],by decide⟩
private def expression : Shape := ⟨1,2,2,⟨[(2,⟨[0,1,0],by decide⟩),(3,⟨[1],by decide⟩)],by decide⟩⟩
private def unitShape : Shape := ⟨1,2,1,⟨[(1,⟨[0],by decide⟩)],by decide⟩⟩
private def pair : NativeGoldCoefficientsQuery.Pair := ⟨⟨2,[1,0,0,1]⟩,⟨2,[0,0,0,0]⟩⟩
private def claim : Subclaim := ⟨[pair],[220,735],[4,5]⟩
example : NativeGoldPackedExpression.evaluate expression [rowA,rowB] = some [55,147] := by decide +kernel
example : NativeGoldPackedExpression.read [rowA,rowB] 1 0 = some 5 := by decide +kernel
example : NativeGoldPackedExpression.product [rowA,rowB] 0 [0,1,0] 2 = some 40 := by decide +kernel
example : NativeGoldPackedExpression.read [rowA,rowB] 2 0 = none := by decide +kernel
example : NativeGoldPackedExpression.evaluate expression [rowA] = none := by decide +kernel
example : NativeGoldPackedExpression.evaluate expression [⟨[2],by decide⟩,rowB] = none := by decide +kernel
example : NativeGoldPackedTerminal.check expression claim [rowA,rowB] = true := by decide +kernel
example : NativeGoldPackedTerminal.check expression {claim with expected := [221,735]} [rowA,rowB] = false := by decide +kernel
example : NativeGoldPackedTerminal.check expression {claim with equality := [4]} [rowA,rowB] = false := by decide +kernel
example : NativeGoldPackedTerminal.check unitShape ⟨[],[p,p+1],[1,1]⟩ [⟨[0,1],by decide⟩] = true := by decide +kernel
private def single : Shape := ⟨1,1,1,⟨[(1,⟨[0],by decide⟩)],by decide⟩⟩
private def zeroClaim : Subclaim := ⟨[],[0],[1]⟩
private def positive : Row := ⟨[1],by decide⟩
private def negative : Row := ⟨[18446744069414584320],by decide⟩
example : NativeFieldRepresentation.goldCanonical (NativeGoldArithmetic.add positive.val[0] negative.val[0]) = 0 := by decide +kernel
example : NativeGoldPackedTerminal.check single zeroClaim [positive] = false := by decide +kernel
example : NativeGoldPackedTerminal.check single zeroClaim [negative] = false := by decide +kernel
example : NativeGoldPackedZeroWire.firstCodec.encode ⟨[⟨[p,p+1],by decide⟩],by decide⟩ ≠
    NativeGoldPackedZeroWire.firstCodec.encode ⟨[⟨[0,1],by decide⟩],by decide⟩ := by decide +kernel
end NativeGoldRelationCases
