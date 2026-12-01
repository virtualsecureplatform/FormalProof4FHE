module
import all FormalProof4FHE.HasteBoots.NativeGoldPbsDigits
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.Bits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.Bits

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.radix' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.radix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.Conditions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.Conditions

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.loop

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.loop_positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.loop_positive

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.loop_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.loop_bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.radix_large' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.radix_large

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.gold_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.gold_bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.Conditions,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.loop,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.gold_bound]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.loop_positive,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.gold_bound]

namespace NativeGoldPbsDigitsCases
open FormalProof4FHE.HasteBoots.NativeGoldPbsDigits
example : (count 8 2097152 1).map Fin.val = some 8 := by decide +kernel
example : (count 5 2097152 1).map Fin.val = some 13 := by decide +kernel
example : count 0 2097152 1 = none := by decide +kernel
example : count 64 2097152 1 = none := by decide +kernel
example : count 63 2097152 1 = none := by decide +kernel
example : count 8 0 1 = none := by decide +kernel
example : count 8 2097152 0 = none := by decide +kernel
example : count 8 18446744069414584320 1 = none := by decide +kernel
example : loop 2 (by decide) 0 = 0 := by decide +kernel
example : loop 256 (by decide) 255 = 1 ∧ loop 256 (by decide) 256 = 2 := by decide +kernel
end NativeGoldPbsDigitsCases
