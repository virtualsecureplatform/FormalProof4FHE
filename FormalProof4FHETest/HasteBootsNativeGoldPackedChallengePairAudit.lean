module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.select' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.select

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.rows

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.build' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.build

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.challengePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.challengePair

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.select_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.select_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.coefficients

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.rows_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.rows_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.challenge_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.challenge_complete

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

/-- Inspect generated recursion, private algebra helpers and proof fields. -/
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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.rows
    [``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.select]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.build
    [``FormalProof4FHE.HasteBoots.NativeGoldMatrix.checked,
     ``List.flatMap]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.challengePair
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.rows,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.build,
     ``List.mapM]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.rows_value
    [``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights_complete,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.select_value]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.challenge_complete
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.rows_value,
     ``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.mapM_project,
     ``FormalProof4FHE.HasteBoots.NativeGoldMatrix.checked_iff]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.challenge_complete] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,`FormalProof4FHE.HasteBoots.NativeGoldPackedMeaning.pairValue,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches] do
            unless counts.getD forbidden 0 = 0 do
              throwError "native packed endpoint assumes a polynomial, semantic pair equality or security admission"

namespace NativeGoldPackedChallengePairCases
open FormalProof4FHE.HasteBoots
open NativeGoldPackedChallengePair
example : challengePair [] = none := by decide +kernel
example : rows 2 3 = some ([0,0],[0,1]) := by decide +kernel
example : select 2 false [0,1,2] = some [0,2] := by decide +kernel
example : select 2 true [0,1,2] = none := by decide +kernel
example : challengePair [0,2] = some ⟨⟨2,[1,0,0,1]⟩,⟨2,[0,0,0,0]⟩⟩ := by decide +kernel
example : challengePair [1,3] = some ⟨⟨2,[0,0,0,0]⟩,⟨2,[1,0,0,1]⟩⟩ := by decide +kernel
example : challengePair [0,1] = some ⟨⟨2,[1,0,0,0]⟩,⟨2,[0,0,1,0]⟩⟩ := by decide +kernel
example : challengePair [0,0] = some ⟨⟨2,[1,0,1,0]⟩,⟨2,[0,0,0,0]⟩⟩ := by decide +kernel
end NativeGoldPackedChallengePairCases
