module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedChecks
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.boundary' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.boundary

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.checkFirst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.checkFirst

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.adjacent

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.checkRound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.checkRound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.boundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.boundary_iff

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.checkRound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.checkRound_iff

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.first_checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.first_checked

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.round_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.round_polynomial

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.first_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.first_contract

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
  | _ => throwError "packed native declaration has no inspectable body"

private def requires (name : Name) (dependencies : List Name) : CommandElabM Unit := do
  let mut counts := constants (← body name)
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := []
  while !pending.isEmpty do
    let some helper := pending.head? | break
    pending := pending.tail!
    if name.isPrefixOf helper && helper != name && !visited.contains helper then
      visited := helper :: visited
      let added := constants (← body helper)
      for (dependency, count) in added.toList do
        counts := counts.insert dependency (counts.getD dependency 0 + count)
        pending := dependency :: pending
  for dependency in dependencies do
    unless counts.getD dependency 0 > 0 do
      throwError "{name} must derive its result through {dependency}"

run_cmd do
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.checkFirst
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validate,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.boundary]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.adjacent
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.add,
     ``FormalProof4FHE.HasteBoots.NativeFieldRepresentation.goldCanonical]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.checkRound
    [``List.range,
     ``List.all,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.adjacent]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.round_polynomial
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.interpolation_capacity,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validated_degree,
     ``FormalProof4FHE.HasteBoots.NativePackedInterpolation.checks_iff,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.checkRound_iff]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.first_contract
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.first_checked,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.boundary_iff,
     ``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.polynomial_degree,
     ``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.polynomial_node]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.first_contract, ``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.round_polynomial] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,`FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches] do
            unless counts.getD forbidden 0 = 0 do
              throwError "packed native boundary assumes an independent polynomial or security certificate"

namespace NativeGoldPackedChecksCases
open FormalProof4FHE.HasteBoots
open NativeGoldPackedChecks
open NativeGoldPackedZeroWire (Row First)
open NativeFieldRepresentation (GoldWord)
private def original : NativeGoldPackedShape.Shape := ⟨2,4,2,⟨[(1,⟨[0,1],by decide⟩)],by decide⟩⟩
private def four (row : Row) : First := ⟨List.replicate 4 row,by simp only [List.length_replicate]; decide⟩
private def lazyZero : GoldWord := ⟨NativeFields.goldilocksModulus,by decide⟩
private def nonzeroTail : Row := ⟨List.replicate 14 0 ++ [1],by decide⟩
private def lazyBoundary : Row := ⟨lazyZero :: (List.replicate 13 0 ++ [1]),by decide⟩
private def badBoundary : Row := ⟨List.replicate 7 0 ++ [1] ++ List.replicate 7 0,by decide⟩
example : checkFirst original (four nonzeroTail) = true := by decide +kernel
example : checkFirst original (four lazyBoundary) = true := by decide +kernel
example : checkFirst original (four badBoundary) = false := by decide +kernel
example : checkFirst original (four ⟨List.replicate 7 0,by decide⟩) = false := by decide +kernel
example : checkFirst original ⟨[nonzeroTail,nonzeroTail,nonzeroTail],by decide⟩ = false := by decide +kernel
example : checkRound 4 ⟨[lazyZero,1,0,0,0,0,0,0],by decide⟩ ⟨[1,0,0,0],by decide⟩ = true := by decide +kernel
example : checkRound 4 ⟨List.replicate 7 0,by decide⟩ ⟨List.replicate 4 0,by decide⟩ = false := by decide +kernel
example : checkRound 4 ⟨List.replicate 8 0,by decide⟩ ⟨List.replicate 3 0,by decide⟩ = false := by decide +kernel
end NativeGoldPackedChecksCases
