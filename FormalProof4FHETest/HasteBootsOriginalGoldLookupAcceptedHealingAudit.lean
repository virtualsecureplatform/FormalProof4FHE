module
import all FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing
import all FormalProof4FHETest.HasteBootsScalarSourceSmoke
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.sum_root_or_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.sum_root_or_covered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.partial_root_or_wrong' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.partial_root_or_wrong

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.full_root_or_wrong' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.full_root_or_wrong

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.Consequences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.Consequences

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.consequences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.consequences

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.sum_root_or_covered
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.sum_terminal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.sum_false_to_true]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.partial_root_or_wrong
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.partial_terminal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.partial_false_to_true]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.full_root_or_wrong
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.full_terminal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.full_false_to_true]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.Consequences
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sumPolynomial, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.partialPolynomial, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.fullPolynomial, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.HelperCovered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.Wrong, ``FormalProof4FHE.HasteBoots.NativeGoldInterpolationPolynomial.polynomial, ``FormalProof4FHE.HasteBoots.ScalarNativeSourceHealing.truth]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.consequences
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.sum_root_or_covered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.partial_root_or_wrong, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.full_root_or_wrong]
  for name in [``FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.sum_root_or_covered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.partial_root_or_wrong, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.full_root_or_wrong, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.consequences] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          let counts := constants localDeclaration.type
          for forbidden in [`Polynomial, `MvPolynomial,
              `FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Rounds,
              `FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Reader,
              `FormalProof4FHE.HasteBoots.NativeScalarBatchRoundMeaning.RoundMeaning,
              `FormalProof4FHE.HasteBoots.NativeScalarBatchHistory.Chain,
              `FormalProof4FHE.HasteBoots.ScalarCompletedOrigin.Produced] do
            unless counts.getD forbidden 0 = 0 do
              throwError "native terminal reduction must recover its round evidence"
          for forbidden in [`terminal, `truthful, `truth, `point, `polynomial, `tables, `info, `message, `width, `count] do
            if localDeclaration.userName == forbidden then
              throwError "native terminal reduction must recover {forbidden}"

namespace FormalProof4FHE.HasteBoots.ScalarOpeningLossCases
noncomputable section
-- A nonzero fourth source lane can disappear at one scalar point. Scalar truth
-- must not be used to assert equality of the complete original coefficient row.
example : ExtensionQuery.evaluate 2 (fun _ => (0 : ℚ))
    (ScalarPublicSourceModel.packed (F := ℚ) (K := ℚ) (d := 3) (padding := 1) (c := 2) (row := 0) rfl ScalarSourceSmoke.padded) = 0 := by
  let cell : MatrixFold.Cube (2+0) := (false,false,())
  have address := LookupSourceFlattening.flatten_address (d := 3) (padding := 1) (c := 2) (row := 0) rfl cell
  have lane : ((ExtensionQuery.nativeLanes (d := 3) (padding := 1) (c := 2) rfl).symm
      (LookupSourceFlattening.split cell).1).val = 0 := by
    change 0 = _ + 4*0 at address
    omega
  have value : ScalarPublicSourceModel.packed (F := ℚ) (K := ℚ) (d := 3) (padding := 1) (c := 2) (row := 0) rfl ScalarSourceSmoke.padded cell = 0 := by
    change (algebraMap ℚ ℚ) (if ((ExtensionQuery.nativeLanes (d := 3) (padding := 1) (c := 2) rfl).symm
      (LookupSourceFlattening.split cell).1).val = 3 then 9 else 0) = 0
    rw [lane]
    norm_num
  simpa only [ExtensionQuery.evaluate,zero_mul,sub_zero,one_mul,add_zero] using value

example : ScalarSourceSmoke.padded () ≠ (fun _ => (0 : ℚ)) := by
  intro equal
  have lane := congrFun equal ⟨3,by decide⟩
  norm_num [ScalarSourceSmoke.padded] at lane
end
end FormalProof4FHE.HasteBoots.ScalarOpeningLossCases
