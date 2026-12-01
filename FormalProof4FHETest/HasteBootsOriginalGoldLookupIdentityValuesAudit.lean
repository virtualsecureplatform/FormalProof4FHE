module
import all FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues
import all FormalProof4FHETest.HasteBootsSmoke
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.Covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.Covered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.partial_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.partial_terminal

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.full_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.full_terminal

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.Covered
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.SourceCovered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.HelperCovered]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.partial_terminal
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.source, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.helper_value, ``FormalProof4FHE.HasteBoots.LookupTerminalDecoding.produced_vector, ``FormalProof4FHE.HasteBoots.LookupTerminalDecoding.checked_decodes, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.claim_value, ``FormalProof4FHE.HasteBoots.ScalarLookupExpression.packed_partial_terminal, ``FormalProof4FHE.HasteBoots.LookupSourceFlattening.sourceTruth_eq_evaluate]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.full_terminal
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.source, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.helper_value, ``FormalProof4FHE.HasteBoots.LookupTerminalDecoding.produced_vector, ``FormalProof4FHE.HasteBoots.LookupTerminalDecoding.checked_decodes, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.claim_value, ``FormalProof4FHE.HasteBoots.LookupIdentityView.View.dimension, ``FormalProof4FHE.HasteBoots.ScalarLookupExpression.packed_full_terminal, ``FormalProof4FHE.HasteBoots.LookupSourceFlattening.sourceTruth_eq_evaluate]
  for name in [``FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.partial_terminal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.full_terminal] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          let counts := constants localDeclaration.type
          for forbidden in [`Polynomial, `MvPolynomial,
              `FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Rounds,
              `FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Reader,
              `FormalProof4FHE.HasteBoots.NativeScalarBatchRoundMeaning.RoundMeaning,
              `FormalProof4FHE.HasteBoots.NativeScalarBatchHistory.Chain,
              `FormalProof4FHE.HasteBoots.ScalarCompletedOrigin.Produced,
              `FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.Wrong,
              `FormalProof4FHE.HasteBoots.LookupIdentityCausalReduction.Wrong] do
            unless counts.getD forbidden 0 = 0 do
              throwError "original values must derive decoder, terminal and round evidence"
          for forbidden in [`terminal, `truthful, `truth, `point, `polynomial, `tables, `info, `message, `width, `count, `decoded] do
            if localDeclaration.userName == forbidden then
              throwError "original values must recover {forbidden}"
        let counts := constants conclusion
        for forbidden in [`FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.Wrong,
            `FormalProof4FHE.HasteBoots.LookupIdentityCausalReduction.Wrong] do
          unless counts.getD forbidden 0 = 0 do
            throwError "original PCS coverage must replace the abstract wrong-opening alternative"

namespace FormalProof4FHE.HasteBoots.NativeScalarReceiptCases
open HasteBootsSmoke.GoldQueryProjectionSmoke
noncomputable section

-- The actual native post-map can discard a nonzero fourth lane. The two raw
-- source rows remain distinct even though their projected values are identical.
example : input ≠ input.take 3 ++ [word 0] ∧
    NativeGoldPostMap.project 4 (some projection) input =
      NativeGoldPostMap.project 4 (some projection) (input.take 3 ++ [word 0]) := by decide +kernel

-- Omitting the actual post-map changes acceptance for that same raw row.
example : NativeGoldPostMap.project 4 none input = none ∧
    (NativeGoldPostMap.project 4 (some projection) input).isSome = true := by decide +kernel

-- Native guards preserve both repeated source occurrences and lazy helper
-- words; the scalar-value bridge may not canonicalize their bytes.
example : (NativeSharedLookupGuard.guard HasteBootsSmoke.SharedLookupGuardSmoke.data
      HasteBootsSmoke.SharedLookupGuardSmoke.aliasClaims 1 4).map
    (fun result => result.checked.map (fun checked =>
      (checked.request.sourceSlots,(List.ofFn checked.sumClaim.expected).map Fin.val))) =
    some [([1,0,1],[18446744069414584338,19,23]),([1,0,1],[29,31,37]),([0],[41,43,47])] := by decide +kernel

end
end FormalProof4FHE.HasteBoots.NativeScalarReceiptCases
