module
import all FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.partial_root_or_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.partial_root_or_covered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.full_root_or_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.full_root_or_covered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.Consequences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.Consequences

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.consequences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.consequences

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.partial_root_or_covered
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.partial_terminal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.partial_false_to_true]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.full_root_or_covered
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.full_terminal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.full_false_to_true]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.Consequences
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sumPolynomial, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.partialPolynomial, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.fullPolynomial, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.HelperCovered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.Covered, ``FormalProof4FHE.HasteBoots.NativeGoldInterpolationPolynomial.polynomial, ``FormalProof4FHE.HasteBoots.ScalarNativeSourceHealing.truth]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.consequences
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.sum_root_or_covered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.partial_root_or_covered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.full_root_or_covered]
  for name in [``FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.partial_root_or_covered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.full_root_or_covered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.consequences] do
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
