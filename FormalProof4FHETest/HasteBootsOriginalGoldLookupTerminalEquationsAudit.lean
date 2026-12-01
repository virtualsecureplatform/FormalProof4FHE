module
import all FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations
import all FormalProof4FHETest.HasteBootsSmoke
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.claim_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.claim_value

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.HelperCovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.HelperCovered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.sum_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.sum_terminal

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.Wrong' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.Wrong

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.partial_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.partial_terminal

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.full_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.full_terminal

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.claim_value
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.output, ``FormalProof4FHE.HasteBoots.ScalarChainHealing.value]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.HelperCovered
    [``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.Progress.receipts, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Covered, ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.context, ``FormalProof4FHE.HasteBoots.NativeSharedLookupProofData.Proof.roots, ``FormalProof4FHE.HasteBoots.NativeSharedLookupProofData.Proof.helperOpenings]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.sum_terminal
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.helperRoot_original, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.helperScalar_eq_original, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.helper_rows, ``FormalProof4FHE.HasteBoots.NativeSharedLookupGuard.guard_spec, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.claim_value, ``FormalProof4FHE.HasteBoots.ScalarLookupExpression.sum_terminal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.ValuesAtFirst]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.Wrong
    [``FormalProof4FHE.HasteBoots.LookupIdentityCausalReduction.Wrong, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sourceAt, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.helperAt, ``FormalProof4FHE.HasteBoots.LookupOriginalSlots.Slots.slot]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.partial_terminal
    [``FormalProof4FHE.HasteBoots.LookupNativeTerminal.partial_or_wrong, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.claim_value, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sourceAt, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.helperAt]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.full_terminal
    [``FormalProof4FHE.HasteBoots.LookupNativeTerminal.full_or_wrong, ``FormalProof4FHE.HasteBoots.LookupIdentityView.View.dimension, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.claim_value, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sourceAt, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.helperAt]
  for name in [``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.claim_value, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.sum_terminal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.partial_terminal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.full_terminal] do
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

namespace FormalProof4FHE.HasteBoots.OriginalTerminalEquationCases
open ClassicalGoldRoleBundle (Bundle Stage)
noncomputable section
variable {A Memory : Type} (bundle : Bundle) (stage : Stage)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (world : InputIndexedOracle.World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world lookup.body)
    (index : Fin origin.ready.jobs.length) (program : OracleProgram.Program A) (dummy : NativeRootMessage.Digest)

-- Coverage must retain the actual ordered receipt, not merely a matching root.
example (missing : lookup.helpers.receipts[index.val]? = none) :
    ¬ OriginalGoldLookupTerminalEquations.HelperCovered bundle stage ctx world lookup origin index program dummy := by
  rintro ⟨receipt,atReceipt,_⟩
  rw [missing] at atReceipt
  contradiction

-- Missing original root or opening slots cannot acquire a later receipt witness.
example (missing : ctx.proof.roots.val[index.val]? = none) :
    ¬ OriginalGoldLookupTerminalEquations.HelperCovered bundle stage ctx world lookup origin index program dummy := by
  rintro ⟨receipt,_,_,root,_⟩
  rw [missing] at root
  contradiction
example (missing : ctx.proof.helperOpenings.val[index.val]? = none) :
    ¬ OriginalGoldLookupTerminalEquations.HelperCovered bundle stage ctx world lookup origin index program dummy := by
  rintro ⟨receipt,_,_,_,opening,_⟩
  rw [missing] at opening
  contradiction

end
end FormalProof4FHE.HasteBoots.OriginalTerminalEquationCases
