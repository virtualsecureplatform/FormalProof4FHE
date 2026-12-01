module
import all FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperTerminals
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperTerminals.Recovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperTerminals.Recovered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperTerminals.checked_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperTerminals.checked_terminal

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperTerminals.Recovered
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.Terminal, ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.context, ``FormalProof4FHE.HasteBoots.NativeFieldWire.goldExtensionValue]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperTerminals.checked_terminal
    [``FormalProof4FHE.HasteBoots.OpeningReceiptProofSource.helper_execution, ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.helpers_origin, ``FormalProof4FHE.HasteBoots.LookupHelperClaimMeaning.native_body, ``FormalProof4FHE.HasteBoots.NativeSharedLookupHelpers.completed_geometry, ``FormalProof4FHE.HasteBoots.LookupHelperClaimMeaning.checked_receipt, ``FormalProof4FHE.HasteBoots.NativeGoldCoefficientsQuery.coefficientsQuery_success, ``FormalProof4FHE.HasteBoots.SingleHelperNativeValue.matched_value, ``FormalProof4FHE.HasteBoots.LookupHelperClaimMeaning.checked_helper]
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperTerminals.checked_terminal
  liftTermElabM do
    forallTelescope declaration.type fun arguments _ => do
      for argument in arguments do
        let fields := constants (← argument.fvarId!.getDecl).type
        for forbidden in [`FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.Terminal,
            `FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperTerminals.Recovered,
            `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Accepted,
            `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed,
            `FormalProof4FHE.HasteBoots.SingleOpeningCausalCoverage.FalseClaim,
            `FormalProof4FHE.HasteBoots.AcceptedSingleProgramCoverage.Covered,
            `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `Polynomial, `MvPolynomial] do
          unless fields.getD forbidden 0 = 0 do
            throwError "actual helper terminal recovery must derive original packet and guard meaning"

noncomputable section
namespace OriginalHelperTerminalCases
open FormalProof4FHE.HasteBoots
/-- An absent original root cannot be replaced by a same-looking receipt. -/
example {Memory : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (stage : ClassicalGoldRoleBundle.Stage)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (lookup : NativeGoldLookupVerification.Prepared Memory) (checked : NativeSharedLookupGuard.Checked)
    (missing : ctx.proof.roots.val[checked.ordinal]? = none) :
    ¬OriginalGoldLookupHelperTerminals.Recovered bundle stage ctx lookup checked := by
  rintro ⟨receipt,_,_,root,_⟩
  rw [missing] at root
  cases root
/-- The original opening ordinal remains mandatory too. -/
example {Memory : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (stage : ClassicalGoldRoleBundle.Stage)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (lookup : NativeGoldLookupVerification.Prepared Memory) (checked : NativeSharedLookupGuard.Checked)
    (missing : ctx.proof.helperOpenings.val[checked.ordinal]? = none) :
    ¬OriginalGoldLookupHelperTerminals.Recovered bundle stage ctx lookup checked := by
  rintro ⟨receipt,_,_,_,opening,_⟩
  rw [missing] at opening
  cases opening
end OriginalHelperTerminalCases
end
