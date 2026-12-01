module
import all FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues
import all FormalProof4FHETest.HasteBootsSmoke
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.columns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.columns

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.SourceCovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.SourceCovered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.source

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.helper_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.helper_value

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.columns
    [``FormalProof4FHE.HasteBoots.LookupScalarTrace.origin_unique, ``FormalProof4FHE.HasteBoots.LookupOriginalSlots.Slots.ordered, ``FormalProof4FHE.HasteBoots.LookupIdentityView.View.checkedAt, ``FormalProof4FHE.HasteBoots.LookupIdentityView.View.inputsEq]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.SourceCovered
    [``FormalProof4FHE.HasteBoots.NativeDeferredBatchVerification.Progress.receipts, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Covered, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.Terminal, ``FormalProof4FHE.HasteBoots.NativeSharedLookupProofData.Proof.sources, ``FormalProof4FHE.HasteBoots.LookupOriginalSlots.Slots.slot]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.source
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.columns, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.padding_eq_one, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.source_rows, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sourceScalar_eq_original, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.point_values, ``FormalProof4FHE.HasteBoots.NativeSharedLookupGuard.guard_spec, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.Terminal.projected, ``FormalProof4FHE.HasteBoots.NativeGoldScalarQueryMeaning.scalarQuery_project_value, ``FormalProof4FHE.HasteBoots.LookupTerminalDecoding.fullPoint_ofFn]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.helper_value
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.sum_terminal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.claim_value, ``FormalProof4FHE.HasteBoots.SingleHelperNativeValue.matched_value, ``FormalProof4FHE.HasteBoots.ScalarLookupExpression.sum_terminal]
  for name in [``FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.columns, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.source, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.helper_value] do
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

namespace FormalProof4FHE.HasteBoots.OriginalJobValueCases
open ClassicalGoldRoleBundle (Bundle Stage)
noncomputable section
variable {A Memory : Type} (bundle : Bundle) (stage : Stage)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (world : InputIndexedOracle.World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (after : NativeDeferredBatchVerification.Progress Memory)
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world lookup.body)
    (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index)
    (program : OracleProgram.Program A) (dummy : NativeRootMessage.Digest)
    (column : Fin (origin.ready.jobs.get index).tag.request.columns)

-- A selected original source slot must retain its literal raw row getter.
example (missing : ctx.proof.sources.val[(job.slots.slot column).val]? = none) :
    ¬ OriginalGoldLookupJobValues.SourceCovered bundle stage ctx world lookup after origin index job program dummy column := by
  rintro ⟨receipt,_,_,_,terminal,_,_,row,_⟩
  rw [missing] at row
  contradiction

-- A receipt for a different root cannot replace the original selected source.
example (different : ∀ receipt ∈ after.receipts,
    receipt.call.oracle.root ≠ (ctx.registry.val.get (job.slots.slot column)).root) :
    ¬ OriginalGoldLookupJobValues.SourceCovered bundle stage ctx world lookup after origin index job program dummy column := by
  rintro ⟨receipt,member,_,root,_⟩
  exact different receipt member root

end
end FormalProof4FHE.HasteBoots.OriginalJobValueCases
