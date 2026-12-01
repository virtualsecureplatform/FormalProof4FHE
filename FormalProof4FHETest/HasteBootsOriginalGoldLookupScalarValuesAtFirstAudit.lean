module
import all FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.OutcomeAtFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.OutcomeAtFirst

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.VerifiedAtFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.VerifiedAtFirst

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.verified_upgrade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.verified_upgrade

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.upgrade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.upgrade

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.OutcomeAtFirst
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar, ``FormalProof4FHE.HasteBoots.ExtensionQuery.evaluate, ``FormalProof4FHE.HasteBoots.OracleProgram.runPrefix, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Covered]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.VerifiedAtFirst
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.Terminal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.ScalarOutcome, ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.OutcomeAtFirst]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.verified_upgrade
    [``FormalProof4FHE.HasteBoots.GoldContextCollision.context_run, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.RegistryDecoderCut, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Verified]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.RegistryDecoderCut, ``FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, ``FormalProof4FHE.HasteBoots.LookupExecutionJob.Job, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.VerifiedAtFirst]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.upgrade
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.verified_upgrade, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Values]
  let verified ← body ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.VerifiedAtFirst
  liftTermElabM do
    lambdaTelescope verified fun _ expression => do
      let expression ← whnf expression
      unless expression.isAppOfArity ``Exists 2 do
        throwError "one terminal owner must be chosen before quantifying over first-read cuts"

noncomputable section
namespace CausalValueShapeCases
open FormalProof4FHE.HasteBoots
open ClassicalGoldRoleBundle (Bundle Stage parameters)
private theorem point_length {A Memory : Type} (bundle : Bundle) (stage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original stage) (program : OracleProgram.Program A)
    (world : InputIndexedOracle.World) (dummy : NativeRootMessage.Digest)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (lookup : NativeGoldLookupVerification.Prepared Memory) (after : NativeDeferredBatchVerification.Progress Memory)
    (slot : Fin ctx.registry.val.length) (row : List NativeFieldRepresentation.GoldWord)
    (verified : OriginalGoldLookupScalarValuesAtFirst.VerifiedAtFirst bundle stage original program world dummy ctx lookup after slot row) :
    lookup.body.terminal.point.length = 2+(parameters bundle stage).numVariables.val := by
  obtain ⟨receipt,_,_,_,terminal,pointEq,_,_,_,_,_⟩ := verified
  have length := NativeScalarQueryShape.checked_length _ _ _ (NativeGoldScalarQuery.scalarQuery_checked _ _ _ _ terminal.built)
  rw [pointEq] at length
  exact length.symm
/-- Empty reader lists do not erase the actual full-history terminal obligations. -/
example {A Memory : Type} (bundle : Bundle) (program : OracleProgram.Program A)
    (world : InputIndexedOracle.World) (dummy : NativeRootMessage.Digest)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (lookup : NativeGoldLookupVerification.Prepared Memory) (after : NativeDeferredBatchVerification.Progress Memory)
    (slot : Fin ctx.registry.val.length) (row : List NativeFieldRepresentation.GoldWord)
    (malformed : lookup.body.terminal.point.length = 20) :
    lookup.body.machine.completed = [] →
      ¬OriginalGoldLookupScalarValuesAtFirst.VerifiedAtFirst bundle .coefficients (Or.inl rfl) program world dummy ctx lookup after slot row := by
  intro _ verified
  have length := point_length bundle .coefficients (Or.inl rfl) program world dummy ctx lookup after slot row verified
  rw [(ClassicalGoldRoleBundle.stage_geometry bundle .coefficients).1] at length
  change lookup.body.terminal.point.length = 21 at length
  omega
example {A Memory : Type} (bundle : Bundle) (program : OracleProgram.Program A)
    (world : InputIndexedOracle.World) (dummy : NativeRootMessage.Digest)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (lookup : NativeGoldLookupVerification.Prepared Memory) (after : NativeDeferredBatchVerification.Progress Memory)
    (slot : Fin ctx.registry.val.length) (row : List NativeFieldRepresentation.GoldWord)
    (malformed : lookup.body.terminal.point.length = 10) :
    lookup.body.machine.completed = [] →
      ¬OriginalGoldLookupScalarValuesAtFirst.VerifiedAtFirst bundle .finalCoefficients (Or.inr rfl) program world dummy ctx lookup after slot row := by
  intro _ verified
  have length := point_length bundle .finalCoefficients (Or.inr rfl) program world dummy ctx lookup after slot row verified
  rw [(ClassicalGoldRoleBundle.stage_geometry bundle .finalCoefficients).1] at length
  change lookup.body.terminal.point.length = 11 at length
  omega
end CausalValueShapeCases

end
