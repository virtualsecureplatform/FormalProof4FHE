module
import all FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Covered

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Outcome

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Verified

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Values

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.checked_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.checked_value

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.all_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.all_values

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.radix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.radix

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.OutcomeAtCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.OutcomeAtCut

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.VerifiedAtFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.VerifiedAtFirst

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.verified_upgrade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.verified_upgrade

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.ValuesAtFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.ValuesAtFirst

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.upgrade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.upgrade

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Covered
    [``FormalProof4FHE.HasteBoots.AcceptedSingleProgramCoverage.Covered, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.actualOrigin, ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Outcome
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.scalar, ``FormalProof4FHE.HasteBoots.ExtensionQuery.evaluate, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Covered]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Verified
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.Terminal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Outcome]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Values
    [``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Verified]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.checked_value
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperTerminals.checked_terminal, ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.helpers_receipts, ``FormalProof4FHE.HasteBoots.NativeGoldPcsProgram.completed_origin, ``FormalProof4FHE.HasteBoots.HelperOpeningLifetimeWitness.accepted, ``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.program_helpers, ``FormalProof4FHE.HasteBoots.SingleOpeningSamplingReceipt.ofPreparation, ``FormalProof4FHE.HasteBoots.SingleOpeningPreparedChallenge.prepared_link, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.terminal_truth_or_covered]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.all_values
    [``FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.completed, ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_width, ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_arity, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.checked_value]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.radix
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small_bounded, ``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.linear, ``FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead.lookup_log, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.all_values]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.OutcomeAtCut
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.scalar, ``FormalProof4FHE.HasteBoots.OracleProgram.runPrefix, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Covered]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.VerifiedAtFirst
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.Terminal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Outcome, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.OutcomeAtCut, ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.verified_upgrade
    [``FormalProof4FHE.HasteBoots.GoldContextCollision.context_run, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.scalar_at_cut, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Verified]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.ValuesAtFirst
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.DecoderCuts, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.VerifiedAtFirst]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.upgrade
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.verified_upgrade, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Values]
  let verified ← body ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.VerifiedAtFirst
  liftTermElabM do
    lambdaTelescope verified fun _ expression => do
      let expression ← whnf expression
      unless expression.isAppOfArity ``Exists 2 do
        throwError "one original helper receipt must be selected before quantifying over causal first-read cuts"

noncomputable section
namespace HelperValueShapeCases
open FormalProof4FHE.HasteBoots
open ClassicalGoldRoleBundle (Bundle Stage parameters)
private theorem point_length {A Memory : Type} (bundle : Bundle) (stage : Stage)
    (helper : ClassicalGoldRoleBundle.roleIndex stage = 1 ∨ ClassicalGoldRoleBundle.roleIndex stage = 3)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (world : InputIndexedOracle.World) (lookup : NativeGoldLookupVerification.Prepared Memory) (program : OracleProgram.Program A)
    (dummy : NativeRootMessage.Digest) (checked : NativeSharedLookupGuard.Checked)
    (verified : OriginalGoldLookupHelperValues.VerifiedAtFirst bundle stage helper ctx world lookup program dummy checked) :
    lookup.body.terminal.point.length = (parameters bundle stage).numVariables.val := by
  obtain ⟨receipt,_,_,_,_,terminal,point,_,_,_,_⟩ := verified
  have length := congrArg List.length point
  simpa only [List.length_ofFn] using length.symm
/-- Empty completed-reader lists do not erase the actual native terminal. -/
example {A Memory : Type} (bundle : Bundle)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (world : InputIndexedOracle.World) (lookup : NativeGoldLookupVerification.Prepared Memory) (program : OracleProgram.Program A)
    (dummy : NativeRootMessage.Digest) (checked : NativeSharedLookupGuard.Checked) (short : lookup.body.terminal.point.length = 20) :
    lookup.body.machine.completed = [] →
      ¬OriginalGoldLookupHelperValues.VerifiedAtFirst bundle .helper (Or.inl rfl) ctx world lookup program dummy checked := by
  intro _ verified
  have length := point_length bundle .helper (Or.inl rfl) ctx world lookup program dummy checked verified
  have arityBound := (ClassicalGoldRoleBundle.stage_geometry bundle .helper).1
  change (parameters bundle .helper).numVariables.val = 21 at arityBound
  omega
example {A Memory : Type} (bundle : Bundle)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (world : InputIndexedOracle.World) (lookup : NativeGoldLookupVerification.Prepared Memory) (program : OracleProgram.Program A)
    (dummy : NativeRootMessage.Digest) (checked : NativeSharedLookupGuard.Checked) (short : lookup.body.terminal.point.length = 10) :
    lookup.body.machine.completed = [] →
      ¬OriginalGoldLookupHelperValues.VerifiedAtFirst bundle .finalHelper (Or.inr rfl) ctx world lookup program dummy checked := by
  intro _ verified
  have length := point_length bundle .finalHelper (Or.inr rfl) ctx world lookup program dummy checked verified
  have arityBound := (ClassicalGoldRoleBundle.stage_geometry bundle .finalHelper).1
  change (parameters bundle .finalHelper).numVariables.val = 11 at arityBound
  omega
/-- Coverage cannot substitute a different quota even if hash outputs coincide. -/
example {A : Type} (bundle : Bundle) (runtime : NativeGoldPcsExecution.Context) (program : OracleProgram.Program A)
    (world : InputIndexedOracle.World) (dummy : NativeRootMessage.Digest) (changed : runtime.parameters.queries.val = 0) :
    ¬OriginalGoldLookupHelperValues.Covered bundle .helper program world dummy runtime := by
  rintro ⟨same,_⟩
  have equal := congrArg (fun pp : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored => pp.queries.val) same
  have admitted := (ClassicalGoldRoleBundle.stage_geometry bundle .helper).2.2.2
  omega
/-- An empty checked list still retains the complete original helper parameters. -/
example {A Memory : Type} (bundle : Bundle)
    (ctx : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (world : InputIndexedOracle.World) (lookup : NativeGoldLookupVerification.Prepared Memory) (program : OracleProgram.Program A)
    (dummy : NativeRootMessage.Digest) (changed : ctx.helper.queries.val = 0) :
    lookup.body.terminal.checked = [] →
      ¬OriginalGoldLookupHelperValues.Values bundle .helper (Or.inl rfl) ctx world lookup program dummy := by
  intro _ values
  have equal := congrArg (fun pp : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored => pp.queries.val) values.1
  have admitted := (ClassicalGoldRoleBundle.stage_geometry bundle .helper).2.2.2
  omega
end HelperValueShapeCases
end
