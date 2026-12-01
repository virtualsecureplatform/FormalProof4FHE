module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.helperStage' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.helperStage

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.references' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.references

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry_collected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry_collected

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.context

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.assembled

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.runtime_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.runtime_preserved

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry_parameters

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry_roots

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.helper_widths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.helper_widths

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.source_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.source_width

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry_small

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.run_allocated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.run_allocated

open Lean Elab Command Meta

private partial def constantCounts (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constantCounts arg (constantCounts fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constantCounts body (constantCounts type counts)
  | .letE _ type value body _ => constantCounts body (constantCounts value (constantCounts type counts))
  | .mdata _ body | .proj _ _ body => constantCounts body counts
  | _ => counts

run_cmd do
  for theoremName in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.assembled,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry_parameters,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.helper_widths,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry_small,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.run_allocated] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        let mut names : List Name := []
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          names := localDeclaration.userName :: names
          let counts := constantCounts localDeclaration.type
          for forbidden in [``IsPrimitiveRoot, ``Code.minDist,
              ``FormalProof4FHE.HasteBoots.NativeGoldParameterStore.Reachable,
              ``FormalProof4FHE.HasteBoots.AllocatedSourceClaimFraming.RegistrySmall,
              ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches] do
            unless counts.getD forbidden 0 = 0 do
              throwError "lookup context must derive allocation, code and size admissions"
        unless names.contains `bundle && names.contains `stage do
          throwError "lookup context lost its retained role allocation"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.context
  let some value := declaration.value? | throwError "lookup context has no body"
  let counts := constantCounts value
  for projection in [``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.Context.tables,
      ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.Context.parent,
      ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.Context.requests,
      ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.Context.proof,
      ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.Context.lookupFuel,
      ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.Context.equalityFuel,
      ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.Context.scalarFuel,
      ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.Context.fieldFuel,
      ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.Context.workerFuel] do
    unless counts.getD projection 0 > 0 do
      throwError "allocated lookup context lost a runtime field"
  for required in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry,
      ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters] do
    unless counts.getD required 0 = 1 do
      throwError "lookup context must borrow its original ordered source registry and helper"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.run_allocated
  liftTermElabM do
    forallTelescope declaration.type fun _ conclusion => do
      let counts := constantCounts conclusion
      unless counts.getD ``FormalProof4FHE.HasteBoots.AllocatedLookupExecution.program 0 = 1 &&
          counts.getD ``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.program 0 = 2 do
        throwError "allocated execution must preserve the actual native result and complete shared history"
