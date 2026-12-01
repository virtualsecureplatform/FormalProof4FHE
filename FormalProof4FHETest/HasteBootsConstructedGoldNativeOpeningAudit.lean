module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.context

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.runtime_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.runtime_preserved

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.target

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.geometry

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.radius_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.radius_small

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.loss_eq_opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.loss_eq_opening

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.loss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.loss_le

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.accepted_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.accepted_view

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.publicCube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.publicCube

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.publicCube_eq_analysis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.publicCube_eq_analysis

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.batch_source_eq_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.batch_source_eq_public

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.PublicWrong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.PublicWrong

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.public_wrong_implies_falseClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.public_wrong_implies_falseClaim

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
  for theoremName in
      [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.geometry,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.radius_small,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.loss_eq_opening,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.loss_le,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.accepted_view,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.publicCube_eq_analysis,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.batch_source_eq_public,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.public_wrong_implies_falseClaim] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        let mut names : List Name := []
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          names := localDeclaration.userName :: names
          let counts := constantCounts localDeclaration.type
          for forbidden in [``prEvent, ``IsPrimitiveRoot, ``Code.minDist,
              ``FormalProof4FHE.HasteBoots.CacheBackedCodeOrigin.Origin,
              ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches,
              ``FormalProof4FHE.HasteBoots.GoldHistorySourceTable.Geometry,
              ``FormalProof4FHE.HasteBoots.NativeGoldBatchFieldProximity.loss,
              ``FormalProof4FHE.HasteBoots.NativeGoldBatchProfileColumnExposure.loss,
              ``FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.opening] do
            unless counts.getD forbidden 0 = 0 do
              throwError "allocated native opening assumes provenance, geometry, a decoder admission or a rate"
        for forbidden in [`primitive, `constructed, `compatible, `capacity, `small, `geometry, `calibrated, `same] do
          if names.contains forbidden then
            throwError "allocated native opening must derive {forbidden} from its constructor receipt"
        unless names.contains `bundle && names.contains `stage && names.contains `runtime do
          throwError "allocated native opening lost its real allocation or call data"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.context
  let some value := declaration.value? | throwError "native context has no body"
  let counts := constantCounts value
  for projection in [``FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.Context.tables,
      ``FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.Context.parent,
      ``FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.Context.root,
      ``FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.Context.queries,
      ``FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.Context.values,
      ``FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.Context.opening,
      ``FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.Context.fieldFuel] do
    unless counts.getD projection 0 > 0 do
      throwError "borrowed context must preserve every runtime field"
  unless counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldObjectSecurity.context 0 = 0 &&
      counts.getD ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters 0 = 1 do
    throwError "native execution must borrow the real allocation without an empty representative"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.PublicWrong
  let some value := declaration.value? | throwError "public wrong-opening event has no body"
  let counts := constantCounts value
  for required in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.publicCube,
      ``FormalProof4FHE.HasteBoots.BatchOpeningNativeObligation.query,
      ``FormalProof4FHE.HasteBoots.NativeGoldBatchFixedResponseData.claimed,
      ``FormalProof4FHE.HasteBoots.GoldContextInput.bytes,
      ``FormalProof4FHE.HasteBoots.InputIndexedOracle.sha512] do
    unless counts.getD required 0 > 0 do
      throwError "public wrong-opening event must use its actual source context and original claim"
