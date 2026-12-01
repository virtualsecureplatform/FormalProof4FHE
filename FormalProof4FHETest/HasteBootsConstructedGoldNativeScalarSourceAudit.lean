module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.Original' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.Original

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.packed

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.packed_eq_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.packed_eq_public

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar_eq_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar_eq_public

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar_evaluate

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar_query

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.point

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.point_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.point_values

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.native_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.native_terminal

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.native_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.native_query

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar_read

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.row_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.row_positive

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
      [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.packed_eq_public,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar_eq_public,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.native_terminal,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.native_query,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar_read,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.row_positive] do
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
              ``FormalProof4FHE.HasteBoots.GoldHistorySourceTable.Geometry,
              ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches,
              ``FormalProof4FHE.HasteBoots.ScalarNativeSourceHealing.truth,
              ``FormalProof4FHE.HasteBoots.ScalarNativeSourceHealing.honest] do
            unless counts.getD forbidden 0 = 0 do
              throwError "native scalar sources must derive code, geometry and honest source truth"
        for forbidden in [`tables, `geometry, `capacity, `width, `shape, `small, `honest, `terminal] do
          if names.contains forbidden then
            throwError "native scalar sources must derive {forbidden} from the actual allocation and history"
        unless names.contains `bundle && names.contains `stage do
          throwError "native scalar sources lost their actual role allocation"
  for (definitionName, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.packed,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.scalar,
        [``FormalProof4FHE.HasteBoots.ScalarPublicSourceModel.packed,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.packed]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource.point,
        [``FormalProof4FHE.HasteBoots.NativeGoldScalarQueryMeaning.fullPoint])] do
    let declaration ← getConstInfo definitionName
    let some value := declaration.value? | throwError "native scalar source definition has no body"
    let counts := constantCounts value
    for name in required do
      unless counts.getD name 0 > 0 do
        throwError "native scalar source {definitionName} lost {name}"
    for forbidden in [``FormalProof4FHE.HasteBoots.NativeFieldRepresentation.goldCanonical,
        ``FormalProof4FHE.HasteBoots.RecordedPaddedSource.decoded,
        ``FormalProof4FHE.HasteBoots.AmbientMatrixSource.word] do
      unless counts.getD forbidden 0 = 0 do
        throwError "native scalar interpretation must retain the raw native source"
