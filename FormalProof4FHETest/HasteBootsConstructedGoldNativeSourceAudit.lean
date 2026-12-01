module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.word

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.decoded

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.decoded_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.decoded_eq_native

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.publicCube_eq_logical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.publicCube_eq_logical

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.padded_publicCube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.padded_publicCube

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.same_address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.same_address

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.squareDecoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.squareDecoded

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.squareDecoded_eq_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.squareDecoded_eq_decoded

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.publicCube_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.publicCube_square

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.padded_publicCube_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.padded_publicCube_square

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical_eq_of_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical_eq_of_role

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical_append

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
      [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.decoded_eq_native,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.publicCube_eq_logical,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.padded_publicCube,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.squareDecoded_eq_decoded,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.publicCube_square,
       ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.padded_publicCube_square] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          let counts := constantCounts localDeclaration.type
          for forbidden in [``prEvent, ``IsPrimitiveRoot, ``Code.minDist,
              ``FormalProof4FHE.HasteBoots.CacheBackedCodeOrigin.Origin,
              ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches,
              ``FormalProof4FHE.HasteBoots.GoldHistorySourceTable.Geometry,
              ``FormalProof4FHE.HasteBoots.RecordedPaddedSource.PhysicalMatrix,
              ``FormalProof4FHE.HasteBoots.GoldCommonSourceTable.rectangular,
              ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.decoded,
              ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.squareDecoded] do
            unless counts.getD forbidden 0 = 0 do
              throwError "native source identity must derive the raw decoder and all geometry"
  for (definitionName, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.word,
        [``FormalProof4FHE.HasteBoots.GoldCommonSourceTable.word]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.decoded,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldRectangularSource.descriptor,
         ``FormalProof4FHE.HasteBoots.RectangularMatrixOpeningKernel.extract,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.word]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.squareDecoded,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldRoleSourceDescriptors.descriptor,
         ``FormalProof4FHE.HasteBoots.MatrixOpeningSecurity.extract,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.word]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical,
        [``FormalProof4FHE.HasteBoots.PaddedSourceAddress.logical,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.decoded,
         ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.selected])] do
    let declaration ← getConstInfo definitionName
    let some value := declaration.value? | throwError "native source definition has no body"
    let counts := constantCounts value
    for name in required do
      unless counts.getD name 0 > 0 do
        throwError "native source lost its real raw word, retained descriptor or immutable history owner"
    for forbidden in [``FormalProof4FHE.HasteBoots.NativeFieldRepresentation.goldCanonical,
        ``FormalProof4FHE.HasteBoots.AmbientMatrixSource.word,
        ``FormalProof4FHE.HasteBoots.RecordedPaddedSource.decoded,
        ``FormalProof4FHE.HasteBoots.RecordedRectangularSource.decoded] do
      unless counts.getD forbidden 0 = 0 do
        throwError "native raw serialization must not be replaced by mathematical-field leaves"
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          if [`world, `query, `claimed, `response, `decoded, `runtime].contains localDeclaration.userName then
            throwError "native source interpretation must not depend on opening data or future oracle values"
