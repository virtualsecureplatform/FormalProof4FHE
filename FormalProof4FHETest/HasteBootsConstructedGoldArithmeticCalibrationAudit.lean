module
import all FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.source_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.source_geometry

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.helper_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.helper_geometry

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.helper_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.helper_radius

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.helper_arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.helper_arity

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.source_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.source_error_le

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.source_rectangular_error_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.source_rectangular_error_eq

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.helper_error_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.helper_error_eq

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.source_radius_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.source_radius_admission

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.helper_radius_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.helper_radius_admission

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.bundle_budget_le_132' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.bundle_budget_le_132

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
  for (theoremName, constructor, rate) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.source_error_le,
        ``FormalProof4FHE.HasteBoots.ConstructedGoldRoleSourceDescriptors.descriptor,
        ``FormalProof4FHE.HasteBoots.JointMatrixOpening.error),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.source_rectangular_error_eq,
        ``FormalProof4FHE.HasteBoots.ConstructedGoldRoleSourceDescriptors.descriptor,
        ``FormalProof4FHE.HasteBoots.RectangularVariableWidthOpening.error),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.helper_error_eq,
        ``FormalProof4FHE.HasteBoots.ConstructedGoldRectangularSource.helper,
        ``FormalProof4FHE.HasteBoots.RectangularVariableWidthOpening.error)] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescopeReducing declaration.type fun arguments conclusion => do
        let mut names : List Name := []
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          names := localDeclaration.userName :: names
          let counts := constantCounts localDeclaration.type
          for forbidden in [``prEvent, ``Code.minDist,
              ``FormalProof4FHE.HasteBoots.JointMatrixOpening.error,
              ``FormalProof4FHE.HasteBoots.RectangularVariableWidthOpening.error,
              ``FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.opening] do
            unless counts.getD forbidden 0 = 0 do
              throwError "constructed Gold calibration assumes a decoder admission or error rate"
        for forbidden in [`geometry, `height, `degree, `queries, `capacity, `distance, `admitted, `calibrated] do
          if names.contains forbidden then
            throwError "constructed Gold calibration must derive {forbidden} from the allocation"
        unless names.contains `bundle && names.contains `stage do
          throwError "constructed Gold calibration lost its actual allocated role"
        let counts := constantCounts conclusion
        for required in [constructor, rate,
            ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters,
            ``FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.opening] do
          unless counts.getD required 0 > 0 do
            throwError "constructed Gold calibration lost its actual decoder or stored query quota"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration.bundle_budget_le_132
  liftTermElabM do
    forallTelescopeReducing declaration.type fun arguments conclusion => do
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        unless localDeclaration.userName = `bundle do
          throwError "allocated Gold budget must derive all query admissions from its bundle"
      let counts := constantCounts conclusion
      unless counts.getD ``FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.budget 0 = 1 &&
          counts.getD ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.parameters 0 = 4 do
        throwError "allocated Gold budget must retain all four original native parameter objects"
