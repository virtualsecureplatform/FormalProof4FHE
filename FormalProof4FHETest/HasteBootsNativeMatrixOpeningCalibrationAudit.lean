module
import all FormalProof4FHE.HasteBoots.NativeMatrixOpeningCalibration
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeMatrixOpeningCalibration.finite_le_rectangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeMatrixOpeningCalibration.finite_le_rectangular

/-- info: 'FormalProof4FHE.HasteBoots.NativeMatrixOpeningCalibration.error_le_rectangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeMatrixOpeningCalibration.error_le_rectangular

/-- info: 'FormalProof4FHE.HasteBoots.NativeMatrixOpeningCalibration.role_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeMatrixOpeningCalibration.role_error_le

/-- info: 'FormalProof4FHE.HasteBoots.NativeMatrixOpeningCalibration.role_radius_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeMatrixOpeningCalibration.role_radius_admission

/-- info: 'FormalProof4FHE.HasteBoots.NativeMatrixOpeningCalibration.role_degree_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeMatrixOpeningCalibration.role_degree_admission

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
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.NativeMatrixOpeningCalibration.role_error_le
  liftTermElabM do
    forallTelescopeReducing declaration.type fun arguments conclusion => do
      let mut names : List Name := []
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        names := localDeclaration.userName :: names
        let counts := constantCounts localDeclaration.type
        for forbidden in [``prEvent, ``FormalProof4FHE.HasteBoots.JointMatrixOpening.error,
            ``FormalProof4FHE.HasteBoots.PCSParameters.error,
            ``FormalProof4FHE.HasteBoots.RectangularPCSParameters.error] do
          unless counts.getD forbidden 0 = 0 do
            throwError "native matrix calibration must derive its numerical rate"
      for required in [`field, `role, `queries, `enough, `cardinality, `domain] do
        unless names.contains required do
          throwError "native matrix calibration lost its actual field/role/quota/domain {required}"
      let counts := constantCounts conclusion
      unless counts.getD ``FormalProof4FHE.HasteBoots.JointMatrixOpening.error 0 = 1 do
        throwError "native matrix calibration must bound the actual semantic opening rate"
      for required in [``FormalProof4FHE.HasteBoots.NativeBrakedownCalibration.height,
          ``FormalProof4FHE.HasteBoots.NativeBrakedownCalibration.message,
          ``FormalProof4FHE.HasteBoots.NativeBrakedownCalibration.testWidth,
          ``FormalProof4FHE.HasteBoots.NativeBrakedownCalibration.radius] do
        unless counts.getD required 0 > 0 do
          throwError "native matrix calibration lost a literal native role parameter"
