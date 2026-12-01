module
import all FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationAtLog
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationAtLog.physical_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationAtLog.physical_supported

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationAtLog.output_from_receipt_or_risks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationAtLog.output_from_receipt_or_risks

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationAtLog.output_from_joint_setup_or_risks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationAtLog.output_from_joint_setup_or_risks

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationAtLog.physical_program_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationAtLog.physical_program_eq

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationAtLog.physical_witness_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationAtLog.physical_witness_eq


open Lean Elab Command Meta in
run_cmd do
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.PackedPBSPublicBlindRotationAtLog.output_from_joint_setup_or_risks
  liftTermElabM do
    forallTelescopeReducing declaration.type fun arguments _ => do
      let mut names : List Name := []
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        names := localDeclaration.userName :: names
        for forbidden in [``FormalProof4FHE.HasteBoots.HonestControlKeySetup.Receipt,
            ``FormalProof4FHE.HasteBoots.HonestSetupContinuation.Ready] do
          if localDeclaration.type.getAppFn.isConstOf forbidden then
            throwError "joint public coverage must derive {forbidden} from the actual setup"
      for required in [`setupSupported, `initial_eq, `controlRoots] do
        unless names.contains required do
          throwError "joint public coverage lost its factual setup association {required}"
