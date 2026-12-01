module
import all FormalProof4FHE.HasteBoots.PackedPBSNativePublicOutputBound
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSNativePublicOutputBound.charged_output_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSNativePublicOutputBound.charged_output_le


/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSNativePublicOutputBound.public_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSNativePublicOutputBound.public_probability_le

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSNativePublicOutputBound.final_safe_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSNativePublicOutputBound.final_safe_probability_le

-- Inspect only the conclusion: one public failure, one remaining blind-claim
-- probability, one full-history charge, and no residual final-stage probability.
open Lean Elab Command Meta

private partial def countConstant (name : Name) (expression : Expr) : Nat :=
  (if expression.isConstOf name then 1 else 0) +
    match expression with
    | .app fn arg => countConstant name fn + countConstant name arg
    | .lam _ type body _ | .forallE _ type body _ => countConstant name type + countConstant name body
    | .letE _ type value body _ => countConstant name type + countConstant name value + countConstant name body
    | .mdata _ body | .proj _ _ body => countConstant name body
    | _ => 0

run_cmd do
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.PackedPBSNativePublicOutputBound.charged_output_le
  liftTermElabM do
    forallTelescopeReducing declaration.type fun _ conclusion => do
      for (name, expected) in [(``prEvent, 2),
          (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtractionHistoryProgram.charge, 1),
          (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicOutput.wrongClaim, 1),
          (``FormalProof4FHE.HasteBoots.RetainedCanonicalOutput.Wrong, 0)] do
        let actual := countConstant name conclusion
        unless actual = expected do
          throwError "public output conclusion: expected {expected} occurrences of {name}, got {actual}"
