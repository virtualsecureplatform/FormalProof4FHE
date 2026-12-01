module
public import FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle
@[expose] public section

/-! Uniform small-message bounds for all original canonical/classical role
objects. They follow from allocation and calibration, without root contents,
opening responses or an independently supplied serialization domain. -/
namespace FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds
open ClassicalGoldRoleBundle (Bundle Stage entry parameters roleIndex)

theorem entry_arity (bundle : Bundle) (index : Fin 4) :
    (entry bundle index).initialized.parameters.numVariables.val ≤ 21 := by
  rw [ClassicalGoldRoleBundle.entry_variables]
  fin_cases index <;> decide +kernel

theorem entry_width (bundle : Bundle) (index : Fin 4) :
    (entry bundle index).initialized.parameters.width.val ≤ 4 := by
  have matched : (entry bundle index).initialized.parameters.width.val =
      NativeBrakedownCalibration.testWidth .goldilocks (ClassicalGoldDescriptor.calibrationRole index) :=
    (ClassicalGoldRoleBundle.target bundle index).compatible.width
  rw [matched]
  fin_cases index <;> decide +kernel

theorem stage_arity (bundle : Bundle) (stage : Stage) : (parameters bundle stage).numVariables.val ≤ 21 :=
  entry_arity bundle (roleIndex stage)

theorem stage_width (bundle : Bundle) (stage : Stage) : (parameters bundle stage).width.val ≤ 4 :=
  entry_width bundle (roleIndex stage)

end FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds
