module
public import FormalProof4FHE.HasteBoots.NativeBrakedownCalibration
@[expose] public section

/-! The homogeneous semantic matrix-opening rate is bounded by the native
rectangular role calibration. This retains both column miss terms and the
lifted-code proximity loss, for either field and every admitted role. -/
namespace FormalProof4FHE.HasteBoots.NativeMatrixOpeningCalibration
open NativeBrakedownCalibration (Role height message testWidth radius prime)
noncomputable section

theorem finite_le_rectangular (q b h m queries r : ℕ) (positive : b ≠ 0) :
    PCSParameters.finiteError q b h m queries r ≤
      RectangularPCSParameters.finiteError q b h m queries r := by
  have distanceOne : (1 : NNReal) ≤ (PCSParameters.distance h m : NNReal) := by
    exact_mod_cast (by dsimp [PCSParameters.distance]; omega : 1 ≤ PCSParameters.distance h m)
  have powered := le_self_pow₀ distanceOne positive
  change (PCSParameters.distance h m : NNReal)/(q : NNReal)^b +
      RectangularPCSParameters.finiteColumns h m queries r ≤
    ((PCSParameters.distance h m : NNReal)/(q : NNReal))^b +
      RectangularPCSParameters.finiteColumns h m queries r
  apply add_le_add ?_ le_rfl
  rw [div_pow]
  exact div_le_div_of_nonneg_right powered zero_le

theorem error_le_rectangular (q b h m queries r : ℕ) (nonzero : q ≠ 0) (positive : b ≠ 0) :
    PCSParameters.error q b h m queries r ≤
      RectangularPCSParameters.error q b h m queries r := by
  have cast := ENNReal.coe_le_coe.mpr (finite_le_rectangular q b h m queries r positive)
  rwa [PCSParameters.finiteError_coe _ _ _ _ _ _ nonzero,
    RectangularPCSParameters.finiteError_coe _ _ _ _ _ _ nonzero] at cast

variable {F K : Type} [Field F] [DecidableEq F] [Fintype F]
  [Field K] [DecidableEq K] [Algebra F K]

/-- The explicit quota is a protocol parameter, not an attacker lifetime cap. -/
theorem role_error_le (field : NativeBrakedownCalibration.Field) (role : Role)
    (queries : ℕ) (enough : 544 ≤ queries) (cardinality : Fintype.card F = prime field)
    (domain : Fin (2^height field role) ↪ F) :
    JointMatrixOpening.error (K := K) (m := message field role) (b := testWidth field role)
      (queries := queries) domain (radius field role) ≤ (17 : ENNReal)/2^141 := by
  let : NeZero (message field role) := ⟨by cases field <;> cases role <;> decide +kernel⟩
  let : NeZero (testWidth field role) := ⟨by cases field <;> cases role <;> decide +kernel⟩
  rw [PCSParameters.error_eq,cardinality]
  exact (error_le_rectangular _ _ _ _ _ _ (NativeBrakedownCalibration.prime_nonzero field)
    (NeZero.ne _)).trans (NativeBrakedownCalibration.error_ennreal_le field role queries enough)

/-- Both decoding margins are derived from the literal native role geometry. -/
theorem role_radius_admission (field : NativeBrakedownCalibration.Field) (role : Role)
    (cardinality : Fintype.card F = prime field) (domain : Fin (2^height field role) ↪ F) :
    radius field role < Fintype.card F ∧
      3*radius field role < Code.minDist (BlockCode.code domain (message field role) (testWidth field role) :
        Set (Fin (2^height field role) → Fin (testWidth field role) → F)) ∧
      (radius field role : ℚ≥0) <
        (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := K) domain) (message field role) :
          Set (Fin (2^height field role) → K)) : ℚ≥0)/3 := by
  let : NeZero (message field role) := ⟨by cases field <;> cases role <;> decide +kernel⟩
  let : NeZero (testWidth field role) := ⟨by cases field <;> cases role <;> decide +kernel⟩
  have valid := NativeBrakedownCalibration.radius_valid field role
  rw [cardinality,PCSParameters.block_distance,PCSParameters.lifted_distance]
  refine ⟨valid.1,valid.2,?_⟩
  have scaled : (3 : ℚ≥0)*(radius field role : ℚ≥0) < (PCSParameters.distance (height field role) (message field role) : ℚ≥0) := by
    exact_mod_cast valid.2
  exact (lt_div_iff₀ (by norm_num : (0 : ℚ≥0) < 3)).mpr (by simpa only [mul_comm] using scaled)

theorem role_degree_admission (field : NativeBrakedownCalibration.Field) (role : Role) :
    message field role ≤ Fintype.card (Fin (2^height field role)) := by
  cases field <;> cases role <;> decide +kernel

end
end FormalProof4FHE.HasteBoots.NativeMatrixOpeningCalibration
