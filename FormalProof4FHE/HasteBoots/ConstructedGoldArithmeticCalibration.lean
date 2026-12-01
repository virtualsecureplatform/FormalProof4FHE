module
public import FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration
public import FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry
public import FormalProof4FHE.HasteBoots.ConstructedGoldKeySwitchRouting
@[expose] public section

/-! Opening rates and decoder admissions for the actual allocated Gold role
descriptors. Their native dimensions, domains and query quotas are obtained
from completed parameter construction, not supplied as routing certificates. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration
open ClassicalGoldRoleBundle (Bundle Stage roleIndex entry parameters)
open ConstructedGoldSourceDescriptor (heights)
open NativeFields (Goldilocks goldilocksModulus)
noncomputable section

def role (stage : Stage) : NativeBrakedownCalibration.Role := ClassicalGoldDescriptor.calibrationRole (roleIndex stage)
def radius (stage : Stage) : ℕ := NativeBrakedownCalibration.radius .goldilocks (role stage)

theorem source_geometry (bundle : Bundle) (stage : Stage)
    (isSource : roleIndex stage = 0 ∨ roleIndex stage = 2) (r : ℕ) :
    let p := ConstructedGoldRoleSourceDescriptors.descriptor bundle stage isSource r
    p.degree = NativeBrakedownCalibration.message .goldilocks (role stage) ∧
      heights p.tag = NativeBrakedownCalibration.height .goldilocks (role stage) ∧
      p.front+p.suffix = NativeBrakedownCalibration.roleVariables .goldilocks (role stage) := by
  refine ⟨?_,?_,?_⟩
  · exact (ClassicalGoldRoleBundle.target bundle (roleIndex stage)).compatible.message
  · exact (ClassicalGoldRoleBundle.target bundle (roleIndex stage)).compatible.height
  · exact (ConstructedGoldSourceDescriptor.physical_dimensions _
      (ClassicalGoldRoleBundle.entry_good bundle (roleIndex stage))).trans
        (ClassicalGoldRoleBundle.stage_geometry bundle stage).1

theorem helper_geometry (bundle : Bundle) (stage : Stage)
    (isHelper : roleIndex stage = 1 ∨ roleIndex stage = 3) (r : ℕ) :
    let p := ConstructedGoldRectangularSource.helper bundle stage isHelper r
    p.degree = NativeBrakedownCalibration.message .goldilocks (role stage) ∧
      heights p.tag = NativeBrakedownCalibration.height .goldilocks (role stage) := by
  have geometry := ConstructedGoldRectangularSource.reindex_geometry
    (ConstructedGoldRectangularSource.descriptor (NativeGoldRoleConstruction.ofCalibrated bundle) stage r)
    (ConstructedGoldRoleSourceDescriptors.helper_widths bundle stage isHelper).1
    (ConstructedGoldRoleSourceDescriptors.block_width bundle stage)
  constructor
  · exact (congrArg (fun value : ℕ × ℕ × ℕ => value.2.2) geometry).trans
      (ClassicalGoldRoleBundle.target bundle (roleIndex stage)).compatible.message
  · rw [ConstructedGoldRectangularSource.helper_tag]
    exact (ClassicalGoldRoleBundle.target bundle (roleIndex stage)).compatible.height

theorem helper_radius (bundle : Bundle) (stage : Stage)
    (isHelper : roleIndex stage = 1 ∨ roleIndex stage = 3) (r : ℕ) :
    (ConstructedGoldRectangularSource.helper bundle stage isHelper r).radius = r := by
  have indexed {packing symbols leftPacking leftSymbols : ℕ}
      (p : RecordedRectangularSource.Parameters Goldilocks ConstructedGoldSourceDescriptor.Configuration heights packing symbols)
      (packed : packing = leftPacking) (coded : symbols = leftSymbols) :
      (ConstructedGoldRectangularSource.reindex p packed coded).radius = p.radius := by
    subst leftPacking leftSymbols
    rfl
  exact indexed _ _ _

theorem helper_arity (bundle : Bundle) (stage : Stage)
    (isHelper : roleIndex stage = 1 ∨ roleIndex stage = 3) (r : ℕ) :
    let p := ConstructedGoldRectangularSource.helper bundle stage isHelper r
    p.front+p.suffix = NativeBrakedownCalibration.roleVariables .goldilocks (role stage) := by
  have geometry := ConstructedGoldRectangularSource.reindex_geometry
    (ConstructedGoldRectangularSource.descriptor (NativeGoldRoleConstruction.ofCalibrated bundle) stage r)
    (ConstructedGoldRoleSourceDescriptors.helper_widths bundle stage isHelper).1
    (ConstructedGoldRoleSourceDescriptors.block_width bundle stage)
  exact (congrArg (fun value : ℕ × ℕ × ℕ => value.1+value.2.1) geometry).trans
    ((ConstructedGoldSourceDescriptor.physical_dimensions _
      (ClassicalGoldRoleBundle.entry_good bundle (roleIndex stage))).trans
        (ClassicalGoldRoleBundle.stage_geometry bundle stage).1)

variable {K : Type} [Field K] [DecidableEq K] [Algebra Goldilocks K]

/-- Every original arithmetic opening uses the decoder and actual query count
of its retained source allocation, regardless of the prover's private values. -/
theorem source_error_le (bundle : Bundle) (stage : Stage)
    (isSource : roleIndex stage = 0 ∨ roleIndex stage = 2) :
    let p := ConstructedGoldRoleSourceDescriptors.descriptor bundle stage isSource (radius stage)
    JointMatrixOpening.error (K := K) (m := p.degree) (b := 4)
      (queries := (parameters bundle stage).queries.val) p.domain p.radius ≤
      (GoldPBSArithmeticCalibration.opening (role stage) (parameters bundle stage).queries.val : ENNReal) := by
  let p := ConstructedGoldRoleSourceDescriptors.descriptor bundle stage isSource (radius stage)
  let : NeZero p.degree := ⟨Nat.ne_of_gt
    (ConstructedGoldSourceDescriptor.degree_bounds _ (ClassicalGoldRoleBundle.entry_good bundle (roleIndex stage))).1⟩
  have geometry := source_geometry bundle stage isSource (radius stage)
  have tests : 4 = NativeBrakedownCalibration.testWidth .goldilocks (role stage) :=
    (ConstructedGoldRoleSourceDescriptors.source_width bundle stage isSource).symm.trans
      (ClassicalGoldRoleBundle.stage_geometry bundle stage).2.1
  dsimp only
  rw [PCSParameters.error_eq,NativeFields.goldilocks_card,geometry.1,geometry.2.1,
    GoldPBSArithmeticCalibration.opening_coe,←tests]
  exact NativeMatrixOpeningCalibration.error_le_rectangular _ _ _ _ _ _
    (NativeBrakedownCalibration.prime_nonzero .goldilocks) (by decide)

theorem source_rectangular_error_eq (bundle : Bundle) (stage : Stage)
    (isSource : roleIndex stage = 0 ∨ roleIndex stage = 2) :
    let p := ConstructedGoldRoleSourceDescriptors.descriptor bundle stage isSource (radius stage)
    RectangularVariableWidthOpening.error p.domain p.degree 4 4
      (parameters bundle stage).queries.val p.radius =
      (GoldPBSArithmeticCalibration.opening (role stage) (parameters bundle stage).queries.val : ENNReal) := by
  let p := ConstructedGoldRoleSourceDescriptors.descriptor bundle stage isSource (radius stage)
  have positive : 0 < p.degree :=
    (ConstructedGoldSourceDescriptor.degree_bounds _ (ClassicalGoldRoleBundle.entry_good bundle (roleIndex stage))).1
  have geometry := source_geometry bundle stage isSource (radius stage)
  have tests : 4 = NativeBrakedownCalibration.testWidth .goldilocks (role stage) :=
    (ConstructedGoldRoleSourceDescriptors.source_width bundle stage isSource).symm.trans
      (ClassicalGoldRoleBundle.stage_geometry bundle stage).2.1
  dsimp only
  rw [RectangularVariableWidthOpening.error,BlockCode.minDist _ _ _ positive,Fintype.card_fin,
    NativeFields.goldilocks_card,geometry.1,geometry.2.1,GoldPBSArithmeticCalibration.opening_coe,←tests]
  simp only [RectangularPCSParameters.error,RectangularPCSParameters.proximity,RectangularPCSParameters.columns,
    PCSParameters.distance,PCSParameters.miss,ColumnOpening.missBound,Fintype.card_fin,radius,GoldPBSArithmeticCalibration.q]
  rfl

/-- The rectangular helper keeps its three test rows and four code symbols. -/
theorem helper_error_eq (bundle : Bundle) (stage : Stage)
    (isHelper : roleIndex stage = 1 ∨ roleIndex stage = 3) :
    let p := ConstructedGoldRectangularSource.helper bundle stage isHelper (radius stage)
    RectangularVariableWidthOpening.error p.domain p.degree 4 3
      (parameters bundle stage).queries.val p.radius =
      (GoldPBSArithmeticCalibration.opening (role stage) (parameters bundle stage).queries.val : ENNReal) := by
  let p := ConstructedGoldRectangularSource.helper bundle stage isHelper (radius stage)
  have geometry := helper_geometry bundle stage isHelper (radius stage)
  have positive : 0 < p.degree := by
    rw [show p.degree = _ from geometry.1]
    cases selected : role stage <;> decide +kernel
  have tests : 3 = NativeBrakedownCalibration.testWidth .goldilocks (role stage) :=
    (ConstructedGoldRoleSourceDescriptors.helper_widths bundle stage isHelper).1.symm.trans
      (ClassicalGoldRoleBundle.stage_geometry bundle stage).2.1
  dsimp only
  rw [RectangularVariableWidthOpening.error,BlockCode.minDist _ _ _ positive,Fintype.card_fin,
    NativeFields.goldilocks_card,geometry.1,geometry.2,GoldPBSArithmeticCalibration.opening_coe,←tests,
    helper_radius]
  simp only [RectangularPCSParameters.error,RectangularPCSParameters.proximity,RectangularPCSParameters.columns,
    PCSParameters.distance,PCSParameters.miss,ColumnOpening.missBound,Fintype.card_fin,radius,GoldPBSArithmeticCalibration.q]

theorem source_radius_admission (bundle : Bundle) (stage : Stage)
    (isSource : roleIndex stage = 0 ∨ roleIndex stage = 2) :
    let p := ConstructedGoldRoleSourceDescriptors.descriptor bundle stage isSource (radius stage)
    p.degree ≤ 2^heights p.tag ∧ p.radius < Fintype.card Goldilocks ∧
      3*p.radius < Code.minDist (BlockCode.code p.domain p.degree 4 :
        Set (Fin (2^heights p.tag) → Fin 4 → Goldilocks)) ∧
      (p.radius : ℚ≥0) <
        (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := K) p.domain) p.degree :
          Set (Fin (2^heights p.tag) → K)) : ℚ≥0)/3 := by
  let p := ConstructedGoldRoleSourceDescriptors.descriptor bundle stage isSource (radius stage)
  let : NeZero p.degree := ⟨Nat.ne_of_gt
    (ConstructedGoldSourceDescriptor.degree_bounds _ (ClassicalGoldRoleBundle.entry_good bundle (roleIndex stage))).1⟩
  have geometry := source_geometry bundle stage isSource (radius stage)
  have valid := NativeBrakedownCalibration.radius_valid .goldilocks (role stage)
  dsimp only
  rw [PCSParameters.block_distance,PCSParameters.lifted_distance,geometry.1,geometry.2.1,NativeFields.goldilocks_card]
  refine ⟨?_,valid.1,valid.2,?_⟩
  · simpa only [Fintype.card_fin] using NativeMatrixOpeningCalibration.role_degree_admission .goldilocks (role stage)
  · have scaled : (3 : ℚ≥0)*(radius stage : ℚ≥0) <
        (PCSParameters.distance (NativeBrakedownCalibration.height .goldilocks (role stage))
          (NativeBrakedownCalibration.message .goldilocks (role stage)) : ℚ≥0) := by
      exact_mod_cast valid.2
    change (radius stage : ℚ≥0) < _ / 3
    exact (lt_div_iff₀ (by norm_num : (0 : ℚ≥0) < 3)).mpr (by simpa only [mul_comm] using scaled)

theorem helper_radius_admission (bundle : Bundle) (stage : Stage)
    (isHelper : roleIndex stage = 1 ∨ roleIndex stage = 3) :
    let p := ConstructedGoldRectangularSource.helper bundle stage isHelper (radius stage)
    p.degree ≤ 2^heights p.tag ∧ p.radius < Fintype.card Goldilocks ∧
      3*p.radius < Code.minDist (BlockCode.code p.domain p.degree 4 :
        Set (Fin (2^heights p.tag) → Fin 4 → Goldilocks)) := by
  let p := ConstructedGoldRectangularSource.helper bundle stage isHelper (radius stage)
  have geometry := helper_geometry bundle stage isHelper (radius stage)
  have positive : 0 < p.degree := by
    rw [show p.degree = _ from geometry.1]
    cases selected : role stage <;> decide +kernel
  dsimp only
  rw [BlockCode.minDist _ _ _ positive,Fintype.card_fin,geometry.1,geometry.2,helper_radius,NativeFields.goldilocks_card]
  refine ⟨?_,NativeBrakedownCalibration.radius_valid .goldilocks (role stage)⟩
  simpa only [Fintype.card_fin] using NativeMatrixOpeningCalibration.role_degree_admission .goldilocks (role stage)

theorem bundle_budget_le_132 (bundle : Bundle) :
    GoldPBSArithmeticCalibration.budget
      (parameters bundle .coefficients).queries.val (parameters bundle .helper).queries.val
      (parameters bundle .finalCoefficients).queries.val (parameters bundle .finalHelper).queries.val ≤
      1/(2 : ENNReal)^132 :=
  GoldPBSArithmeticCalibration.budget_le_132 _ _ _ _
    (ClassicalGoldRoleBundle.stage_geometry bundle .coefficients).2.2.2
    (ClassicalGoldRoleBundle.stage_geometry bundle .helper).2.2.2
    (ClassicalGoldRoleBundle.stage_geometry bundle .finalCoefficients).2.2.2
    (ClassicalGoldRoleBundle.stage_geometry bundle .finalHelper).2.2.2

end
end FormalProof4FHE.HasteBoots.ConstructedGoldArithmeticCalibration
