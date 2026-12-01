module
public import FormalProof4FHE.HasteBoots.NativeGoldConstructedSource
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource
@[expose] public section

/-! Forgetting security admission preserves the original whole decoder,
including its radius, raw columns, selected history and non-codeword fallback.
The comparison retains the full original allocation, not merely its geometry. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge
open ClassicalGoldRoleBundle (Bundle Stage parameters roleIndex)
open NativeGoldRoleConstruction (ofCalibrated)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
noncomputable section

theorem radius_eq (bundle : Bundle) (stage : Stage) :
    NativeGoldConstructedSource.radius (ofCalibrated bundle) stage =
      ConstructedGoldArithmeticCalibration.radius stage := by
  let actual := ClassicalGoldRoleBundle.entry bundle (roleIndex stage)
  have good := ClassicalGoldRoleBundle.entry_good bundle (roleIndex stage)
  have blocks := (NativeGoldBlockCodeMeaning.constructor_log
    (ConstructedGoldTargets.tables actual good) actual.request.message actual.request.block
    actual.request.blowup actual.initialized.parameters.code
    (ConstructedGoldTargets.entry_build actual good)).2
  have height := (ClassicalGoldRoleBundle.target bundle (roleIndex stage)).compatible.height
  have message := (ClassicalGoldRoleBundle.target bundle (roleIndex stage)).compatible.message
  change (parameters bundle stage).code.blocks.val =
    2^(NativeGoldBlockCode.logSize (parameters bundle stage).code) at blocks
  change NativeGoldBlockCode.logSize (parameters bundle stage).code =
    NativeBrakedownCalibration.height .goldilocks (ConstructedGoldArithmeticCalibration.role stage) at height
  change (parameters bundle stage).code.messageBlocks.val =
    NativeBrakedownCalibration.message .goldilocks (ConstructedGoldArithmeticCalibration.role stage) at message
  change ((parameters bundle stage).code.blocks.val -
    (parameters bundle stage).code.messageBlocks.val)/3 = _
  rw [blocks,height,message]
  unfold ConstructedGoldArithmeticCalibration.radius NativeBrakedownCalibration.radius PCSParameters.distance
  omega

theorem word_eq (bundle : Bundle) (stage : Stage) (dummy contextDigest root : Digest)
    (sourceLog : NativeRootFamilySourceSelection.Log) :
    NativeGoldConstructedSource.word (ofCalibrated bundle) stage dummy contextDigest root sourceLog =
      ConstructedGoldNativeSource.word bundle stage dummy contextDigest root sourceLog := rfl

theorem decoded_eq (bundle : Bundle) (stage : Stage) (dummy contextDigest root : Digest)
    (sourceLog : NativeRootFamilySourceSelection.Log) :
    NativeGoldConstructedSource.decoded (ofCalibrated bundle) stage dummy contextDigest root sourceLog =
      ConstructedGoldNativeSource.decoded bundle stage dummy contextDigest root sourceLog := by
  unfold NativeGoldConstructedSource.decoded ConstructedGoldNativeSource.decoded
  rw [radius_eq]
  rfl

theorem logical_eq (bundle : Bundle) (stage : Stage) (dummy contextDigest root : Digest)
    (history : List Observation) (arity : ℕ) :
    NativeGoldConstructedSource.logical (ofCalibrated bundle) stage dummy contextDigest root history arity =
      ConstructedGoldNativeSource.logical bundle stage dummy contextDigest root history arity := by
  unfold NativeGoldConstructedSource.logical ConstructedGoldNativeSource.logical
  rw [decoded_eq]
  rfl

theorem publicCube_eq (bundle : Bundle) (stage : Stage) (runtime : NativeGoldBatchPcsProgram.Context)
    (dummy contextDigest root : Digest) (history : List Observation) :
    NativeGoldConstructedSource.publicCube (ofCalibrated bundle) stage runtime dummy contextDigest root history =
      ConstructedGoldNativeOpening.publicCube bundle stage runtime dummy contextDigest root history := by
  rw [NativeGoldConstructedSource.publicCube_eq_logical,ConstructedGoldNativeSource.publicCube_eq_logical,
    logical_eq]
  rfl

end
end FormalProof4FHE.HasteBoots.NativeGoldCalibratedSourceBridge
