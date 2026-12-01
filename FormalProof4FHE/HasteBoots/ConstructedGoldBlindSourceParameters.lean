module
public import FormalProof4FHE.HasteBoots.ConstructedGoldRoleSourceDescriptors
public import FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters
@[expose] public section

/-! Original blind-rotation source factories use the actual retained native
Gold allocation and query count. The existing allocation admission policy is
explicit; these decoder identities do not certify whole-PBS 128-bit security. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters
open ClassicalGoldRoleBundle (Bundle Stage roleIndex entry parameters)
open ConstructedGoldSourceDescriptor (Configuration heights)
open NativeFields (Goldilocks goldilocksModulus)
open NativeRootMessage (Digest)
noncomputable section

def source (bundle : Bundle) (radius : ℕ) :
    RecordedPaddedSource.Parameters Goldilocks Configuration heights 4 :=
  ConstructedGoldRoleSourceDescriptors.descriptor bundle .coefficients (Or.inl rfl) radius

def queries (bundle : Bundle) : ℕ := (parameters bundle .coefficients).queries.val

/-- One original-source allocation is shared across every original role,
while roots and private source values remain independent. -/
theorem source_of_role (bundle : Bundle) (stage : Stage) (original : roleIndex stage = 0) (radius : ℕ) :
    ConstructedGoldRoleSourceDescriptors.descriptor bundle stage (Or.inl original) radius = source bundle radius :=
  ConstructedGoldRoleSourceDescriptors.descriptor_eq_of_role bundle stage .coefficients
    (Or.inl original) (Or.inl rfl) original radius

theorem queries_of_role (bundle : Bundle) (stage : Stage) (original : roleIndex stage = 0) :
    (parameters bundle stage).queries.val = queries bundle := by
  change (entry bundle (roleIndex stage)).initialized.parameters.queries.val =
    (entry bundle 0).initialized.parameters.queries.val
  rw [original]

/-- The full physical code dimensions follow from native allocation and
checked role admission, rather than independent layout certificates. -/
theorem source_geometry (bundle : Bundle) (radius : ℕ) :
    (source bundle radius).front = 9 ∧ (source bundle radius).suffix = 10 ∧
    (source bundle radius).degree = 256 ∧ heights (source bundle radius).tag = 9 ∧
    544 ≤ queries bundle := by
  have configured := ClassicalGoldRoleBundle.stage_geometry bundle .coefficients
  have variableCount : NativeBrakedownCalibration.roleVariables .goldilocks .source = 19 := by decide +kernel
  have left : NativeBrakedownCalibration.left .goldilocks .source = 9 := by decide +kernel
  have compatible := (ClassicalGoldRoleBundle.target bundle 0).compatible
  have front : (source bundle radius).front = 9 := configured.2.2.1.trans left
  refine ⟨front,?_,?_,?_,configured.2.2.2⟩
  · change (parameters bundle .coefficients).numVariables.val -
      (parameters bundle .coefficients).leftVariables.val = 10
    rw [configured.1,configured.2.2.1]
    change NativeBrakedownCalibration.roleVariables .goldilocks .source -
      NativeBrakedownCalibration.left .goldilocks .source = 10
    rw [variableCount,left]
  · exact compatible.message.trans (NativeBrakedownCalibration.message_eq .goldilocks .source)
  · exact compatible.height.trans (NativeBrakedownCalibration.height_eq .goldilocks .source)

/-- Actual original root references resolve to the same constructor-derived
public descriptor, including its domain and decoder radius. -/
theorem resolve_original (bundle : Bundle) (root : Digest) (radius : ℕ) :
    ConstructedGoldSourceBorrowing.resolve bundle.entries
      (ConstructedGoldRegistryTargets.configured_reachable bundle.entries (ClassicalGoldRoleBundle.configured bundle))
      ⟨0,root⟩ 4 radius = some (source bundle radius) :=
  ConstructedGoldSourceBorrowing.resolve_of_lookup bundle.entries
    (ConstructedGoldRegistryTargets.configured_reachable bundle.entries (ClassicalGoldRoleBundle.configured bundle))
    ⟨0,root⟩ (entry bundle 0) (ClassicalGoldRoleBundle.entry_spec bundle 0).1
    (ClassicalGoldRoleBundle.entry_good bundle 0) 4 radius
    (ConstructedGoldRoleSourceDescriptors.source_width bundle .coefficients (Or.inl rfl))
    (ConstructedGoldRoleSourceDescriptors.block_width bundle .coefficients)

/-- Original source references borrow the literal first native allocation. -/
def originalReference (root : Digest) : NativeGoldParameterStore.Reference := ⟨0,root⟩

def originalFamily {count : ℕ} (coefficients evaluations : Fin (count+1) → Digest) (keys : Fin count → Digest) :
    PackedPBSOriginalReferences.Family count := ⟨0,0,0,coefficients,evaluations,keys⟩

def originalInputs (roots : Bool → Digest) : PackedPBSDecompositionReferences.Inputs := ⟨0,roots⟩

def originalAccumulators (roots : Fin 4 → Digest) : Fin 4 → NativeGoldParameterStore.Reference :=
  fun index => originalReference (roots index)

/-- Actual control setup replaces roots while retaining the same parameter
allocation used by every original-role factory. -/
theorem with_control_keys {d : ℕ} (coefficients evaluations : Fin (2*d+1) → Digest)
    (keys installed : Fin (2*d) → Digest) :
    HonestControlKeySetup.withKeys (originalFamily coefficients evaluations keys) installed =
      originalFamily coefficients evaluations installed := rfl

theorem coefficient_resolves (bundle : Bundle) (radius : ℕ) {count : ℕ}
    (coefficients evaluations : Fin (count+1) → Digest) (keys : Fin count → Digest) (slot : Fin (count+1)) :
    ConstructedGoldSourceBorrowing.resolve bundle.entries
      (ConstructedGoldRegistryTargets.configured_reachable bundle.entries (ClassicalGoldRoleBundle.configured bundle))
      ⟨(originalFamily coefficients evaluations keys).coefficientHandle,coefficients slot⟩ 4 radius =
        some (source bundle radius) := resolve_original bundle (coefficients slot) radius

theorem hadamard_resolves (bundle : Bundle) (radius : ℕ) {count : ℕ}
    (coefficients evaluations : Fin (count+1) → Digest) (keys : Fin count → Digest) (factor : PBSHadamard.Factor count) :
    ConstructedGoldSourceBorrowing.resolve bundle.entries
      (ConstructedGoldRegistryTargets.configured_reachable bundle.entries (ClassicalGoldRoleBundle.configured bundle))
      (PackedPBSOriginalReferences.roleReference (originalFamily coefficients evaluations keys) factor) 4 radius =
        some (source bundle radius) := by
  cases factor with
  | inl selected =>
    rcases selected with ⟨index,side⟩
    cases side <;> exact resolve_original bundle _ radius
  | inr _ => exact resolve_original bundle _ radius

theorem input_resolves (bundle : Bundle) (radius : ℕ) (roots : Bool → Digest) (half : Bool) :
    ConstructedGoldSourceBorrowing.resolve bundle.entries
      (ConstructedGoldRegistryTargets.configured_reachable bundle.entries (ClassicalGoldRoleBundle.configured bundle))
      (PackedPBSDecompositionReferences.inputReference (originalInputs roots) half) 4 radius =
        some (source bundle radius) := resolve_original bundle (roots half) radius

theorem accumulator_resolves (bundle : Bundle) (radius : ℕ) (roots : Fin 4 → Digest) (index : Fin 4) :
    ConstructedGoldSourceBorrowing.resolve bundle.entries
      (ConstructedGoldRegistryTargets.configured_reachable bundle.entries (ClassicalGoldRoleBundle.configured bundle))
      (originalAccumulators roots index) 4 radius = some (source bundle radius) := resolve_original bundle (roots index) radius

/-- These are the concrete admission facts required for the honest control
key decoder at the retained original-source radius. -/
theorem control_key_admission (bundle : Bundle) :
    let p := source bundle (NativeBrakedownCalibration.radius .goldilocks .source)
    p.degree ≤ 2^heights p.tag ∧
      2*p.radius < Code.minDist (BlockCode.code p.domain p.degree 4 :
        Set (Fin (2^heights p.tag) → Fin 4 → Goldilocks)) := by
  dsimp only
  have geometry := source_geometry bundle (NativeBrakedownCalibration.radius .goldilocks .source)
  constructor
  · rw [geometry.2.2.1,geometry.2.2.2.1]
    decide +kernel
  · rw [BlockCode.minDist _ _ _ (by rw [geometry.2.2.1]; decide),Fintype.card_fin,
      geometry.2.2.1,geometry.2.2.2.1]
    change 2*NativeBrakedownCalibration.radius .goldilocks .source < 2^9-256+1
    decide +kernel

section Factories
variable {Input Response Memory CommitMemory Index Factor Term FirstMessage Message Private Public : Type}
  {c r k n count cells rows : ℕ}
  (bundle : Bundle) (radius : ℕ)
  (enc : MerkleOracle.Encoding Input Digest (List Goldilocks))

def ntt (raw : Index → Memory → AuthenticatedNTT.Scheme Goldilocks Input Digest Configuration Response Memory CommitMemory
    4 c r k (source bundle radius).front (source bundle radius).suffix (source bundle radius).degree
    (queries bundle) (heights (source bundle radius).tag)) :=
  PackedPBSBlindSourceParameters.nttBase (source bundle radius) enc raw

def linear (raw : Memory → AuthenticatedLinear.Scheme Goldilocks Input Digest Configuration Response Memory CommitMemory
    count 4 (source bundle radius).front (source bundle radius).suffix (source bundle radius).degree
    (queries bundle) (heights (source bundle radius).tag)) :=
  PackedPBSBlindSourceParameters.linearBase (source bundle radius) enc raw

def hadamard (raw : AuthenticatedZeroCheck.Scheme Goldilocks Factor Term FirstMessage Message
    Input Digest Configuration Response Memory CommitMemory 4 n
    (source bundle radius).front (source bundle radius).suffix (source bundle radius).degree
    (queries bundle) (heights (source bundle radius).tag)) :=
  AmbientSourceGeometry.zero (source bundle radius) enc raw

def accumulator (rounds : PackedAccumulatorTrace.Rounds rows)
    (initial claimed : NativeBlindRotation.Cipher goldilocksModulus (2^(cells+2)))
    (raw : Memory → AmbientAccumulator.Scheme Goldilocks Input Digest Configuration Response Memory CommitMemory
      4 cells rows (source bundle radius).front (source bundle radius).suffix (source bundle radius).degree
      (queries bundle) (heights (source bundle radius).tag)) :=
  PackedPBSBlindSourceParameters.accumulatorFactory (lanes := 2) (source bundle radius) enc rounds initial claimed raw

def product (raw : Memory → AuthenticatedPublicZeroCheck.Scheme Goldilocks Private Public Term FirstMessage Message
    Input Digest Configuration Response Memory CommitMemory 4 n
    (source bundle radius).front (source bundle radius).suffix (source bundle radius).degree
    (queries bundle) (heights (source bundle radius).tag)) :=
  PackedPBSBlindSourceParameters.productBase (source bundle radius) enc raw
end Factories

section OriginalReaders
variable {Input Response Memory CommitMemory FirstMessage Message : Type} {c r k d n : ℕ}
  (bundle : Bundle) (radius : ℕ) (enc : MerkleOracle.Encoding Input Digest (List Goldilocks))
  (rawNTT : Fin (2*d+1) → Memory → AuthenticatedNTT.Scheme Goldilocks Input Digest Configuration Response Memory CommitMemory
    4 c r k (source bundle radius).front (source bundle radius).suffix (source bundle radius).degree
    (queries bundle) (heights (source bundle radius).tag))
  (rawHadamard : AuthenticatedZeroCheck.Scheme Goldilocks (PBSHadamard.Factor (2*d)) (PBSHadamard.Term (2*d))
    FirstMessage Message Input Digest Configuration Response Memory CommitMemory 4 n
    (source bundle radius).front (source bundle radius).suffix (source bundle radius).degree
    (queries bundle) (heights (source bundle radius).tag))

/-- Original runtime child selection cannot change the allocated source
association between the NTT evaluation and its Hadamard factor. -/
theorem evaluation_associated
    (entry : Fin (2*d+1) × Memory × NTTSequence.Child (F := Goldilocks) (Input := Input) (Digest := Digest)
      (Cfg := Configuration) (Response := Response) (Memory := Memory) (CommitMemory := CommitMemory)
      (b := 4) (c := c) (r := r) (k := k) (front := (source bundle radius).front)
      (queries := queries bundle) (height := heights (source bundle radius).tag)) :
    TransportedOriginalNTTSource.parameters (ntt bundle radius enc rawNTT) entry heights
      (source bundle radius).capacity radius (fun _ => rfl) true =
    TransportedOriginalHadamardSource.parameters (hadamard bundle radius enc rawHadamard) heights
      (source bundle radius).capacity radius (fun _ => rfl) (PackedPBSOriginalReferences.evaluationFactor entry.1) := rfl
end OriginalReaders

end
end FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters
