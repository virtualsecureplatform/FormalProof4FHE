module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPBSRates
public import FormalProof4FHE.HasteBoots.PrivateHashCallbacks
@[expose] public section

/-! The allocated original-source prefix records only its trusted tag.
Private/hash callbacks have no ghost recording capability, so shape transport
is proved for every adaptive branch rather than admitted at the verifier. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPBSRecordingScope
open OracleSpec OracleComp BinaryTree
open NativeRootMessage (Digest)
open NativeFields (Goldilocks goldilocksModulus)
open ConstructedGoldSourceDescriptor (Configuration heights)
open ConstructedGoldPBSRates
noncomputable section
local instance : SampleableType Goldilocks := SampleableType.ofFintype _
variable {Input Response Memory CommitMemory : Type} [DecidableEq Digest]

/-- Every recording tag in the actual Hadamard/NTT/reconstruction prefix has
the allocated source height, independently of roots and private memory. -/
theorem prefix_scoped (bundle : ClassicalGoldRoleBundle.Bundle)
    (enc : MerkleOracle.Encoding Input Digest (List Goldilocks))
    (psi : Goldilocks) (primitive : IsPrimitiveRoot psi (2^11))
    (family : PackedPBSOriginalReferences.Family 16)
    (inputs : PackedPBSDecompositionReferences.Inputs)
    (rawNTT : Fin 17 → Memory → AuthenticatedNTT.Scheme Goldilocks Input Digest Configuration Response Memory CommitMemory
      4 8 11 4 (source bundle).front (source bundle).suffix (source bundle).degree (sourceQueries bundle)
      (heights (source bundle).tag))
    (rawHadamard : AuthenticatedZeroCheck.Scheme Goldilocks (PBSHadamard.Factor 16) (PBSHadamard.Term 16)
      (Fin 4 → Fin 15 → Goldilocks) (Fin 22 → Goldilocks) Input Digest Configuration Response Memory CommitMemory
      4 18 (source bundle).front (source bundle).suffix (source bundle).degree (sourceQueries bundle)
      (heights (source bundle).tag))
    (rawFirst : Memory → AuthenticatedLinear.Scheme Goldilocks Input Digest Configuration Response Memory CommitMemory
      18 4 (source bundle).front (source bundle).suffix (source bundle).degree (sourceQueries bundle)
      (heights (source bundle).tag)) :
    CheckpointRecordScope.Scoped
      (fun tag => RecordedSourceCoherence.Shape Configuration (heights (source bundle).tag) tag =
        Skeleton.perfect (heights tag))
      (PackedPBSFirstReconstruction.program (d := 8) packed_length psi primitive family inputs
        (PackedPBSBlindSourceParameters.nttBase (source bundle) enc
          (fun slot memory => PrivateHashCallbacks.ntt (rawNTT slot memory)))
        (AuthenticatedZeroCheck.nativeScheme goldilocksModulus 2 first_le_q round_le_q nodes
          (AmbientSourceGeometry.zero (source bundle) enc (PrivateHashCallbacks.zero rawHadamard)))
        eight_le_q (256 : Goldilocks)
        (PackedPBSBlindSourceParameters.linearBase (source bundle) enc
          (fun memory => PrivateHashCallbacks.linear (rawFirst memory)))) := by
  apply PackedPBSRecordingScope.program
  · apply ZeroCheckRecordingScope.native_callbacks
    have callbacks := PrivateHashCallbacks.zero_scoped
      (fun tag => RecordedSourceCoherence.Shape Configuration (heights (source bundle).tag) tag =
        Skeleton.perfect (heights tag)) rawHadamard
    exact ⟨callbacks.commit,callbacks.firstRespond,callbacks.afterFirst,callbacks.send,
      callbacks.afterChallenge,callbacks.receiveValues,callbacks.bindValues,callbacks.openings⟩
  · intro slot memory
    have callbacks := PrivateHashCallbacks.ntt_scoped
      (fun tag => RecordedSourceCoherence.Shape Configuration (heights (source bundle).tag) tag =
        Skeleton.perfect (heights tag)) (rawNTT slot memory)
    exact ⟨callbacks.commit,callbacks.receive,callbacks.bindRows,callbacks.afterQuery,callbacks.openings⟩
  · intro memory
    have callbacks := PrivateHashCallbacks.linear_scoped
      (fun tag => RecordedSourceCoherence.Shape Configuration (heights (source bundle).tag) tag =
        Skeleton.perfect (heights tag)) (rawFirst memory)
    exact ⟨callbacks.commit,callbacks.bindRelations,callbacks.receive,callbacks.openings⟩
  · intro factor; rfl
  · intro slot memory side; rfl
  · intro memory factor; rfl

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPBSRecordingScope
