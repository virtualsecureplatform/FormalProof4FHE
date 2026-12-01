module
public import FormalProof4FHE.HasteBoots.NativeGoldLookupParentExtension
public import FormalProof4FHE.HasteBoots.SeedAncestryEmbedding
@[expose] public section

/-! Original registered slots become executed seed-source facts. Checked
request sizes, launch multiplicities and the incoming framed parent derive
all allocation domains; enclosing logs recompute actual first exposures. -/
namespace FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry
open NativePrefixCodec (Vector)
open NativeBrakedownContext (RowDescription Parameters)
open NativeSharedLookupParent (Oracle models)
open NativeLookupRequestWire (Request)
open NativeCanonicalLookupWire (Source)
open NativeTranscript (Transcript)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (Input World)
open NativeSharedLookupBody (Bound)
open OracleProgram (Program run)
noncomputable section

def seedInput {C S B : Type} (row : RowDescription C) (registry : Vector (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (proof : NativeSharedLookupProofData.Proof S B) (world : World) : Input :=
  NativeForkAncestry.seedInput (NativeSharedLookupChild.prepare
    (run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.1.1 proof.multiplicities)
    NativeSharedLookupChild.childLabel NativeSharedLookupChild.childContext

theorem protocol {C S B : Type} (row : RowDescription C) (registry : Vector (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (proof : NativeSharedLookupProofData.Proof S B)
    (lookupFuel equalityFuel scalarFuel : ℕ) (world : World) (result : Bound)
    (computed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.1 = some (.bound result))
    (framed : Framed parent) (small : NativeLookupCheckedMessageBounds.Small requests) (count : registry.val.length ≤ 2^21) :
    ∃ sources : Vector Source,
      (run (NativeSharedLookupParent.contexts row registry.val) world).run.1 = some sources.val ∧
      List.Forall₂ (fun entry source => (run (NativeBrakedownContext.context row entry.parameters) world).run.1 = some source.1 ∧
        source.2 = entry.root) registry.val sources.val ∧
      ∀ key ∈ sources.val, ∃ index, NativeSeedAncestry.Realized world
        (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.2
        (seedInput row registry helper parent requests proof world) index (.source key) := by
  obtain ⟨geometry,launched,_,_,executed,_⟩ := NativeSharedLookupExecution.bound_origin row registry helper parent requests proof
    lookupFuel equalityFuel scalarFuel world result computed
  have launch := NativeSharedLookupChild.launch_spec requests.property.le (models requests) .retain
    (registry.val.map Oracle.geometry) geometry proof lookupFuel equalityFuel _ world launched.1 launched.2 executed
  have accepted : NativeSharedLookupProofShape.Accepted (registry.val.map Oracle.geometry) (requests.val.map Request.toModel)
      geometry proof.helperOpenings.val.length proof.values := by
    simpa only [NativeSharedLookupParent.models_list] using launch.2.1
  have packet := NativeLookupCheckedMessageBounds.packet_domain _ requests geometry proof accepted small
  have before := NativeTranscriptFraming.of_extension framed
    (NativeLookupParentFraming.preflight row registry.val helper parent requests world
      (NativeLookupCheckedMessageBounds.domain registry.val requests small))
  obtain ⟨sources,contexts,registered⟩ := NativeRegistryAncestry.bound_registered_sources row registry helper parent requests proof
    lookupFuel equalityFuel scalarFuel world result computed
  have ordered := NativeRegistryAncestry.contexts_order row registry.val world sources.val contexts
  have registrySize := NativeCanonicalMessageBounds.sources_length sources
  have fits : (NativeCanonicalLookupWire.sourcesCodec.encode sources).length < TranscriptFrame.lengthLimit := by
    have length : sources.val.length ≤ 2^21 := ordered.length_eq.symm.le.trans count
    exact lt_of_le_of_lt (show (NativeCanonicalLookupWire.sourcesCodec.encode sources).length ≤ 9+128*2^21 by omega)
      (by decide +kernel : 9+128*2^21 < TranscriptFrame.lengthLimit)
  obtain ⟨frames,bytes,valid⟩ := before
  exact ⟨sources,contexts,ordered,registered frames bytes valid fits packet.1 packet.2⟩

theorem protocol_in {A C S B : Type} (program : Program A) (row : RowDescription C)
    (registry : Vector (Oracle C)) (helper : Parameters C) (parent : Transcript) (requests : Vector Request)
    (proof : NativeSharedLookupProofData.Proof S B) (lookupFuel equalityFuel scalarFuel : ℕ) (world : World) (result : Bound)
    (computed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.1 = some (.bound result))
    (observed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.2.Sublist
      (run program world).run.2)
    (framed : Framed parent) (small : NativeLookupCheckedMessageBounds.Small requests) (count : registry.val.length ≤ 2^21) :
    ∃ sources : Vector Source,
      (run (NativeSharedLookupParent.contexts row registry.val) world).run.1 = some sources.val ∧
      List.Forall₂ (fun entry source => (run (NativeBrakedownContext.context row entry.parameters) world).run.1 = some source.1 ∧
        source.2 = entry.root) registry.val sources.val ∧
      ∀ key ∈ sources.val, ∃ index, NativeSeedAncestry.Realized world (run program world).run.2
        (seedInput row registry helper parent requests proof world) index (.source key) := by
  obtain ⟨sources,contexts,ordered,realized⟩ := protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel
    world result computed framed small count
  refine ⟨sources,contexts,ordered,?_⟩
  intro key member
  obtain ⟨index,ancestry⟩ := realized key member
  exact SeedAncestryEmbedding.realized_sublist observed ancestry

end
end FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry
