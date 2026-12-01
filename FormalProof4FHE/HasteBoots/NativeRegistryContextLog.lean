module
public import FormalProof4FHE.HasteBoots.SelectedSourceContext
@[expose] public section

/-! Successful native registration and protocol execution retain the
original registry context calls in their actual ordered observation log. -/
namespace FormalProof4FHE.HasteBoots.NativeRegistryContextLog
open NativeBrakedownContext (RowDescription Parameters)
open NativeSharedLookupParent (Oracle)
open NativePrefixCodec (Vector)
open NativeLookupRequestWire (Request)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem register {C : Type} (row : RowDescription C) (registry : Vector (Oracle C)) (parent : Transcript)
    (world : World) (after : Transcript)
    (computed : (run (NativeSharedLookupParent.register row registry parent) world).run.1 = some after) :
    (run (NativeSharedLookupParent.register row registry parent) world).run.2 =
      (run (NativeSharedLookupParent.contexts row registry.val) world).run.2 := by
  unfold NativeSharedLookupParent.register at computed ⊢
  by_cases empty : registry.val = []
  · simp only [empty,ite_true] at computed
    cases computed
  · simp only [ite_eq_right empty,OracleProgram.run_bind,ObservationReplay.run_bind] at computed ⊢
    cases contexts : (run (NativeSharedLookupParent.contexts row registry.val) world).run.1 <;>
      simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    split <;> simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]

theorem prepare {C : Type} (row : RowDescription C) (registry : Vector (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (world : World) (geometry : NativeSharedLookupPreflight.Output)
    (computed : (run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.1.2 = some geometry) :
    (run (NativeSharedLookupParent.contexts row registry.val) world).run.2.Sublist
      (run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.2 := by
  simp only [NativeSharedLookupParent.prepare,OracleProgram.run_bind,ObservationReplay.run_bind] at computed ⊢
  cases numeric : (run (NativeSharedLookupParent.preflight row registry.val helper parent requests) world).run.1.2 with
  | none => simp only [numeric,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some result =>
    simp only [numeric,OracleProgram.run_bind,ObservationReplay.run_bind] at computed ⊢
    cases registered : (run (NativeSharedLookupParent.register row registry
      (run (NativeSharedLookupParent.preflight row registry.val helper parent requests) world).run.1.1) world).run.1 with
    | none => simp only [registered,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
    | some after =>
      simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      rw [register row registry _ world after registered]
      exact List.sublist_append_right _ _

theorem protocol {C S B : Type} (row : RowDescription C) (registry : Vector (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (proof : NativeSharedLookupProofData.Proof S B)
    (lookupFuel equalityFuel scalarFuel : ℕ) (world : World) (result : NativeSharedLookupBody.Bound)
    (computed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.1 = some (.bound result)) :
    (run (NativeSharedLookupParent.contexts row registry.val) world).run.2.Sublist
      (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.2 := by
  obtain ⟨geometry,launched,began,_,_,_⟩ := NativeSharedLookupExecution.bound_origin row registry helper parent requests proof
    lookupFuel equalityFuel scalarFuel world result computed
  obtain ⟨g,l,_,prepared,_,_⟩ := NativeSharedLookupParent.begin_spec row registry helper parent requests proof lookupFuel equalityFuel world _ began
  have earlier := prepare row registry helper parent requests world g prepared
  have beginLog : (run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.2.Sublist
      (run (NativeSharedLookupParent.begin row registry helper parent requests proof lookupFuel equalityFuel) world).run.2 := by
    simp only [NativeSharedLookupParent.begin,OracleProgram.run_bind,ObservationReplay.run_bind,prepared]
    exact List.sublist_append_left _ _
  have later : (run (NativeSharedLookupParent.begin row registry helper parent requests proof lookupFuel equalityFuel) world).run.2.Sublist
      (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.2 := by
    simp only [NativeSharedLookupExecution.run_protocol,began]
    exact List.sublist_append_left _ _
  exact earlier.trans (beginLog.trans later)

theorem source {C S B : Type} (row : RowDescription C) (registry : Vector (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (proof : NativeSharedLookupProofData.Proof S B)
    (lookupFuel equalityFuel scalarFuel : ℕ) (world : World) (result : NativeSharedLookupBody.Bound)
    (computed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.1 = some (.bound result))
    (entry : Oracle C) (member : entry ∈ registry.val) :
    (run (NativeBrakedownContext.context row entry.parameters) world).run.2.Sublist
      (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.2 := by
  obtain ⟨sources,contexts,_⟩ := NativeRegistryAncestry.bound_registration row registry helper parent requests proof
    lookupFuel equalityFuel scalarFuel world result computed
  exact (SelectedSourceContext.contexts_log row registry.val world sources.val contexts entry member).trans
    (protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result computed)

end
end FormalProof4FHE.HasteBoots.NativeRegistryContextLog
