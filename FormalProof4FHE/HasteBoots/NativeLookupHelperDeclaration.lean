module
public import FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry
import all Init.Data.String.Defs
@[expose] public section

/-! Successful native preflight observes the original helper context and
retains its actual canonical binding frame in the parent before child creation. -/
namespace FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration
open NativeBrakedownContext (RowDescription Parameters)
open NativeSharedLookupParent (Oracle)
open NativePrefixCodec (Vector)
open NativeLookupRequestWire (Request)
open NativeTranscript (Transcript Observation)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

private theorem encode_append (first later : List TranscriptFrame.Frame) :
    TranscriptFrame.encodeMany (first++later) = TranscriptFrame.encodeMany first ++ TranscriptFrame.encodeMany later := by
  induction first with
  | nil => rfl
  | cons frame rest ih => simp only [List.cons_append,TranscriptFrame.encodeMany,ih,List.append_assoc]

def Declared {C : Type} (row : RowDescription C) (helper : Parameters C) (world : World)
    (history : List Observation) (parent : Transcript) : Prop :=
  ∃ digest, (run (NativeBrakedownContext.context row helper) world).run.1 = some digest ∧
    (run (NativeBrakedownContext.context row helper) world).run.2.Sublist history ∧
    ∃ (frames : List TranscriptFrame.Frame) (binding : NativeCanonicalLookupWire.Binding),
      parent.input = TranscriptFrame.encodeMany frames ∧ (∀ frame ∈ frames, TranscriptFrame.Valid frame) ∧
      binding.helper = digest ∧
      (⟨1,NativeCanonicalLookupWire.label,NativeCanonicalLookupWire.payload binding⟩ : TranscriptFrame.Frame) ∈ frames

theorem extend {C : Type} {row : RowDescription C} {helper : Parameters C} {world : World}
    {history later : List Observation} {parent next : Transcript}
    (declared : Declared row helper world history parent) (observed : history.Sublist later)
    (extension : Extends parent next) : Declared row helper world later next := by
  obtain ⟨digest,computed,logged,frames,binding,bytes,valid,same,member⟩ := declared
  obtain ⟨suffix,suffixValid,suffixBytes,_⟩ := extension
  refine ⟨digest,computed,logged.trans observed,frames++suffix,binding,?_,?_,same,List.mem_append_left _ member⟩
  · rw [suffixBytes,bytes,encode_append]
  · intro frame present
    rcases List.mem_append.mp present with old | added
    · exact valid frame old
    · exact suffixValid frame added

theorem frame {C : Type} (row : RowDescription C) (helper : Parameters C) (selected : List (Oracle C))
    (parent : Transcript) (request : Request) (world : World) (next : Transcript)
    (computed : (run (NativeSharedLookupParent.frame row helper selected parent request) world).run.1 = some next)
    (framed : Framed parent) (fits : NativeLookupParentFraming.FrameFits selected request) :
    Declared row helper world (run (NativeSharedLookupParent.frame row helper selected parent request) world).run.2 next := by
  unfold NativeSharedLookupParent.frame at computed ⊢
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at computed ⊢
  cases contexts : (run (NativeSharedLookupParent.contexts row selected) world).run.1 with
  | none => simp only [contexts,OracleProgram.run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some sources =>
    simp only [contexts,OracleProgram.run_bind,ObservationReplay.run_bind] at computed ⊢
    cases helperAt : (run (NativeBrakedownContext.context row helper) world).run.1 with
    | none => simp only [helperAt,OracleProgram.run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
    | some digest =>
      simp only [helperAt] at computed ⊢
      split at computed
      next sourceFits =>
        cases Option.some.inj computed
        let binding : NativeCanonicalLookupWire.Binding := ⟨request.config,digest,⟨sources,sourceFits⟩⟩
        obtain ⟨frames,bytes,valid⟩ := framed
        have payloadFits : (NativeCanonicalLookupWire.payload binding).length < TranscriptFrame.lengthLimit := by
          have length := NativeCanonicalMessageBounds.payload_length binding
          have count := NativeSharedLookupParent.contexts_length row selected world sources contexts
          change (NativeLookupRequestWire.configCodec.encode request.config).length+65+(9+128*selected.length) < _ at fits
          change (NativeCanonicalLookupWire.payload binding).length ≤
            (NativeLookupRequestWire.configCodec.encode request.config).length+65+(9+128*sources.length) at length
          rw [count] at length
          exact lt_of_le_of_lt length fits
        refine ⟨digest,helperAt,?_,frames++[⟨1,NativeCanonicalLookupWire.label,NativeCanonicalLookupWire.payload binding⟩],binding,?_,?_,rfl,?_⟩
        · rw [dite_eq_left sourceFits]
          simp only [OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]
          exact List.sublist_append_right _ _
        · change (NativeCanonicalLookupWire.bind parent binding).input = _
          rw [NativeCanonicalLookupWire.bind_input,bytes,encode_append]
          simp only [TranscriptFrame.encodeMany,List.append_nil]
        · intro frame member
          rcases List.mem_append.mp member with old | added
          · exact valid frame old
          · cases List.mem_singleton.mp added
            exact ⟨by change NativeCanonicalLookupWire.label.length < _; decide +kernel,payloadFits⟩
        · exact List.mem_append_right _ List.mem_cons_self
      next impossible => cases computed

theorem step {C : Type} (row : RowDescription C) (registry : List (Oracle C)) (helper : Parameters C)
    (state next : NativeSharedLookupPreflight.State) (parent : Transcript) (request : Request) (world : World)
    (computed : (run (NativeSharedLookupParent.step row registry helper state parent request) world).run.1.2 = some next)
    (framed : Framed parent) (fits : NativeLookupParentFraming.CallsFit registry [request]) :
    Declared row helper world (run (NativeSharedLookupParent.step row registry helper state parent request) world).run.2
      (run (NativeSharedLookupParent.step row registry helper state parent request) world).run.1.1 := by
  unfold NativeSharedLookupParent.step at computed ⊢
  cases selected : NativeSharedLookupParent.gather registry request.toModel.terminal.sourceSlots with
  | none => simp only [selected,OracleProgram.run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some sources =>
    simp only [selected] at computed ⊢
    cases geometry : NativeLookupBindGeometry.bind request.toModel.columns request.toModel.terminal.logicalLength helper.geometry (sources.map Oracle.geometry) with
    | none => simp only [geometry,OracleProgram.run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
    | some geometry =>
      simp only [geometry,OracleProgram.run_bind,ObservationReplay.run_bind] at computed ⊢
      cases framedAt : (run (NativeSharedLookupParent.frame row helper sources parent request) world).run.1 with
      | none => simp only [framedAt,OracleProgram.run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some framedParent =>
        simp only [framedAt] at computed ⊢
        have declared := frame row helper sources parent request world framedParent framedAt framed (fits request List.mem_cons_self sources selected)
        split
        · cases count : NativeSharedLookupPreflight.addRepetitions state.repetitions request.toModel.repetitions <;>
            simpa only [OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil] using declared
        · simpa only [OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil] using declared

theorem preflight {C : Type} (row : RowDescription C) (registry : List (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (world : World) (output : NativeSharedLookupPreflight.Output)
    (computed : (run (NativeSharedLookupParent.preflight row registry helper parent requests) world).run.1.2 = some output)
    (framed : Framed parent) (domain : NativeLookupParentFraming.Domain registry requests) :
    Declared row helper world (run (NativeSharedLookupParent.preflight row registry helper parent requests) world).run.2
      (run (NativeSharedLookupParent.preflight row registry helper parent requests) world).run.1.1 := by
  unfold NativeSharedLookupParent.preflight at computed ⊢
  split at computed
  next accepted =>
    have nonempty : requests.val ≠ [] := by
      intro empty
      simp only [empty,List.map_nil,NativeSharedLookupPreflight.registryDimensions] at accepted
      simp at accepted
    simp only [accepted,ite_true,OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run,CanonicalTranscriptSampler.run_pure] at computed
    obtain ⟨state,looped,_⟩ := Option.bind_eq_some_iff.mp computed
    let initial := NativeLookupRequestWire.bindRequests parent requests
    have initialFramed : Framed initial := NativeTranscriptFraming.of_extension framed
      (NativeTranscriptExtension.absorb parent 1 NativeLookupRequestWire.requestsLabel _
        ⟨by change NativeLookupRequestWire.requestsLabel.length < _; decide +kernel,domain.1⟩)
    obtain ⟨request,tail,requestsAt⟩ := List.exists_cons_of_ne_nil nonempty
    have earlier := looped
    rw [requestsAt] at earlier
    simp only [NativeSharedLookupParent.loop,OracleProgram.run_bind,ObservationReplay.run_bind] at earlier
    cases firstAt : (run (NativeSharedLookupParent.step row registry helper NativeSharedLookupPreflight.initial initial request) world).run.1.2 with
    | none =>
      dsimp only [initial] at firstAt
      simp only [firstAt,OracleProgram.run,CanonicalTranscriptSampler.run_pure] at earlier
      cases earlier
    | some next =>
      dsimp only [initial] at firstAt
      have declared := step row registry helper NativeSharedLookupPreflight.initial next initial request world firstAt initialFramed
        (fun selected member => domain.2 selected (by rw [requestsAt]; exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp member))))
      have extension := NativeLookupParentFraming.loop row registry helper next
        (run (NativeSharedLookupParent.step row registry helper NativeSharedLookupPreflight.initial initial request) world).run.1.1 tail world
        (fun selected member => domain.2 selected (by rw [requestsAt]; exact List.mem_cons_of_mem _ member))
      have observed : (run (NativeSharedLookupParent.step row registry helper NativeSharedLookupPreflight.initial initial request) world).run.2.Sublist
          (run (NativeSharedLookupParent.loop row registry helper NativeSharedLookupPreflight.initial initial requests.val) world).run.2 := by
        rw [requestsAt]
        simp only [NativeSharedLookupParent.loop,OracleProgram.run_bind,ObservationReplay.run_bind]
        exact List.sublist_append_left _ _
      have actual := extend declared observed extension
      simpa only [initial,requestsAt,NativeSharedLookupParent.loop,OracleProgram.run_bind,ObservationReplay.run_bind,firstAt] using actual
  next rejected => simp only [OracleProgram.run,CanonicalTranscriptSampler.run_pure] at computed; cases computed

theorem prepared {C : Type} (row : RowDescription C) (registry : Vector (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (world : World) (output : NativeSharedLookupPreflight.Output)
    (computed : (run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.1.2 = some output)
    (framed : Framed parent) (domain : NativeLookupParentFraming.Domain registry.val requests)
    (fits : 9+128*registry.val.length < TranscriptFrame.lengthLimit) :
    Declared row helper world (run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.2
      (run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.1.1 := by
  simp only [NativeSharedLookupParent.prepare,OracleProgram.run_bind,ObservationReplay.run_bind] at computed ⊢
  cases numeric : (run (NativeSharedLookupParent.preflight row registry.val helper parent requests) world).run.1.2 with
  | none => simp only [numeric,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some geometry =>
    simp only [numeric,OracleProgram.run_bind,ObservationReplay.run_bind] at computed ⊢
    have declared := preflight row registry.val helper parent requests world geometry numeric framed domain
    cases registered : (run (NativeSharedLookupParent.register row registry
      (run (NativeSharedLookupParent.preflight row registry.val helper parent requests) world).run.1.1) world).run.1 with
    | none => simp only [registered,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
    | some after =>
      simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      exact extend declared (List.sublist_append_left _ _)
        (NativeLookupParentFraming.register row registry _ world after registered fits)

theorem protocol {C S B : Type} (row : RowDescription C) (registry : Vector (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (proof : NativeSharedLookupProofData.Proof S B)
    (lookupFuel equalityFuel scalarFuel : ℕ) (world : World) (result : NativeSharedLookupBody.Bound)
    (computed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.1 = some (.bound result))
    (framed : Framed parent) (small : NativeLookupCheckedMessageBounds.Small requests) (count : registry.val.length ≤ 2^21) :
    Declared row helper world
      (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.2
      (run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.1.1 := by
  obtain ⟨geometry,launched,began,_,_,_⟩ := NativeSharedLookupExecution.bound_origin row registry helper parent requests proof
    lookupFuel equalityFuel scalarFuel world result computed
  obtain ⟨g,l,_,preparation,_,_⟩ := NativeSharedLookupParent.begin_spec row registry helper parent requests proof lookupFuel equalityFuel world _ began
  have fits : 9+128*registry.val.length < TranscriptFrame.lengthLimit :=
    lt_of_le_of_lt (show 9+128*registry.val.length ≤ 9+128*2^21 by omega)
      (by decide +kernel : 9+128*2^21 < TranscriptFrame.lengthLimit)
  have declared := prepared row registry helper parent requests world g preparation framed
    (NativeLookupCheckedMessageBounds.domain registry.val requests small) fits
  have beginLog : (run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.2.Sublist
      (run (NativeSharedLookupParent.begin row registry helper parent requests proof lookupFuel equalityFuel) world).run.2 := by
    simp only [NativeSharedLookupParent.begin,OracleProgram.run_bind,ObservationReplay.run_bind,preparation]
    exact List.sublist_append_left _ _
  have protocolLog : (run (NativeSharedLookupParent.begin row registry helper parent requests proof lookupFuel equalityFuel) world).run.2.Sublist
      (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.2 := by
    simp only [NativeSharedLookupExecution.run_protocol,began]
    exact List.sublist_append_left _ _
  exact extend declared (beginLog.trans protocolLog) (Extends.refl _)

theorem decoded_helper {C : Type} {row : RowDescription C} {helper : Parameters C} {world : World}
    {history : List Observation} {parent : Transcript} (declared : Declared row helper world history parent) :
    ∃ digest, (run (NativeBrakedownContext.context row helper) world).run.1 = some digest ∧
      (run (NativeBrakedownContext.context row helper) world).run.2.Sublist history ∧ digest ∈ NativeParentLedger.helpers parent.input := by
  obtain ⟨digest,computed,observed,frames,binding,bytes,valid,same,member⟩ := declared
  refine ⟨digest,computed,observed,?_⟩
  have decoded : TranscriptFrame.decodeAll parent.input = some frames := by
    rw [bytes]
    exact TranscriptFrame.decodeAll_encodeMany frames valid
  rw [←same]
  exact NativeParentLedger.helpers_frame parent.input frames decoded _ member binding.helper
    (NativeParentInputView.frameHelper_complete binding)

theorem realized {C S B : Type} (row : RowDescription C) (registry : Vector (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (proof : NativeSharedLookupProofData.Proof S B)
    (lookupFuel equalityFuel scalarFuel : ℕ) (world : World) (result : NativeSharedLookupBody.Bound)
    (computed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.1 = some (.bound result))
    (framed : Framed parent) (small : NativeLookupCheckedMessageBounds.Small requests) (count : registry.val.length ≤ 2^21) :
    ∃ digest, (run (NativeBrakedownContext.context row helper) world).run.1 = some digest ∧
      (run (NativeBrakedownContext.context row helper) world).run.2.Sublist
        (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.2 ∧
      ∃ index, NativeSeedAncestry.Realized world
        (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.2
        (NativeLookupCheckedSeedAncestry.seedInput row registry helper parent requests proof world) index (.helper digest) := by
  obtain ⟨digest,helperAt,logged,frames,binding,bytes,valid,same,member⟩ :=
    protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result computed framed small count
  obtain ⟨geometry,launched,_,_,executed,_⟩ := NativeSharedLookupExecution.bound_origin row registry helper parent requests proof
    lookupFuel equalityFuel scalarFuel world result computed
  have launch := NativeSharedLookupChild.launch_spec requests.property.le (NativeSharedLookupParent.models requests) .retain
    (registry.val.map Oracle.geometry) geometry proof lookupFuel equalityFuel _ world launched.1 launched.2 executed
  have accepted : NativeSharedLookupProofShape.Accepted (registry.val.map Oracle.geometry) (requests.val.map Request.toModel)
      geometry proof.helperOpenings.val.length proof.values := by
    simpa only [NativeSharedLookupParent.models_list] using launch.2.1
  have packet := NativeLookupCheckedMessageBounds.packet_domain _ requests geometry proof accepted small
  refine ⟨digest,helperAt,logged,?_⟩
  rw [←same]
  exact NativeForkAncestry.start_helper world _ _ frames proof.multiplicities bytes valid packet.1 packet.2
    (NativeRegistryAncestry.bound_start row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result computed) binding member

theorem realized_in {A C S B : Type} (program : Program A) (row : RowDescription C)
    (registry : Vector (Oracle C)) (helper : Parameters C) (parent : Transcript) (requests : Vector Request)
    (proof : NativeSharedLookupProofData.Proof S B) (lookupFuel equalityFuel scalarFuel : ℕ) (world : World) (result : NativeSharedLookupBody.Bound)
    (computed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.1 = some (.bound result))
    (observed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.2.Sublist
      (run program world).run.2)
    (framed : Framed parent) (small : NativeLookupCheckedMessageBounds.Small requests) (count : registry.val.length ≤ 2^21) :
    ∃ digest, (run (NativeBrakedownContext.context row helper) world).run.1 = some digest ∧
      (run (NativeBrakedownContext.context row helper) world).run.2.Sublist (run program world).run.2 ∧
      ∃ index, NativeSeedAncestry.Realized world (run program world).run.2
        (NativeLookupCheckedSeedAncestry.seedInput row registry helper parent requests proof world) index (.helper digest) := by
  obtain ⟨digest,computedHelper,logged,index,fact⟩ := realized row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result
    computed framed small count
  exact ⟨digest,computedHelper,logged.trans observed,SeedAncestryEmbedding.realized_sublist observed fact⟩

end
end FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration
