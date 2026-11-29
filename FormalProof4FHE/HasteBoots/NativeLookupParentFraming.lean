module

public import FormalProof4FHE.HasteBoots.NativeCanonicalMessageBounds
public import FormalProof4FHE.HasteBoots.NativeTranscriptFraming
import all Init.Data.String.Defs
@[expose] public section

/-! The original parent preflight preserves framed ancestry on successful
and rejected numeric/context branches. All size bounds are on original
request/configuration bytes and selected slot counts, before any oracle answer. -/
namespace FormalProof4FHE.HasteBoots.NativeLookupParentFraming
open NativeSharedLookupParent (Oracle)
open NativeBrakedownContext (RowDescription Parameters)
open NativePrefixCodec (Vector)
open NativeLookupRequestWire (Request)
open NativeTranscript (Transcript)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def FrameFits {C : Type} (selected : List (Oracle C)) (request : Request) : Prop :=
  (NativeLookupRequestWire.configCodec.encode request.config).length + 65 + (9 + 128 * selected.length) < TranscriptFrame.lengthLimit

def CallsFit {C : Type} (registry : List (Oracle C)) (requests : List Request) : Prop :=
  ∀ request ∈ requests, ∀ selected, NativeSharedLookupParent.gather registry request.toModel.terminal.sourceSlots = some selected → FrameFits selected request

def Domain {C : Type} (registry : List (Oracle C)) (requests : Vector Request) : Prop :=
  (NativeLookupRequestWire.requestsCodec.encode requests).length < TranscriptFrame.lengthLimit ∧ CallsFit registry requests.val

private structure Rules (relation : Transcript → Transcript → Prop) : Prop where
  refl : ∀ state, relation state state
  trans : ∀ {first middle last}, relation first middle → relation middle last → relation first last
  bind : ∀ parent (binding : NativeCanonicalLookupWire.Binding),
    (NativeLookupRequestWire.configCodec.encode binding.config).length + 65 +
      (9 + 128 * binding.sources.val.length) < TranscriptFrame.lengthLimit →
    relation parent (NativeCanonicalLookupWire.bind parent binding)
  requests : ∀ parent (requests : Vector Request),
    (NativeLookupRequestWire.requestsCodec.encode requests).length < TranscriptFrame.lengthLimit →
    relation parent (NativeTranscript.appendBytes parent NativeLookupRequestWire.requestsLabel
      (NativeLookupRequestWire.requestsCodec.encode requests))
  registry : ∀ parent (sources : Vector NativeCanonicalLookupWire.Source),
    9 + 128 * sources.val.length < TranscriptFrame.lengthLimit →
    relation parent (NativeCanonicalLookupWire.registry parent sources)

private theorem extends_rules : Rules Extends where
  refl := Extends.refl
  trans := Extends.trans
  bind := NativeCanonicalMessageBounds.bind_extension
  registry := NativeCanonicalMessageBounds.registry_extension
  requests := fun parent requests fits => NativeTranscriptExtension.absorb parent 1 NativeLookupRequestWire.requestsLabel
    (NativeLookupRequestWire.requestsCodec.encode requests)
    ⟨by change NativeLookupRequestWire.requestsLabel.length < _; decide +kernel, fits⟩

private theorem frame_using {C : Type} {relation : Transcript → Transcript → Prop} (rules : Rules relation) (row : RowDescription C) (helper : Parameters C) (selected : List (Oracle C))
    (parent : Transcript) (request : Request) (world : World) (next : Transcript)
    (success : (run (NativeSharedLookupParent.frame row helper selected parent request) world).run.1 = some next)
    (fits : FrameFits selected request) : relation parent next := by
  simp only [NativeSharedLookupParent.frame,OracleProgram.run_bind,ObservationReplay.run_bind] at success
  cases contexts : (run (NativeSharedLookupParent.contexts row selected) world).run.1 with
  | none => simp only [contexts,OracleProgram.run,CanonicalTranscriptSampler.run_pure] at success; contradiction
  | some sources =>
    simp only [contexts,OracleProgram.run_bind,ObservationReplay.run_bind] at success
    cases helperContext : (run (NativeBrakedownContext.context row helper) world).run.1 with
    | none => simp only [helperContext,OracleProgram.run,CanonicalTranscriptSampler.run_pure] at success; contradiction
    | some digest =>
      simp only [helperContext] at success
      split at success
      next count =>
        have same := Option.some.inj success
        rw [← same]
        apply rules.bind
        change (NativeLookupRequestWire.configCodec.encode request.config).length + 65 + (9 + 128 * sources.length) < _
        rw [NativeCanonicalMessageBounds.contexts_length row selected world sources contexts]
        exact fits
      next => contradiction

private theorem step_using {C : Type} {relation : Transcript → Transcript → Prop} (rules : Rules relation) (row : RowDescription C) (registry : List (Oracle C)) (helper : Parameters C)
    (state : NativeSharedLookupPreflight.State) (parent : Transcript) (request : Request) (world : World)
    (fits : CallsFit registry [request]) :
    relation parent (run (NativeSharedLookupParent.step row registry helper state parent request) world).run.1.1 := by
  unfold NativeSharedLookupParent.step
  cases selected : NativeSharedLookupParent.gather registry request.toModel.terminal.sourceSlots with
  | none => exact rules.refl _
  | some entries =>
    simp only []
    cases geometry : NativeLookupBindGeometry.bind request.toModel.columns request.toModel.terminal.logicalLength helper.geometry (entries.map Oracle.geometry) with
    | none => exact rules.refl _
    | some geometry =>
      simp only []
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
      cases framed : (run (NativeSharedLookupParent.frame row helper entries parent request) world).run.1 with
      | none => exact rules.refl _
      | some next =>
        have extended := frame_using rules row helper entries parent request world next framed (fits request (by simp) entries selected)
        simp only []
        split
        · cases NativeSharedLookupPreflight.addRepetitions state.repetitions request.toModel.repetitions <;> exact extended
        · exact extended

private theorem loop_using {C : Type} {relation : Transcript → Transcript → Prop} (rules : Rules relation) (row : RowDescription C) (registry : List (Oracle C)) (helper : Parameters C)
    (state : NativeSharedLookupPreflight.State) (parent : Transcript) (requests : List Request) (world : World)
    (fits : CallsFit registry requests) :
    relation parent (run (NativeSharedLookupParent.loop row registry helper state parent requests) world).run.1.1 := by
  induction requests generalizing state parent with
  | nil => exact rules.refl _
  | cons request rest ih =>
    have first := step_using rules row registry helper state parent request world (fun selected member => fits selected (by rcases List.mem_singleton.mp member with rfl; exact List.mem_cons_self))
    simp only [NativeSharedLookupParent.loop,OracleProgram.run_bind,ObservationReplay.run_bind]
    cases updated : (run (NativeSharedLookupParent.step row registry helper state parent request) world).run.1.2 with
    | none => exact first
    | some next =>
      exact rules.trans first (ih next _ (fun selected member => fits selected (List.mem_cons_of_mem request member)))

private theorem preflight_using {C : Type} {relation : Transcript → Transcript → Prop} (rules : Rules relation) (row : RowDescription C) (registry : List (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (world : World) (domain : Domain registry requests) :
    relation parent (run (NativeSharedLookupParent.preflight row registry helper parent requests) world).run.1.1 := by
  unfold NativeSharedLookupParent.preflight
  split
  · simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
    apply rules.trans ?_ (loop_using rules row registry helper NativeSharedLookupPreflight.initial _ requests.val world domain.2)
    exact rules.requests parent requests domain.1
  · exact rules.refl _

private theorem register_using {C : Type} {relation : Transcript → Transcript → Prop} (rules : Rules relation) (row : RowDescription C) (registry : Vector (Oracle C)) (parent : Transcript)
    (world : World) (next : Transcript)
    (success : (run (NativeSharedLookupParent.register row registry parent) world).run.1 = some next)
    (fits : 9 + 128 * registry.val.length < TranscriptFrame.lengthLimit) : relation parent next := by
  obtain ⟨sources,computed,rfl⟩ := NativeRegistryAncestry.register_spec row registry parent world next success
  apply rules.registry
  rw [NativeCanonicalMessageBounds.contexts_length row registry.val world sources.val computed]
  exact fits

private theorem prepared_using {C : Type} {relation : Transcript → Transcript → Prop} (rules : Rules relation) (row : RowDescription C) (registry : Vector (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (world : World)
    (domain : Domain registry.val requests) (registryFits : 9 + 128 * registry.val.length < TranscriptFrame.lengthLimit) :
    relation parent (run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.1.1 := by
  have earlier := preflight_using rules row registry.val helper parent requests world domain
  simp only [NativeSharedLookupParent.prepare,OracleProgram.run_bind,ObservationReplay.run_bind]
  cases numeric : (run (NativeSharedLookupParent.preflight row registry.val helper parent requests) world).run.1.2 with
  | none => exact earlier
  | some geometry =>
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
    cases registered : (run (NativeSharedLookupParent.register row registry (run (NativeSharedLookupParent.preflight row registry.val helper parent requests) world).run.1.1) world).run.1 with
    | none => exact earlier
    | some next => exact rules.trans earlier (register_using rules row registry _ world next registered registryFits)

theorem frame {C : Type} (row : RowDescription C) (helper : Parameters C) (selected : List (Oracle C))
    (parent : Transcript) (request : Request) (world : World) (next : Transcript)
    (success : (run (NativeSharedLookupParent.frame row helper selected parent request) world).run.1 = some next)
    (fits : FrameFits selected request) : Extends parent next :=
  frame_using extends_rules row helper selected parent request world next success fits

theorem step {C : Type} (row : RowDescription C) (registry : List (Oracle C)) (helper : Parameters C)
    (state : NativeSharedLookupPreflight.State) (parent : Transcript) (request : Request) (world : World)
    (fits : CallsFit registry [request]) :
    Extends parent (run (NativeSharedLookupParent.step row registry helper state parent request) world).run.1.1 :=
  step_using extends_rules row registry helper state parent request world fits

theorem loop {C : Type} (row : RowDescription C) (registry : List (Oracle C)) (helper : Parameters C)
    (state : NativeSharedLookupPreflight.State) (parent : Transcript) (requests : List Request) (world : World)
    (fits : CallsFit registry requests) :
    Extends parent (run (NativeSharedLookupParent.loop row registry helper state parent requests) world).run.1.1 :=
  loop_using extends_rules row registry helper state parent requests world fits

theorem preflight {C : Type} (row : RowDescription C) (registry : List (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (world : World) (domain : Domain registry requests) :
    Extends parent (run (NativeSharedLookupParent.preflight row registry helper parent requests) world).run.1.1 :=
  preflight_using extends_rules row registry helper parent requests world domain

theorem register {C : Type} (row : RowDescription C) (registry : Vector (Oracle C)) (parent : Transcript)
    (world : World) (next : Transcript)
    (success : (run (NativeSharedLookupParent.register row registry parent) world).run.1 = some next)
    (fits : 9 + 128 * registry.val.length < TranscriptFrame.lengthLimit) : Extends parent next :=
  register_using extends_rules row registry parent world next success fits

theorem prepared {C : Type} (row : RowDescription C) (registry : Vector (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (world : World)
    (domain : Domain registry.val requests) (registryFits : 9 + 128 * registry.val.length < TranscriptFrame.lengthLimit) :
    Extends parent (run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.1.1 :=
  prepared_using extends_rules row registry helper parent requests world domain registryFits

open NativeTranscriptFraming (AvoidingExtension)

def Marker (marker : TranscriptFrame.Frame) : Prop :=
  marker.label ≠ NativeCanonicalLookupWire.label ∧
  marker.label ≠ NativeCanonicalLookupWire.registryLabel ∧
  marker.label ≠ NativeLookupRequestWire.requestsLabel

private theorem avoiding_rules (marker : TranscriptFrame.Frame) (safe : Marker marker) :
    Rules (AvoidingExtension marker) where
  refl := fun _ => ⟨[], by simp, by simp [TranscriptFrame.encodeMany], rfl, by simp⟩
  trans := AvoidingExtension.trans
  bind := fun parent binding fits =>
    AvoidingExtension.absorb marker parent ⟨1, NativeCanonicalLookupWire.label, _⟩
      ⟨by change NativeCanonicalLookupWire.label.length < _; decide +kernel,
        lt_of_le_of_lt (NativeCanonicalMessageBounds.payload_length binding) fits⟩
      (fun equal => safe.1 (congrArg (·.label) equal))
  registry := fun parent sources fits =>
    AvoidingExtension.absorb marker parent ⟨1, NativeCanonicalLookupWire.registryLabel, _⟩
      ⟨by change NativeCanonicalLookupWire.registryLabel.length < _; decide +kernel,
        lt_of_le_of_lt (NativeCanonicalMessageBounds.sources_length sources) fits⟩
      (fun equal => safe.2.1 (congrArg (·.label) equal))
  requests := fun parent requests fits =>
    AvoidingExtension.absorb marker parent ⟨1, NativeLookupRequestWire.requestsLabel, _⟩
      ⟨by change NativeLookupRequestWire.requestsLabel.length < _; decide +kernel, fits⟩
      (fun equal => safe.2.2 (congrArg (·.label) equal))

theorem prepared_avoiding {C : Type} (row : RowDescription C) (registry : Vector (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (world : World)
    (domain : Domain registry.val requests) (registryFits : 9 + 128 * registry.val.length < TranscriptFrame.lengthLimit)
    (marker : TranscriptFrame.Frame) (safe : Marker marker) :
    AvoidingExtension marker parent (run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.1.1 :=
  prepared_using (avoiding_rules marker safe) row registry helper parent requests world domain registryFits

end
end FormalProof4FHE.HasteBoots.NativeLookupParentFraming
