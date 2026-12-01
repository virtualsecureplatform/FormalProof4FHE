module
public import FormalProof4FHE.HasteBoots.CheckedBatchMetadataSize
@[expose] public section

/-! Original source-claim pushes emit bounded frames when their literal
binding check succeeds. Parameter initialization and existing profile widths
supply the required header bounds; no future source-parent frames are inputs. -/
namespace FormalProof4FHE.HasteBoots.AllocatedSourceClaimFraming
open NativePrefixCodec (Vector)
open NativeSharedLookupParent (Oracle)
open NativeBrakedownContext (RowDescription)
open NativeGoldPcsWire (Query)
open NativeLookupRequestWire (Row Request)
open NativeTranscriptExtension (Extends)
open NativeSharedSourceClaims (Progress)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def RegistrySmall {C : Type} (registry : Vector (Oracle C)) : Prop :=
  ∀ slot : Fin registry.val.length, (registry.val.get slot).parameters.width.val ≤ 4 ∧
    (registry.val.get slot).parameters.numVariables.val < 64

theorem checked_fits {C : Type} (parameters : NativeBrakedownContext.Parameters C) (query : Query) (values : Row)
    (small : parameters.width.val ≤ 4 ∧ parameters.numVariables.val < 64)
    (checked : NativeGoldPcsBinding.check parameters query values = true) : NativeSourceClaimFraming.Fits query values := by
  have bound := CheckedPcsMetadataSize.opening_length parameters (fun _ => 0) query values small.1 small.2 checked
  rw [NativeGoldPcsWire.opening_encode] at bound
  simp only [List.length_append,List.length_ofFn] at bound
  apply lt_of_le_of_lt (show 18+(NativeGoldPcsWire.queryCodec.encode query).length+
    (NativeLookupRequestWire.rowCodec.encode values).length ≤ 20548 from by omega)
    (by decide +kernel : 20548 < TranscriptFrame.lengthLimit)

private structure Rules {C : Type} (registry : Vector (Oracle C))
    (relation : NativeTranscript.Transcript → NativeTranscript.Transcript → Prop) : Prop where
  refl : ∀ state, relation state state
  trans : ∀ {first middle last}, relation first middle → relation middle last → relation first last
  push : ∀ state slot query values, NativeSourceClaimFraming.Fits query values →
    relation state.parent (NativeDeferredOpeningBatch.push registry state slot query values).1.parent

private theorem extends_rules {C : Type} (registry : Vector (Oracle C)) : Rules registry Extends :=
  ⟨Extends.refl, Extends.trans, NativeSourceClaimFraming.push_extension registry⟩

private theorem push_extension_using {C : Type} {relation : NativeTranscript.Transcript → NativeTranscript.Transcript → Prop} (registry : Vector (Oracle C)) (small : RegistrySmall registry) (rules : Rules registry relation)
    (state : NativeDeferredOpeningBatch.State) (slot : NativeUsizeMessage.Usize) (query : Query) (values : Row) :
    relation state.parent (NativeDeferredOpeningBatch.push registry state slot query values).1.parent := by
  cases found : registry.val[slot.val]? with
  | none =>
    simp only [NativeDeferredOpeningBatch.push,found]
    exact rules.refl _
  | some oracle =>
    by_cases checked : NativeGoldPcsBinding.check oracle.parameters query values = true
    · obtain ⟨inside,same⟩ := List.getElem?_eq_some_iff.mp found
      have bounds : oracle.parameters.width.val ≤ 4 ∧ oracle.parameters.numVariables.val < 64 := by
        simpa only [List.get_eq_getElem,same] using small ⟨slot.val,inside⟩
      exact rules.push state slot query values (checked_fits oracle.parameters query values bounds checked)
    · simp only [NativeDeferredOpeningBatch.push,found,checked]
      exact rules.refl _

private theorem after_context_using {C : Type} {relation : NativeTranscript.Transcript → NativeTranscript.Transcript → Prop} (registry : Vector (Oracle C)) (small : RegistrySmall registry) (rules : Rules registry relation)
    (query : Query) (values : Vector Row) (slot : Fin registry.val.length) (before : Progress)
    (context : Option NativeRootMessage.Digest) :
    relation before.state.parent (NativeSharedSourceClaims.afterContext registry query values slot before context).progress.state.parent := by
  cases context with
  | none => exact rules.refl _
  | some digest =>
    simp only [NativeSharedSourceClaims.afterContext]
    split
    · exact rules.refl _
    next row found =>
      split
      · split <;> exact rules.refl _
      · have extended := push_extension_using registry small rules before.state ⟨slot.val,lt_of_lt_of_le slot.isLt registry.property.le⟩ query row
        split <;> exact extended

private theorem step_using {C : Type} {relation : NativeTranscript.Transcript → NativeTranscript.Transcript → Prop} (description : RowDescription C) (registry : Vector (Oracle C)) (small : RegistrySmall registry) (rules : Rules registry relation)
    (requests : Vector Request) (query : Query) (values : Vector Row) (slot : Fin registry.val.length)
    (before : Progress) (world : World) :
    relation before.state.parent (run (NativeSharedSourceClaims.step description registry requests query values slot before) world).run.1.progress.state.parent := by
  unfold NativeSharedSourceClaims.step
  split
  · simp only [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run,CanonicalTranscriptSampler.run_pure]
    exact after_context_using registry small rules query values slot before _
  · exact rules.refl _

private theorem loop_using {C : Type} {relation : NativeTranscript.Transcript → NativeTranscript.Transcript → Prop} (description : RowDescription C) (registry : Vector (Oracle C)) (small : RegistrySmall registry) (rules : Rules registry relation)
    (requests : Vector Request) (query : Query) (values : Vector Row) (slots : List (Fin registry.val.length))
    (before : Progress) (world : World) :
    relation before.state.parent (run (NativeSharedSourceClaims.loop description registry requests query values slots before) world).run.1.progress.state.parent := by
  induction slots generalizing before with
  | nil => exact rules.refl _
  | cons slot rest ih =>
    have extended := step_using description registry small rules requests query values slot before world
    simp only [NativeSharedSourceClaims.loop,OracleProgram.run_bind,ObservationReplay.run_bind]
    cases outcome : (run (NativeSharedSourceClaims.step description registry requests query values slot before) world).run.1 with
    | stopped progress reason => simpa only [outcome,OracleProgram.run,CanonicalTranscriptSampler.run_pure,NativeSharedSourceClaims.Result.progress] using extended
    | done after =>
      have first : relation before.state.parent after.state.parent := by
        simpa only [outcome,NativeSharedSourceClaims.Result.progress] using extended
      exact rules.trans first (ih after)

private theorem program_using {C : Type} {relation : NativeTranscript.Transcript → NativeTranscript.Transcript → Prop} (description : RowDescription C) (registry : Vector (Oracle C)) (small : RegistrySmall registry) (rules : Rules registry relation)
    (requests : Vector Request) (query : Query) (values : Vector Row) (state : NativeDeferredOpeningBatch.State) (world : World) :
    relation state.parent (run (NativeSharedSourceClaims.program description registry requests query values state) world).run.1.progress.state.parent :=
  loop_using description registry small rules requests query values _ ⟨state,[]⟩ world

theorem push_extension {C : Type} (registry : Vector (Oracle C)) (small : RegistrySmall registry)
    (state : NativeDeferredOpeningBatch.State) (slot : NativeUsizeMessage.Usize) (query : Query) (values : Row) :
    Extends state.parent (NativeDeferredOpeningBatch.push registry state slot query values).1.parent :=
  push_extension_using registry small (extends_rules registry) state slot query values

theorem after_context {C : Type} (registry : Vector (Oracle C)) (small : RegistrySmall registry)
    (query : Query) (values : Vector Row) (slot : Fin registry.val.length) (before : Progress)
    (context : Option NativeRootMessage.Digest) :
    Extends before.state.parent (NativeSharedSourceClaims.afterContext registry query values slot before context).progress.state.parent :=
  after_context_using registry small (extends_rules registry) query values slot before context

theorem step {C : Type} (description : RowDescription C) (registry : Vector (Oracle C)) (small : RegistrySmall registry)
    (requests : Vector Request) (query : Query) (values : Vector Row) (slot : Fin registry.val.length)
    (before : Progress) (world : World) :
    Extends before.state.parent (run (NativeSharedSourceClaims.step description registry requests query values slot before) world).run.1.progress.state.parent :=
  step_using description registry small (extends_rules registry) requests query values slot before world

theorem loop {C : Type} (description : RowDescription C) (registry : Vector (Oracle C)) (small : RegistrySmall registry)
    (requests : Vector Request) (query : Query) (values : Vector Row) (slots : List (Fin registry.val.length))
    (before : Progress) (world : World) :
    Extends before.state.parent (run (NativeSharedSourceClaims.loop description registry requests query values slots before) world).run.1.progress.state.parent :=
  loop_using description registry small (extends_rules registry) requests query values slots before world

theorem program {C : Type} (description : RowDescription C) (registry : Vector (Oracle C)) (small : RegistrySmall registry)
    (requests : Vector Request) (query : Query) (values : Vector Row) (state : NativeDeferredOpeningBatch.State) (world : World) :
    Extends state.parent (run (NativeSharedSourceClaims.program description registry requests query values state) world).run.1.progress.state.parent :=
  program_using description registry small (extends_rules registry) requests query values state world

theorem program_avoiding {C : Type} (description : RowDescription C) (registry : Vector (Oracle C)) (small : RegistrySmall registry)
    (requests : Vector Request) (query : Query) (values : Vector Row) (state : NativeDeferredOpeningBatch.State) (world : World)
    (marker : TranscriptFrame.Frame) (safe : marker.label ≠ NativeDeferredOpeningBatch.claimLabel) :
    NativeTranscriptFraming.AvoidingExtension marker state.parent (run (NativeSharedSourceClaims.program description registry requests query values state) world).run.1.progress.state.parent :=
  program_using (relation := NativeTranscriptFraming.AvoidingExtension marker) description registry small
    ⟨fun _ => ⟨[], by simp, by simp [TranscriptFrame.encodeMany], rfl, by simp⟩,
      NativeTranscriptFraming.AvoidingExtension.trans,
      fun state slot query values fits => NativeSourceClaimFraming.push_avoiding registry state slot query values fits marker safe⟩
    requests query values state world

theorem allocated_small {ctx : NativeGoldHelperVerification.Context (Vector NativeGoldBatchOpening.Opening)}
    (allocation : AllocatedFamilyFunctions.Allocation ctx)
    (widths : ∀ slot : Fin ctx.registry.val.length, (ctx.registry.val.get slot).parameters.width.val ≤ 4) :
    RegistrySmall ctx.registry := by
  have collected := (AllocatedLookupContext.assemble_spec allocation.entries allocation.helperHandle allocation.references allocation.template ctx allocation.assembled).1
  intro slot
  obtain ⟨geometry,built⟩ := NativeGoldParameterStore.registry_geometry allocation.entries allocation.reachable allocation.references ctx.registry collected slot
  exact ⟨widths slot,(NativeBrakedownParameters.build_spec NativeGoldBlockCode.description _ geometry built).basic.2.2.1⟩

end
end FormalProof4FHE.HasteBoots.AllocatedSourceClaimFraming
