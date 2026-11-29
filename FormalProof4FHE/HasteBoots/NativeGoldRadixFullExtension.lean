module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension
public import FormalProof4FHE.HasteBoots.NativeGoldLookupParentExtension
import all Init.Data.String.Defs
@[expose] public section

/-! Original radix requests with at most twenty-bit tables and successful
shared lookup completion extend the retained parent. Eight-bit compatibility
endpoints retain the original PBS decomposition API. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension
open NativeGoldRadixBinding (Config)
open NativeGoldRadixProgram (Context Reached Completed)
open NativeLookupRequestWire (Request)
open NativePrefixCodec (Vector)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem request_sizes (config : Config) (digits limb : ℕ) (request : Request)
    (computed : NativeGoldRadixConstruction.request config digits limb = some request) (bits : config.bits.val ≤ 20) :
    request.config.table.val.length ≤ 2^21 ∧
      (∀ row ∈ request.config.table.val, row.val.length ≤ 4) ∧ request.sourceSlots.val.length ≤ 4 := by
  obtain ⟨table,tableAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  split at rest
  · obtain ⟨digit,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨incoming,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨outgoing,_,same⟩ := Option.map_eq_some_iff.mp rest
    cases same
    obtain ⟨_,_,_,tableValues⟩ := NativeGoldRadixConstruction.comparisonTable_spec config limb table tableAt
    refine ⟨?_,?_,by change 3 ≤ 4; decide +kernel⟩
    · change table.val.length ≤ 2^21
      rw [tableValues,NativeGoldRadixConstruction.tableRows_length]
      have radix : NativeGoldPbsDigits.radix config.bits ≤ 2^20 :=
        Nat.pow_le_pow_right (by decide +kernel) bits
      exact (Nat.mul_le_mul_left 2 radix).trans (by decide +kernel)
    · intro row member
      change row ∈ table.val at member
      rw [tableValues] at member
      obtain ⟨_,_,member⟩ := List.mem_flatMap.mp member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with same | same <;> subst row <;> change 3 ≤ 4 <;> decide +kernel
  · cases rest

private theorem paired_members {A B : Type} (relation : A → B → Prop) {left : List A} {right : List B}
    (related : List.Forall₂ relation left right) : ∀ value ∈ right, ∃ key, relation key value := by
  induction related with
  | nil => simp
  | @cons key value left right pair tail ih =>
      intro item member
      rcases List.mem_cons.mp member with same | later
      · subst item; exact ⟨key,pair⟩
      · exact ih item later

theorem requests_small_bounded (config : Config) (requests : Vector Request)
    (computed : NativeGoldRadixConstruction.requests config = some requests) (bits : config.bits.val ≤ 20) :
    NativeLookupCheckedMessageBounds.Small requests := by
  obtain ⟨digits,countAt,length,related⟩ := NativeGoldRadixConstruction.requests_spec config requests computed
  have count := (NativeGoldPbsDigits.count_spec _ _ _ _ countAt).choose_spec.2.2
  refine ⟨by omega,?_⟩
  intro request member
  obtain ⟨limb,actual⟩ := paired_members _ related request member
  exact request_sizes config digits.val limb request actual bits

private theorem completed_using {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory) (after : Completed Memory)
    (executed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (finished : NativeGoldRadixProgram.completion result = some after) (bits : ctx.input.config.bits.val ≤ 20)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21)
    (relation : NativeTranscript.Transcript → NativeTranscript.Transcript → Prop)
    (trans : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (linear : relation ctx.parent reached.linear.parent)
    (lookup :
      let native := NativeGoldRadixProgram.lookupContext ctx reached
      (run (NativeGoldLookupVerification.program native single batch reached.linear.memory) world).run.1.phase =
        .batches after.prepared after.sources (.verification (.done after.batches)) →
      NativeLookupCheckedMessageBounds.Small reached.requests →
      reached.assembly.registry.val.length ≤ 2^21 →
      (∀ slot : Fin reached.assembly.registry.val.length,
        (reached.assembly.registry.val.get slot).parameters.width.val ≤ 4 ∧
        (reached.assembly.registry.val.get slot).parameters.numVariables.val ≤ 21) →
      relation reached.linear.parent after.batches.parent) :
    relation ctx.parent after.batches.parent := by
  have original := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result executed
  have bound := NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world reached.bound original.1
  have geometry := NativeGoldRadixBinding.geometry_spec ctx.input reached.bound.geometry bound.1
  have digits := (NativeGoldPbsDigits.count_spec _ _ _ _ geometry.1).choose_spec.2.2
  have assembled := NativeGoldRadixConstruction.assemble_spec ctx.input reached.bound ctx.proof.borrowRoots reached.assembly original.2.1
  have count : reached.assembly.registry.val.length ≤ 129 := by
    rw [assembled.2.2.2.1,List.length_append,geometry.2.1,assembled.2.1]
    simp only [NativeGoldPbsParameters.publicSources,List.length_map]
    omega
  have registry : ∀ slot : Fin reached.assembly.registry.val.length,
      (reached.assembly.registry.val.get slot).parameters.width.val ≤ 4 ∧
      (reached.assembly.registry.val.get slot).parameters.numVariables.val ≤ 21 := by
    intro slot
    let value := reached.assembly.registry.val.get slot
    have member : value ∈ reached.assembly.registry.val := List.get_mem reached.assembly.registry.val slot
    change value.parameters.width.val ≤ 4 ∧ value.parameters.numVariables.val ≤ 21
    rw [assembled.2.2.2.1] at member
    rcases List.mem_append.mp member with digit | borrow
    · have same := geometry.2.2.2.2.2 _ digit
      rw [same.1,same.2]
      exact source
    · rw [assembled.2.1] at borrow
      obtain ⟨root,_,same⟩ := List.mem_map.mp borrow
      rw [← same]
      change ctx.input.borrow.width.val ≤ 4 ∧ ctx.input.borrow.numVariables.val ≤ 21
      rw [geometry.2.2.2.1,geometry.2.2.2.2.1]
      exact source
  have requests := requests_small_bounded ctx.input.config reached.requests original.2.2.2.2.1 bits
  have phase := (congrArg NativeGoldLookupVerification.Outcome.phase original.2.2.2.2.2).trans
    (NativeGoldRadixProgram.completion_spec result after finished)
  exact trans linear (lookup phase requests (count.trans (by decide +kernel)) registry)

theorem completed_bounded {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory) (after : Completed Memory)
    (executed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (finished : NativeGoldRadixProgram.completion result = some after) (bits : ctx.input.config.bits.val ≤ 20)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21)
    (helper : ctx.input.helper.width.val ≤ 4 ∧ ctx.input.helper.numVariables.val ≤ 21) : Extends ctx.parent after.batches.parent :=
  completed_using ctx single batch memory world reached result after executed finished bits source Extends Extends.trans
    (NativeGoldRadixPrefixExtension.linear ctx single batch memory world reached result executed source)
    (fun phase requests count registry => NativeGoldLookupParentExtension.completed
      (NativeGoldRadixProgram.lookupContext ctx reached) single batch reached.linear.memory world
      after.prepared after.sources after.batches phase requests count helper registry)

theorem completed_avoiding {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory) (after : Completed Memory)
    (executed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (finished : NativeGoldRadixProgram.completion result = some after) (bits : ctx.input.config.bits.val ≤ 20)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21)
    (helper : ctx.input.helper.width.val ≤ 4 ∧ ctx.input.helper.numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame)
    (sharedLabel : marker.label ≠ NativeTranscript.utf8 "packed canonical shared radix decomposition v1")
    (backendLabel : marker.label ≠ NativeTranscript.utf8 "packed canonical backend radix decomposition v1")
    (borrowLabel : marker.label ≠ NativeTranscript.utf8 "packed canonical decomposition borrow roots")
    (linearLabel : marker.label ≠ NativeTranscript.utf8 "packed canonical linear relations v1")
    (safe : NativeGoldLookupParentExtension.Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker ctx.parent after.batches.parent :=
  completed_using ctx single batch memory world reached result after executed finished bits source
    (NativeTranscriptFraming.AvoidingExtension marker) NativeTranscriptFraming.AvoidingExtension.trans
    (NativeGoldRadixPrefixExtension.linear_avoiding ctx single batch memory world reached result executed source
      marker sharedLabel backendLabel borrowLabel linearLabel safe.single)
    (fun phase requests count registry => NativeGoldLookupParentExtension.completed_avoiding
      (NativeGoldRadixProgram.lookupContext ctx reached) single batch reached.linear.memory world
      after.prepared after.sources after.batches phase requests count helper registry marker safe)

theorem requests_small (config : Config) (requests : Vector Request)
    (computed : NativeGoldRadixConstruction.requests config = some requests) (bits : config.bits = 8) :
    NativeLookupCheckedMessageBounds.Small requests := by
  apply requests_small_bounded config requests computed
  rw [bits]
  decide +kernel

theorem completed {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory) (after : Completed Memory)
    (executed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (finished : NativeGoldRadixProgram.completion result = some after) (bits : ctx.input.config.bits = 8)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21)
    (helper : ctx.input.helper.width.val ≤ 4 ∧ ctx.input.helper.numVariables.val ≤ 21) :
    Extends ctx.parent after.batches.parent := by
  apply completed_bounded ctx single batch memory world reached result after executed finished _ source helper
  rw [bits]
  decide +kernel

end
end FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension
