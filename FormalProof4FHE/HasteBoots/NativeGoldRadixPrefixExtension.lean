module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixProgram
public import FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension
public import FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize
import all Init.Data.String.Defs
@[expose] public section

/-! The original radix binding, borrow-root frame and completed linear
verification extend the original parent up to the registered lookup entry.
Digit and relation sizes follow the actual native constructors. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension
open NativeGoldRadixBinding (Config Input Bound)
open NativeGoldRadixConstruction (Assembly)
open NativeGoldRadixProgram (Context Reached)
open NativePrefixCodec (Vector)
open NativeTranscript (Transcript utf8)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem config_length (config : Config) : (NativeGoldRadixBinding.configCodec.encode config).length ≤ 27 := by
  have bits := NativeGoldSetupFrameSize.bits_length config.bits
  have logical := NativeUsizeMessage.encode_length config.logicalLength
  have repetitions := NativeUsizeMessage.encode_length config.repetitions
  change (NativeGoldPbsSetupWire.bitsCodec.encode config.bits ++
    (NativeUsizeMessage.encode config.logicalLength ++ NativeUsizeMessage.encode config.repetitions)).length ≤ _
  simp only [List.length_append]
  omega

theorem payload_length (input : Input) (borrow helper : NativeRootMessage.Digest)
    (keys : Vector NativeCanonicalLookupWire.Source) :
    (NativeGoldRadixBinding.payload input borrow helper keys).length ≤ 203+128*keys.val.length := by
  have config := config_length input.config
  have modulus : (NativeByteCodec.bytes.encode NativeBrakedownContext.modulus).length ≤ 30 := by decide +kernel
  have degree := NativeUsizeMessage.encode_length 3
  have keysSize := NativeGoldLinearFrameSize.keys_length keys
  unfold NativeGoldRadixBinding.payload
  simp only [List.length_append,List.length_ofFn]
  omega

private theorem binding_frame (parent : Transcript) (input : Input) (world : World) (bound : Bound)
    (executed : (run (NativeGoldRadixBinding.binding parent input) world).run.1 = some bound) : bound.parent = NativeTranscript.absorb (NativeGoldRadixBinding.shared parent) 1
      (utf8 "packed canonical backend radix decomposition v1")
      (NativeGoldRadixBinding.payload input bound.borrowContext bound.helperContext bound.keys) ∧
    TranscriptFrame.Valid ⟨1, utf8 "packed canonical backend radix decomposition v1",
      NativeGoldRadixBinding.payload input bound.borrowContext bound.helperContext bound.keys⟩ := by
  have original := NativeGoldRadixBinding.binding_origin parent input world bound executed
  have geometry := NativeGoldRadixBinding.geometry_spec input bound.geometry original.1
  have digits := (NativeGoldPbsDigits.count_spec _ _ _ _ geometry.1).choose_spec.2.2
  have keys := NativeSharedLookupParent.contexts_length NativeGoldBlockCode.description.row
    (NativeGoldRadixBinding.originalSources input) world bound.keys.val original.2.1
  have count : bound.keys.val.length ≤ 65 := by
    change bound.keys.val.length = (input.source::input.digits.val).length at keys
    rw [List.length_cons,geometry.2.1] at keys
    omega
  have size := payload_length input bound.borrowContext bound.helperContext bound.keys
  refine ⟨original.2.2.2.2, ?_⟩
  constructor
  · change (utf8 "packed canonical backend radix decomposition v1").length < TranscriptFrame.lengthLimit
    decide +kernel
  · exact lt_of_le_of_lt (show (NativeGoldRadixBinding.payload input bound.borrowContext bound.helperContext bound.keys).length ≤ 8523 by omega)
      (by decide +kernel : 8523 < TranscriptFrame.lengthLimit)

theorem binding (parent : Transcript) (input : Input) (world : World) (bound : Bound)
    (executed : (run (NativeGoldRadixBinding.binding parent input) world).run.1 = some bound) : Extends parent bound.parent := by
  have shared : Extends parent (NativeGoldRadixBinding.shared parent) :=
    NativeTranscriptExtension.absorb parent 1 (utf8 "packed canonical shared radix decomposition v1") []
      (by unfold TranscriptFrame.Valid; decide +kernel)
  obtain ⟨same, valid⟩ := binding_frame parent input world bound executed
  rw [same]
  exact shared.trans (NativeTranscriptExtension.absorb _ 1 _ _ valid)

theorem binding_avoiding (parent : Transcript) (input : Input) (world : World) (bound : Bound)
    (executed : (run (NativeGoldRadixBinding.binding parent input) world).run.1 = some bound)
    (marker : TranscriptFrame.Frame) (sharedLabel : marker.label ≠ utf8 "packed canonical shared radix decomposition v1")
    (backendLabel : marker.label ≠ utf8 "packed canonical backend radix decomposition v1") :
    NativeTranscriptFraming.AvoidingExtension marker parent bound.parent := by
  obtain ⟨same, valid⟩ := binding_frame parent input world bound executed
  rw [same]
  exact (NativeTranscriptFraming.AvoidingExtension.absorb marker parent
    ⟨1, utf8 "packed canonical shared radix decomposition v1", []⟩
    (by unfold TranscriptFrame.Valid; decide +kernel) (fun equal => sharedLabel (congrArg (·.label) equal))).trans
    (NativeTranscriptFraming.AvoidingExtension.absorb marker _ ⟨1, utf8 "packed canonical backend radix decomposition v1", _⟩
      valid (fun equal => backendLabel (congrArg (·.label) equal)))

theorem termsFrom_length (radix : NativeFieldRepresentation.GoldWord) (count position : ℕ)
    (power : NativeFieldRepresentation.GoldWord) (terms : List (NativeFieldRepresentation.GoldWord × NativeUsizeMessage.Usize))
    (computed : NativeGoldRadixConstruction.termsFrom radix count position power = some terms) : terms.length = count := by
  induction count generalizing position power terms with
  | zero => cases Option.some.inj computed; rfl
  | succ count ih =>
      obtain ⟨source,_,rest⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨tail,tailAt,same⟩ := Option.map_eq_some_iff.mp rest
      cases same
      rw [List.length_cons,ih _ _ _ tailAt]

theorem relations_size (config : Config) (relations : NativeGoldLinearWire.Relations)
    (computed : NativeGoldRadixConstruction.relations config = some relations) :
    relations.val.length = 3 ∧ ∀ relation ∈ relations.val, relation.val.length ≤ 65 := by
  obtain ⟨digits,countAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨terms,termsAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨reconstruction,reconstructed,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨first,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨last,_,same⟩ := Option.map_eq_some_iff.mp rest
  cases same
  have small := (NativeGoldPbsDigits.count_spec _ _ _ _ countAt).choose_spec.2.2
  have length := termsFrom_length _ _ _ _ terms termsAt
  have original := NativeGoldNttRelationData.vector_spec _ reconstruction reconstructed
  refine ⟨rfl,?_⟩
  intro relation member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with same | same | same
  · subst relation
    rw [original,List.length_cons,length]
    omega
  · subst relation; change 1 ≤ 65; decide +kernel
  · subst relation; change 1 ≤ 65; decide +kernel

private theorem linear_using {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (executed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21)
    (relation : Transcript → Transcript → Prop)
    (trans : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (bind : ∀ bound, (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) world).run.1 = some bound →
      relation ctx.parent bound.parent)
    (borrowFrame : ∀ parent after,
      after = NativeTranscript.absorb parent 1 (utf8 "packed canonical decomposition borrow roots")
        (NativeGoldPbsSetupWire.rootsCodec.encode ctx.proof.borrowRoots) →
      (NativeGoldPbsSetupWire.rootsCodec.encode ctx.proof.borrowRoots).length < TranscriptFrame.lengthLimit →
      relation parent after)
    (verify :
      let linear := NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations
      (run (NativeGoldLinearProgram.program linear single memory) world).run.1 =
        .verification reached.linearWork (.done reached.linear) →
      linear.sources.val.length ≤ 2^21 → linear.relations.val.length ≤ 2^21 →
      (∀ packed ∈ linear.relations.val, packed.val.length ≤ 1024) →
      (∀ value ∈ linear.sources.val, value.parameters.width.val ≤ 4 ∧ value.parameters.numVariables.val ≤ 21) →
      relation reached.assembly.parent reached.linear.parent) :
    relation ctx.parent reached.linear.parent := by
  have original := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result executed
  have bound := NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world reached.bound original.1
  have geometry := NativeGoldRadixBinding.geometry_spec ctx.input reached.bound.geometry bound.1
  have digits := (NativeGoldPbsDigits.count_spec _ _ _ _ geometry.1).choose_spec.2.2
  have assembled := NativeGoldRadixConstruction.assemble_spec ctx.input reached.bound ctx.proof.borrowRoots reached.assembly original.2.1
  have relations := relations_size ctx.input.config reached.relations original.2.2.1
  have first := bind reached.bound original.1
  have roots := NativeGoldSetupFrameSize.roots_length ctx.proof.borrowRoots
  have borrowCount : ctx.proof.borrowRoots.val.length ≤ 65 := by omega
  have borrow := borrowFrame reached.bound.parent reached.assembly.parent assembled.2.2.2.2
    (lt_of_le_of_lt (show (NativeGoldPbsSetupWire.rootsCodec.encode ctx.proof.borrowRoots).length ≤ 4169 by omega)
      (by decide +kernel : 4169 < TranscriptFrame.lengthLimit))
  have sourceCount : reached.assembly.linear.val.length ≤ 130 := by
    rw [assembled.2.2.1,List.length_cons,List.length_append,geometry.2.1,assembled.2.1]
    simp only [NativeGoldPbsParameters.publicSources,List.length_map]
    omega
  have sources : ∀ value ∈ reached.assembly.linear.val,
      value.parameters.width.val ≤ 4 ∧ value.parameters.numVariables.val ≤ 21 := by
    intro value member
    rw [assembled.2.2.1] at member
    rcases List.mem_cons.mp member with same | member
    · subst value; exact source
    · rcases List.mem_append.mp member with digit | borrow
      · have same := geometry.2.2.2.2.2 value digit
        rw [same.1,same.2]
        exact source
      · rw [assembled.2.1] at borrow
        obtain ⟨root,_,same⟩ := List.mem_map.mp borrow
        cases same
        change ctx.input.borrow.width.val ≤ 4 ∧ ctx.input.borrow.numVariables.val ≤ 21
        rw [geometry.2.2.2.1,geometry.2.2.2.2.1]
        exact source
  have verification := verify original.2.2.2.1
    (sourceCount.trans (by decide +kernel)) (by change reached.relations.val.length ≤ 2^21; omega)
    (fun relation member => (relations.2 relation member).trans (by decide +kernel)) sources
  exact trans first (trans borrow verification)

theorem linear {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (executed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21) :
    Extends ctx.parent reached.linear.parent := by
  apply linear_using ctx single batch memory world reached result executed source Extends Extends.trans
  · exact fun bound computed => binding ctx.parent ctx.input world bound computed
  · intro parent after same fits
    rw [same]
    exact NativeTranscriptExtension.absorb _ 1 _ _
      ⟨by change (utf8 "packed canonical decomposition borrow roots").length < _; decide +kernel, fits⟩
  · dsimp only
    exact NativeGoldLinearTranscriptExtension.program _ single memory world reached.linearWork reached.linear

theorem linear_avoiding {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (executed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame) (sharedLabel : marker.label ≠ utf8 "packed canonical shared radix decomposition v1")
    (backendLabel : marker.label ≠ utf8 "packed canonical backend radix decomposition v1")
    (borrowLabel : marker.label ≠ utf8 "packed canonical decomposition borrow roots")
    (linearLabel : marker.label ≠ utf8 "packed canonical linear relations v1")
    (safe : NativeGoldPcsTranscriptExtension.Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker ctx.parent reached.linear.parent := by
  apply linear_using ctx single batch memory world reached result executed source
    (NativeTranscriptFraming.AvoidingExtension marker) NativeTranscriptFraming.AvoidingExtension.trans
  · exact fun bound computed => binding_avoiding ctx.parent ctx.input world bound computed marker sharedLabel backendLabel
  · intro parent after same fits
    rw [same]
    exact NativeTranscriptFraming.AvoidingExtension.absorb marker parent
      ⟨1, utf8 "packed canonical decomposition borrow roots", _⟩
      ⟨by change (utf8 "packed canonical decomposition borrow roots").length < _; decide +kernel, fits⟩
      (fun equal => borrowLabel (congrArg (·.label) equal))
  · dsimp only
    intro computed sourceCount relationCount terms sources
    exact NativeGoldLinearTranscriptExtension.program_avoiding _ single memory world reached.linearWork reached.linear
      computed sourceCount relationCount terms sources marker linearLabel safe

end
end FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension
