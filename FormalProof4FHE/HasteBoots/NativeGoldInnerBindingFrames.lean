module
public import FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize
public import FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs
public import FormalProof4FHE.HasteBoots.NativeTranscriptFraming
import all Init.Data.String.Defs
@[expose] public section

/-! The original inner-binding checks derive source/context counts. Fixed
public-input dimensions and checked original public-key root counts then
bound the complete raw setup/statement/source message. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldInnerBindingFrames
open NativeGoldPbsSetupWire (Setup Statement Sources)
open NativeTranscriptExtension (Extends)
open NativeTranscript (Transcript utf8)
open InputIndexedOracle (World)
open OracleProgram (run)

private theorem binding_frame (pp : NativeGoldPbsParameters.Roles) (setup : Setup) (statement : Statement) (sources : Sources)
    (parent : Transcript) (world : World) (output : NativeGoldPbsInnerBinding.Output)
    (computed : (run (NativeGoldPbsInnerBinding.start pp setup statement sources parent) world).run.1 = some output)
    (inputs : NativeGoldPbsPublicInputs.Output) (built : NativeGoldPbsPublicInputs.build setup.config statement = some inputs)
    (n : setup.config.n.val = 1024) (lwe : setup.config.lwe.val = 728)
    (binary : setup.br.roots.val.length ≤ 128) (switching : setup.ks.roots.val.length ≤ 64) : output.parent = NativeTranscript.absorb parent 1 NativeGoldPbsInnerBinding.label
      (NativeGoldPbsInnerBinding.payload (setup, output.contexts, statement, sources)) ∧
    TranscriptFrame.Valid ⟨1, NativeGoldPbsInnerBinding.label,
      NativeGoldPbsInnerBinding.payload (setup, output.contexts, statement, sources)⟩ := by
  have original := NativeGoldPbsInnerBinding.start_origin pp setup statement sources parent world output computed
  obtain ⟨length,digits,decomposed,counts⟩ := original.2.1
  have counted := (NativeGoldPbsValidation.decomposition_spec setup.config length digits decomposed).2
  have size := (NativeGoldPbsDigits.count_spec setup.config.brBits length setup.config.repetitions digits counted).choose_spec.2.2
  have sourceCounts : sources.coefficients.val.length = 2*digits.val+1 ∧ sources.evaluations.val.length = 2*digits.val+1 ∧
      sources.inputs.val.length = 2 ∧ sources.accumulators.val.length = 4 ∧ sources.finalAccumulator.val.length = 2*setup.config.n.val := by
    simpa only [NativeGoldPbsInnerBinding.counts,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using counts
  have contexts := (NativeGoldPbsInnerBinding.initialized pp setup statement sources parent world output computed).1
  have inputsSize := NativeGoldPbsPublicInputs.build_spec setup.config statement inputs built
  have bound := NativeGoldSetupFrameSize.payload_length setup output.contexts statement sources
  refine ⟨original.2.2.2, ?_⟩
  constructor
  · change (utf8 "HasteBoots complete classical-profile binary NAND PBS v12").length < TranscriptFrame.lengthLimit
    decide +kernel
  · apply lt_of_le_of_lt (show _ ≤ 68749 from ?_) (by decide +kernel : 68749 < TranscriptFrame.lengthLimit)
    change (NativeGoldPbsInnerBinding.payload (setup,output.contexts,statement,sources)).length ≤ 68749
    omega

theorem binding (pp : NativeGoldPbsParameters.Roles) (setup : Setup) (statement : Statement) (sources : Sources)
    (parent : Transcript) (world : World) (output : NativeGoldPbsInnerBinding.Output)
    (computed : (run (NativeGoldPbsInnerBinding.start pp setup statement sources parent) world).run.1 = some output)
    (inputs : NativeGoldPbsPublicInputs.Output) (built : NativeGoldPbsPublicInputs.build setup.config statement = some inputs)
    (n : setup.config.n.val = 1024) (lwe : setup.config.lwe.val = 728)
    (binary : setup.br.roots.val.length ≤ 128) (switching : setup.ks.roots.val.length ≤ 64) : Extends parent output.parent := by
  obtain ⟨same, valid⟩ := binding_frame pp setup statement sources parent world output computed inputs built n lwe binary switching
  rw [same]
  exact NativeTranscriptExtension.absorb _ 1 _ _ valid

theorem binding_avoiding (pp : NativeGoldPbsParameters.Roles) (setup : Setup) (statement : Statement) (sources : Sources)
    (parent : Transcript) (world : World) (output : NativeGoldPbsInnerBinding.Output)
    (computed : (run (NativeGoldPbsInnerBinding.start pp setup statement sources parent) world).run.1 = some output)
    (inputs : NativeGoldPbsPublicInputs.Output) (built : NativeGoldPbsPublicInputs.build setup.config statement = some inputs)
    (n : setup.config.n.val = 1024) (lwe : setup.config.lwe.val = 728)
    (binary : setup.br.roots.val.length ≤ 128) (switching : setup.ks.roots.val.length ≤ 64)
    (marker : TranscriptFrame.Frame) (bindingLabel : marker.label ≠ NativeGoldPbsInnerBinding.label) :
    NativeTranscriptFraming.AvoidingExtension marker parent output.parent := by
  obtain ⟨same, valid⟩ := binding_frame pp setup statement sources parent world output computed inputs built n lwe binary switching
  rw [same]
  exact NativeTranscriptFraming.AvoidingExtension.absorb marker _ ⟨1, NativeGoldPbsInnerBinding.label, _⟩ valid
    (fun equal => bindingLabel (congrArg (·.label) equal))

end FormalProof4FHE.HasteBoots.NativeGoldInnerBindingFrames
