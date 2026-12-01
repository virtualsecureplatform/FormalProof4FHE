module
public import FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding
public import FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize
import all Init.Data.String.Defs
@[expose] public section

/-! Raw setup/statement/source encodings have linear bounds in their actual
vector lengths. Counts are later derived from original completed checks. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize
open NativeGoldPbsSetupWire
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)

theorem bits_length (value : NativeGoldPbsDigits.Bits) : (bitsCodec.encode value).length ≤ 9 :=
  NativeUsizeMessage.encode_length (bitsWord value)

theorem roots_length (values : Vector Digest) : (rootsCodec.encode values).length ≤ 9+64*values.val.length := by
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeByteCodec.digest.encode values.val 64 (by
    intro value _
    change (List.ofFn value).length ≤ 64
    simp)
  have header := NativeUsizeMessage.encode_length (⟨values.val.length,values.property⟩ : NativeUsizeMessage.Usize)
  change (NativeUsizeMessage.encode ⟨values.val.length,values.property⟩ ++ values.val.flatMap NativeByteCodec.digest.encode).length ≤ _
  rw [List.length_append]
  omega

theorem config_length (value : Config) : (configCodec.encode value).length ≤ 54 := by
  have n := NativeUsizeMessage.encode_length value.n
  have lwe := NativeUsizeMessage.encode_length value.lwe
  have br := bits_length value.brBits
  have ks := bits_length value.ksBits
  have step := NativeUsizeMessage.encode_length value.lutStep
  have repetitions := NativeUsizeMessage.encode_length value.repetitions
  rw [config_encode]
  change (NativeUsizeMessage.encode value.n ++ (NativeUsizeMessage.encode value.lwe ++ (bitsCodec.encode value.brBits ++
    (bitsCodec.encode value.ksBits ++ (NativeUsizeMessage.encode value.lutStep ++ NativeUsizeMessage.encode value.repetitions))))).length ≤ _
  simp only [List.length_append]
  omega

private theorem switching_length (value : SwitchingConfig) : (switchingCodec.encode value).length ≤ 36 := by
  have n := NativeUsizeMessage.encode_length value.n
  have lwe := NativeUsizeMessage.encode_length value.lwe
  have bits := bits_length value.bits
  have repetitions := NativeUsizeMessage.encode_length value.repetitions
  change (NativeUsizeMessage.encode value.n ++ (NativeUsizeMessage.encode value.lwe ++
    (bitsCodec.encode value.bits ++ NativeUsizeMessage.encode value.repetitions))).length ≤ _
  simp only [List.length_append]
  omega

private theorem binary_length (value : BinaryKey) : (binaryCodec.encode value).length ≤ 100+64*value.roots.val.length := by
  have roots := roots_length value.roots
  have n := NativeUsizeMessage.encode_length value.polynomialSize
  have rounds := NativeUsizeMessage.encode_length value.rounds
  have bits := bits_length value.basisBits
  change (rootsCodec.encode value.roots ++ (List.ofFn value.context ++ (NativeUsizeMessage.encode value.polynomialSize ++
    (NativeUsizeMessage.encode value.rounds ++ bitsCodec.encode value.basisBits)))).length ≤ _
  simp only [List.length_append,List.length_ofFn]
  omega

theorem key_length (value : SwitchingKey) : (keyCodec.encode value).length ≤ 109+64*value.roots.val.length := by
  have config := switching_length value.config
  have roots := roots_length value.roots
  change (switchingCodec.encode value.config ++ (List.ofFn value.context ++ rootsCodec.encode value.roots)).length ≤ _
  simp only [List.length_append,List.length_ofFn]
  omega

theorem setup_length (value : Setup) :
    (setupCodec.encode value).length ≤ 263+64*(value.br.roots.val.length+value.ks.roots.val.length) := by
  have config := config_length value.config
  have binary := binary_length value.br
  have switching := key_length value.ks
  rw [setup_encode]
  simp only [List.length_append]
  omega

theorem statement_length (value : Statement) : (statementCodec.encode value).length ≤
    54+9*(value.leftA.val.length+value.rightA.val.length+value.outputA.val.length) := by
  have left := CheckedPcsMetadataSize.row_length value.leftA
  have right := CheckedPcsMetadataSize.row_length value.rightA
  have output := CheckedPcsMetadataSize.row_length value.outputA
  have leftB := NativeUsizeMessage.encode_length value.leftB
  have rightB := NativeUsizeMessage.encode_length value.rightB
  have outputB := NativeUsizeMessage.encode_length value.outputB
  rw [statement_encode]
  change (NativeLookupRequestWire.rowCodec.encode value.leftA ++ (NativeUsizeMessage.encode value.leftB ++
    (NativeLookupRequestWire.rowCodec.encode value.rightA ++ (NativeUsizeMessage.encode value.rightB ++
      (NativeLookupRequestWire.rowCodec.encode value.outputA ++ NativeUsizeMessage.encode value.outputB))))).length ≤ _
  simp only [List.length_append]
  omega

theorem sources_length (value : Sources) : (sourceCodec.encode value).length ≤
    45+64*(value.coefficients.val.length+value.evaluations.val.length+value.inputs.val.length+value.accumulators.val.length)+
      9*value.finalAccumulator.val.length := by
  have coefficients := roots_length value.coefficients
  have evaluations := roots_length value.evaluations
  have inputs := roots_length value.inputs
  have accumulators := roots_length value.accumulators
  have final := CheckedPcsMetadataSize.row_length value.finalAccumulator
  change (rootsCodec.encode value.coefficients ++ (rootsCodec.encode value.evaluations ++ (rootsCodec.encode value.inputs ++
    (rootsCodec.encode value.accumulators ++ NativeLookupRequestWire.rowCodec.encode value.finalAccumulator)))).length ≤ _
  simp only [List.length_append]
  omega

theorem payload_length (setup : Setup) (contexts : Vector Digest) (statement : Statement) (sources : Sources) :
    (NativeGoldPbsInnerBinding.payload (setup,contexts,statement,sources)).length ≤
      389+64*(setup.br.roots.val.length+setup.ks.roots.val.length+contexts.val.length+sources.coefficients.val.length+
        sources.evaluations.val.length+sources.inputs.val.length+sources.accumulators.val.length)+
      9*(statement.leftA.val.length+statement.rightA.val.length+statement.outputA.val.length+sources.finalAccumulator.val.length) := by
  have version := bits_length 12
  have backend := NativeUsizeMessage.encode_length 3
  have setupSize := setup_length setup
  have contextSize := roots_length contexts
  have statementSize := statement_length statement
  have sourceSize := sources_length sources
  change (bitsCodec.encode 12 ++ (NativeUsizeMessage.encode 3 ++ (setupCodec.encode setup ++
    (rootsCodec.encode contexts ++ (statementCodec.encode statement ++ sourceCodec.encode sources))))).length ≤ _
  simp only [List.length_append]
  omega

/-- Every serialized vector has a native length, so the full inner frame has
a uniform byte bound even before applying the smaller checked PBS dimensions. -/
theorem inner_binding_growth (parent : NativeTranscript.Transcript) (setup : Setup)
    (contexts : Vector Digest) (statement : Statement) (sources : Sources) :
    (NativeGoldPbsInnerBinding.append parent setup statement sources contexts).input.length ≤
      parent.input.length + 2^73 := by
  rw [NativeGoldPbsInnerBinding.append_input, List.length_append, TranscriptFrame.encode_length]
  have payload := payload_length setup contexts statement sources
  have br := setup.br.roots.property
  have ks := setup.ks.roots.property
  have context := contexts.property
  have coefficients := sources.coefficients.property
  have evaluations := sources.evaluations.property
  have inputs := sources.inputs.property
  have accumulators := sources.accumulators.property
  have left := statement.leftA.property
  have right := statement.rightA.property
  have output := statement.outputA.property
  have final := sources.finalAccumulator.property
  have label : NativeGoldPbsInnerBinding.label.length ≤ 128 := by
    unfold NativeGoldPbsInnerBinding.label
    decide +kernel
  dsimp only
  omega

end FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize
