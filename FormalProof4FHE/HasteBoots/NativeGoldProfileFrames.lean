module
public import FormalProof4FHE.HasteBoots.NativeGoldProfileParent
public import FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize
public import FormalProof4FHE.HasteBoots.NativeTranscriptFraming
import all Init.Data.String.Defs
@[expose] public section

/-! Original constructed profiles have fixed vector/string counts and four
typed role records. Their actual schedule-five parent is structurally framed
for every original specification and actual identifier digest. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldProfileFrames
open NativeGoldProfileWire
open NativeGoldProfileConstruction (description)
open NativeGoldSetupFrameSize (bits_length)
open NativeGoldPbsSetupWire (bitsCodec)
open NativeTranscript (utf8)
open NativeTranscriptFraming (Framed)

private theorem optional_length (value : Option NativeUsizeMessage.Usize) :
    ((optional NativePrefixCodec.usize).encode value).length ≤ 10 := by
  cases value with
  | none => change 1 ≤ 10; decide
  | some value =>
    have size := NativeUsizeMessage.encode_length value
    change (1 :: NativeUsizeMessage.encode value).length ≤ 10
    simp only [List.length_cons]
    omega

private theorem role_length (role : ClassicalGoldDescriptor.RoleDescription) : (roleCodec.encode role).length ≤ 47 := by
  have variablesSize := NativeUsizeMessage.encode_length role.numVariables
  have width := NativeUsizeMessage.encode_length role.width
  have queries := NativeUsizeMessage.encode_length role.queries
  have left := optional_length role.leftVariables
  have block := optional_length role.blockWidth
  change (NativeUsizeMessage.encode role.numVariables ++ (NativeUsizeMessage.encode role.width ++
    (NativeUsizeMessage.encode role.queries ++ ((optional NativePrefixCodec.usize).encode role.leftVariables ++
      (optional NativePrefixCodec.usize).encode role.blockWidth)))).length ≤ _
  simp only [List.length_append]
  omega

private theorem specification_length (specification : ClassicalGoldDescriptor.Specification) :
    (specificationCodec.encode specification).length ≤ 216 := by
  have backend : (backendCodec.encode specification.backend).length ≤ 9 := bits_length _
  have role0 := role_length (specification.roles 0)
  have role1 := role_length (specification.roles 1)
  have role2 := role_length (specification.roles 2)
  have role3 := role_length (specification.roles 3)
  have blowup := NativeUsizeMessage.encode_length specification.blowup
  have fragments := optional_length specification.fragmentVariables
  change (backendCodec.encode specification.backend ++ ((array4 roleCodec).encode specification.roles ++
    (NativeUsizeMessage.encode specification.blowup ++ (optional NativePrefixCodec.usize).encode specification.fragmentVariables))).length ≤ _
  rw [array_encode]
  simp only [List.length_append]
  omega

theorem wide_length (value : Wide) : (wideCodec.encode value).length ≤ 17 := by
  change (wideEncode value).length ≤ 17
  unfold wideEncode
  split
  · exact (NativeUsizeMessage.encode_length _).trans (by decide +kernel : 9 ≤ 17)
  · simp only [List.length_cons,TranscriptFrame.littleEndian_length]
    decide

theorem description_length (specification : ClassicalGoldDescriptor.Specification) :
    (profileCodec.encode (description specification)).length ≤ 2048 := by
  have version := bits_length 5
  have spec := specification_length specification
  have prime : (NativeByteCodec.bytes.encode NativeBrakedownContext.modulus).length ≤ 100 := by decide +kernel
  have degree := NativeUsizeMessage.encode_length 3
  have basisBody := CheckedPcsMetadataSize.flatMap_length_le wideCodec.encode NativeGoldProfileConstruction.basisProducts.val 17
    (fun value _ => wide_length value)
  have basisHeader := NativeUsizeMessage.encode_length (⟨NativeGoldProfileConstruction.basisProducts.val.length,
    NativeGoldProfileConstruction.basisProducts.property⟩ : NativeUsizeMessage.Usize)
  have basisCount := NativeGoldProfileConstruction.basis_length
  have merkle : (NativeByteCodec.bytes.encode NativeGoldProfileConstruction.merkleSuite).length ≤ 100 := by decide +kernel
  have transcript : (NativeByteCodec.bytes.encode NativeGoldProfileConstruction.transcriptSuite).length ≤ 100 := by decide +kernel
  change (bitsCodec.encode 5 ++ (specificationCodec.encode specification ++ (NativeByteCodec.bytes.encode NativeBrakedownContext.modulus ++
    (NativeUsizeMessage.encode 3 ++ ((NativeUsizeMessage.encode ⟨NativeGoldProfileConstruction.basisProducts.val.length,
      NativeGoldProfileConstruction.basisProducts.property⟩ ++ NativeGoldProfileConstruction.basisProducts.val.flatMap wideCodec.encode) ++
      (NativeByteCodec.bytes.encode NativeGoldProfileConstruction.merkleSuite ++
        NativeByteCodec.bytes.encode NativeGoldProfileConstruction.transcriptSuite)))))).length ≤ _
  simp only [List.length_append]
  omega

theorem parent_framed (specification : ClassicalGoldDescriptor.Specification) (digest : NativeRootMessage.Digest) :
    Framed (NativeGoldProfileParent.parent (description specification) digest) := by
  have initial := NativeTranscriptFraming.new (utf8 "HasteBoots typed classical prime v1") digest (by decide +kernel)
  have prime : Framed (NativeGoldProfileParent.typedPrime digest) := by
    apply NativeTranscriptFraming.absorb _ initial 1 (utf8 "typed prime field") _
    constructor
    · change (utf8 "typed prime field").length < TranscriptFrame.lengthLimit
      decide +kernel
    · rw [TranscriptFrame.littleEndian_length]
      decide +kernel
  have ntt : Framed (NativeGoldProfileParent.atomicNtt (NativeGoldProfileParent.typedPrime digest)) := by
    apply NativeTranscriptFraming.absorb _ prime 1 (utf8 "classical challenge schedule") _
    unfold TranscriptFrame.Valid
    decide +kernel
  have phases : Framed (NativeGoldProfileParent.atomicPhases (NativeGoldProfileParent.typedPrime digest)) := by
    apply NativeTranscriptFraming.absorb _ ntt 1 (utf8 "classical challenge schedule") _
    unfold TranscriptFrame.Valid
    decide +kernel
  have zero : Framed (NativeGoldProfileParent.atomicZero (NativeGoldProfileParent.typedPrime digest)) := by
    apply NativeTranscriptFraming.absorb _ phases 1 (utf8 "classical challenge schedule") _
    unfold TranscriptFrame.Valid
    decide +kernel
  have columns : Framed (NativeGoldProfileParent.atomicColumns (NativeGoldProfileParent.typedPrime digest)) := by
    apply NativeTranscriptFraming.absorb _ zero 1 (utf8 "classical challenge schedule") _
    unfold TranscriptFrame.Valid
    decide +kernel
  change Framed (NativeTranscript.appendBytes (NativeGoldProfileParent.atomicColumns (NativeGoldProfileParent.typedPrime digest))
    (utf8 "classical trusted profile") (profileCodec.encode (description specification)))
  apply NativeTranscriptFraming.absorb _ columns 1 (utf8 "classical trusted profile") _
  exact ⟨by change (utf8 "classical trusted profile").length < TranscriptFrame.lengthLimit; decide +kernel,
    lt_of_le_of_lt (description_length specification) (by decide +kernel : 2048 < TranscriptFrame.lengthLimit)⟩

theorem parent_avoiding (specification : ClassicalGoldDescriptor.Specification) (digest : NativeRootMessage.Digest)
    (marker : TranscriptFrame.Frame) (kind : marker.kind ≠ 0)
    (primeLabel : marker.label ≠ utf8 "typed prime field")
    (scheduleLabel : marker.label ≠ utf8 "classical challenge schedule")
    (profileLabel : marker.label ≠ utf8 "classical trusted profile") :
    NativeTranscriptFraming.Avoids marker (NativeGoldProfileParent.parent (description specification) digest) := by
  let add := fun (state : NativeTranscript.Transcript) (label message : InputIndexedOracle.Input)
      (valid : TranscriptFrame.Valid ⟨1, label, message⟩) (different : marker.label ≠ label) =>
    NativeTranscriptFraming.AvoidingExtension.absorb marker state ⟨1, label, message⟩ valid
      (fun same => different (congrArg (·.label) same))
  have initial := NativeTranscriptFraming.Avoids.new marker (utf8 "HasteBoots typed classical prime v1") digest
    (by decide +kernel) kind
  have prime : NativeTranscriptFraming.Avoids marker (NativeGoldProfileParent.typedPrime digest) :=
    initial.of_extension (add _ (utf8 "typed prime field") (TranscriptFrame.littleEndian 16 NativeFields.goldilocksModulus)
      ⟨by decide +kernel, by rw [TranscriptFrame.littleEndian_length]; decide +kernel⟩ primeLabel)
  let schedule := fun (state : NativeTranscript.Transcript) (message : InputIndexedOracle.Input)
      (valid : TranscriptFrame.Valid ⟨1, utf8 "classical challenge schedule", message⟩) =>
    add state (utf8 "classical challenge schedule") message valid scheduleLabel
  have ntt : NativeTranscriptFraming.Avoids marker (NativeGoldProfileParent.atomicNtt (NativeGoldProfileParent.typedPrime digest)) :=
    prime.of_extension (schedule _ (utf8 "atomic NTT row phase v2") (by unfold TranscriptFrame.Valid; decide +kernel))
  have phases : NativeTranscriptFraming.Avoids marker (NativeGoldProfileParent.atomicPhases (NativeGoldProfileParent.typedPrime digest)) :=
    ntt.of_extension (schedule _ (utf8 "atomic joint projections v3") (by unfold TranscriptFrame.Valid; decide +kernel))
  have zero : NativeTranscriptFraming.Avoids marker (NativeGoldProfileParent.atomicZero (NativeGoldProfileParent.typedPrime digest)) :=
    phases.of_extension (schedule _ (utf8 "atomic packed zerocheck v4") (by unfold TranscriptFrame.Valid; decide +kernel))
  have columns : NativeTranscriptFraming.Avoids marker (NativeGoldProfileParent.atomicColumns (NativeGoldProfileParent.typedPrime digest)) :=
    zero.of_extension (schedule _ (utf8 "atomic Brakedown columns v5") (by unfold TranscriptFrame.Valid; decide +kernel))
  exact columns.of_extension (add _ (utf8 "classical trusted profile") (profileCodec.encode (description specification))
    ⟨by change (utf8 "classical trusted profile").length < _; decide +kernel, lt_of_le_of_lt (description_length specification)
      (by decide +kernel : 2048 < TranscriptFrame.lengthLimit)⟩ profileLabel)

theorem started_avoiding (specification : ClassicalGoldDescriptor.Specification) (profile : Profile)
    (built : NativeGoldProfileConstruction.build specification = .ok profile) (world : InputIndexedOracle.World)
    (parent : NativeTranscript.Transcript)
    (started : (OracleProgram.run (NativeGoldProfileParent.start profile) world).run.1 = some parent)
    (marker : TranscriptFrame.Frame) (kind : marker.kind ≠ 0)
    (primeLabel : marker.label ≠ utf8 "typed prime field")
    (scheduleLabel : marker.label ≠ utf8 "classical challenge schedule")
    (profileLabel : marker.label ≠ utf8 "classical trusted profile") :
    NativeTranscriptFraming.Avoids marker parent := by
  have exactProfile := (NativeGoldProfileConstruction.build_spec specification profile built).1
  rw [(NativeGoldProfileParent.start_origin profile world parent started).2, exactProfile]
  exact parent_avoiding specification _ marker kind primeLabel scheduleLabel profileLabel


end FormalProof4FHE.HasteBoots.NativeGoldProfileFrames
