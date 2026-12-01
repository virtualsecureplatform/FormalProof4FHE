module

public import FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire
public import FormalProof4FHE.HasteBoots.NativeBabyBearWordCodec
public import FormalProof4FHE.HasteBoots.NativeExactCodec
public import FormalProof4FHE.HasteBoots.NativeCanonicalLookupWire
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearKeySwitchBinding

open NativePrefixCodec (Codec Vector product usize)
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (BabyWord)
open NativeBabyBearWordCodec (Row rowCodec wordCodec)
open NativeGoldPbsSetupWire (SwitchingKey keyCodec rootsCodec)
open NativeTranscript (Transcript)
open InputIndexedOracle (Input)

/-- Ordered fields of the canonical key-switch binding tuple. The key
configuration and roots use the same codecs in both field profiles. -/
structure Binding where
  key : SwitchingKey
  degree : Usize
  contexts : Vector Digest
  accumulator : Row
  outputMask : Row
  outputBody : BabyWord
  coefficients : Vector Digest
  evaluations : Vector Digest
  inputRoot : Digest

def fields : Binding ≃
    (SwitchingKey × Usize × Vector Digest × Row × Row × BabyWord × Vector Digest × Vector Digest × Digest) where
  toFun value := (value.key, value.degree, value.contexts, value.accumulator, value.outputMask,
    value.outputBody, value.coefficients, value.evaluations, value.inputRoot)
  invFun value := ⟨value.1, value.2.1, value.2.2.1, value.2.2.2.1, value.2.2.2.2.1, value.2.2.2.2.2.1,
    value.2.2.2.2.2.2.1, value.2.2.2.2.2.2.2.1, value.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def codec : Codec Binding :=
  NativePrefixCodec.transport
    (product keyCodec (product usize (product rootsCodec (product rowCodec (product rowCodec
      (product wordCodec (product rootsCodec (product rootsCodec NativeByteCodec.digest)))))))) fields.symm

def label : Input := NativeTranscript.utf8 "packed canonical backend original key switch v1"

def append (parent : Transcript) (binding : Binding) : Transcript :=
  NativeTranscript.appendBytes parent label (codec.encode binding)

/-- The verifier opens the last coefficient commitment, at slot d,
with the coefficient context at slot zero. -/
def incrementSource (binding : Binding) (digits : ℕ) : Option NativeCanonicalLookupWire.Source := do
  let context ← binding.contexts.val[0]?
  let root ← binding.coefficients.val[digits]?
  pure (context, root)

def readIncrementSource (payload : Input) (digits : ℕ) : Option NativeCanonicalLookupWire.Source :=
  (NativeExactCodec.read codec payload).bind (fun binding => incrementSource binding digits)

theorem readIncrementSource_encode (binding : Binding) (digits : ℕ) :
    readIncrementSource (codec.encode binding) digits = incrementSource binding digits := by
  simp only [readIncrementSource, NativeExactCodec.read_encode, Option.bind_some]

/-- The shared transcript label is also used in Goldilocks. This reader
selects the degree-six, seven-digit BabyBear profile. -/
def readBabyBearIncrementSource (payload : Input) : Option NativeCanonicalLookupWire.Source := do
  let binding ← NativeExactCodec.read codec payload
  if binding.degree.val = 6 then incrementSource binding 7 else none

theorem readBabyBearIncrementSource_encode (binding : Binding) (degree : binding.degree.val = 6) :
    readBabyBearIncrementSource (codec.encode binding) = incrementSource binding 7 := by
  unfold readBabyBearIncrementSource
  rw [NativeExactCodec.read_encode]
  change (if binding.degree.val = 6 then incrementSource binding 7 else none) = _
  rw [ite_eq_left degree]

theorem readBabyBearIncrementSource_nonempty (payload : Input)
    (source : NativeCanonicalLookupWire.Source)
    (parsed : readBabyBearIncrementSource payload = some source) : 1 ≤ payload.length := by
  unfold readBabyBearIncrementSource at parsed
  obtain ⟨binding, found, _⟩ := Option.bind_eq_some_iff.mp parsed
  rw [← NativeExactCodec.read_sound codec payload binding found]
  change 1 ≤ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ List.ofFn binding.inputRoot)))))))).length
  simp only [List.length_append, List.length_ofFn]
  omega

theorem incrementSource_of_slots (binding : Binding) (digits : ℕ) (context root : Digest)
    (contextAt : binding.contexts.val[0]? = some context)
    (rootAt : binding.coefficients.val[digits]? = some root) :
    incrementSource binding digits = some (context, root) := by
  simp only [incrementSource, contextAt, rootAt]
  rfl

theorem readBabyBearIncrementSource_of_slots (binding : Binding) (context root : Digest)
    (degree : binding.degree.val = 6)
    (contextAt : binding.contexts.val[0]? = some context)
    (rootAt : binding.coefficients.val[7]? = some root) :
    readBabyBearIncrementSource (codec.encode binding) = some (context, root) := by
  rw [readBabyBearIncrementSource_encode binding degree]
  exact incrementSource_of_slots binding 7 context root contextAt rootAt

theorem append_input (parent : Transcript) (binding : Binding) :
    (append parent binding).input =
      parent.input ++ TranscriptFrame.encode ⟨1, label, codec.encode binding⟩ := rfl

end FormalProof4FHE.HasteBoots.NativeBabyBearKeySwitchBinding
