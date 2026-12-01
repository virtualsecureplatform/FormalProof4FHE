module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedShape
public import FormalProof4FHE.HasteBoots.NativeTranscriptFraming
import all Init.Data.String.Defs
@[expose] public section

/-! Typed native packed ZeroCheck batch messages. Every nested Vec retains
its own usize header and every Goldilocks coefficient retains its raw word.
This is a structural prefix codec, not adversarial proof-byte refinement. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedZeroWire
open NativePrefixCodec (Vector Codec usize vector product transport)
open NativeUsizeMessage (Usize)
open NativeFieldRepresentation (GoldWord)
open NativeGoldPackedShape (Shape shapeCodec)
open NativeTranscript (Transcript)
open InputIndexedOracle (Input)

abbrev Row := NativePrefixCodec.Vector GoldWord
abbrev First := NativePrefixCodec.Vector Row
abbrev Statement := NativePrefixCodec.Vector Shape

structure Instance where
  first : First
  rest : NativePrefixCodec.Vector Row
  deriving DecidableEq

abbrev Proof := NativePrefixCodec.Vector Instance

structure RoundPacket where
  round : Usize
  messages : NativePrefixCodec.Vector Row
  deriving DecidableEq

def instanceEquiv : (First × NativePrefixCodec.Vector Row) ≃ Instance where
  toFun := fun pair => ⟨pair.1,pair.2⟩
  invFun := fun certificate => (certificate.first,certificate.rest)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def roundEquiv : (Usize × NativePrefixCodec.Vector Row) ≃ RoundPacket where
  toFun := fun pair => ⟨pair.1,pair.2⟩
  invFun := fun packet => (packet.round,packet.messages)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def rowCodec : Codec Row := vector usize
def firstCodec : Codec First := vector rowCodec
def instanceCodec : Codec Instance := transport (product firstCodec (vector rowCodec)) instanceEquiv
def proofCodec : Codec Proof := vector instanceCodec
def statementCodec : Codec Statement := vector shapeCodec
def roundCodec : Codec RoundPacket := transport (product usize (vector rowCodec)) roundEquiv

/-- The first-message vector is collected from the actual ordered proof. -/
def firsts (proof : Proof) : NativePrefixCodec.Vector First :=
  ⟨proof.val.map Instance.first,by simpa only [List.length_map] using proof.property⟩

theorem instance_encode (certificate : Instance) : instanceCodec.encode certificate =
    firstCodec.encode certificate.first ++ (vector rowCodec).encode certificate.rest := rfl

theorem round_encode (packet : RoundPacket) : roundCodec.encode packet =
    usize.encode packet.round ++ (vector rowCodec).encode packet.messages := rfl

theorem statement_prefix (statement : Statement) (suffix : Input) :
    statementCodec.read (statementCodec.encode statement ++ suffix) = some (statement,suffix) :=
  statementCodec.read_encode statement suffix

theorem proof_prefix (proof : Proof) (suffix : Input) :
    proofCodec.read (proofCodec.encode proof ++ suffix) = some (proof,suffix) := proofCodec.read_encode proof suffix

theorem round_prefix (packet : RoundPacket) (suffix : Input) :
    roundCodec.read (roundCodec.encode packet ++ suffix) = some (packet,suffix) := roundCodec.read_encode packet suffix

theorem statement_injective : Function.Injective statementCodec.encode := statementCodec.encode_injective
theorem round_injective : Function.Injective roundCodec.encode := roundCodec.encode_injective

def statementLabel : Input := NativeTranscript.utf8 "packed shared-challenge zerocheck v1"
def equalityIndexLabel : Input := NativeTranscript.utf8 "packed batch zero equality index"
def firstLabel : Input := NativeTranscript.utf8 "packed batch zero first messages"
def roundLabel : Input := NativeTranscript.utf8 "packed batch zero round messages"

def bindStatement (transcript : Transcript) (statement : Statement) : Transcript :=
  NativeTranscript.appendBytes transcript statementLabel (statementCodec.encode statement)

def bindFirst (transcript : Transcript) (proof : Proof) : Transcript :=
  NativeTranscript.appendBytes transcript firstLabel ((vector firstCodec).encode (firsts proof))

def bindRound (transcript : Transcript) (packet : RoundPacket) : Transcript :=
  NativeTranscript.appendBytes transcript roundLabel (roundCodec.encode packet)

/-- Different ordered metadata cannot share a framed verifier input through
serialization ambiguity. This does not assert collision-free oracle outputs. -/
theorem bindStatement_injective (transcript : Transcript) (left right : Statement)
    (leftFits : (statementCodec.encode left).length < TranscriptFrame.lengthLimit)
    (rightFits : (statementCodec.encode right).length < TranscriptFrame.lengthLimit)
    (same : (bindStatement transcript left).input = (bindStatement transcript right).input) : left = right := by
  change transcript.input ++ TranscriptFrame.encode ⟨1,statementLabel,statementCodec.encode left⟩ =
    transcript.input ++ TranscriptFrame.encode ⟨1,statementLabel,statementCodec.encode right⟩ at same
  have labelFits : statementLabel.length < TranscriptFrame.lengthLimit := by decide +kernel
  have frame := TranscriptFrame.encode_injective _ _ ⟨labelFits,leftFits⟩ ⟨labelFits,rightFits⟩
    (List.append_cancel_left same)
  exact statement_injective (congrArg TranscriptFrame.Frame.message frame)

end FormalProof4FHE.HasteBoots.NativeGoldPackedZeroWire
