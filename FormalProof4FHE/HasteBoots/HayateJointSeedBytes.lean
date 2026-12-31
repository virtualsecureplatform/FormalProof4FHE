module
public import FormalProof4FHE.HasteBoots.HayateJointHeader
public import FormalProof4FHE.HasteBoots.HayateDeferredBytes

@[expose] public section
/-! Read the 64-byte seed request used by projected.rs. Bincode
writes three variable-length vectors for the directory, followed by the
point and targets. The seed request is preceded immediately by the
claims frame. The child records explicit row layouts before gamma. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire
open NativeRootMessage (Digest)
open WhirTableSlots (Tables)
open NativePrefixCodec (product vector)
open NativeByteCodec (digest)
open WhirProofBytes (Vec)
open NativeTranscript (utf8)
open HayatePayload (Stream message fields)
open TranscriptFrame (decodeAll encodeMany littleEndian)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

namespace Seed

abbrev Payload := Vec Digest × Vec WhirProofBytes.Index × Vec WhirProofBytes.Index ×
  Vec HayateLeaves.Sextic × Vec HayateLeaves.Sextic

def payload : NativePrefixCodec.Codec Payload :=
  product (vector digest) (product (vector WhirProofBytes.index) (product
    (vector WhirProofBytes.index) (product (vector HayateMessageBytes.extension)
    (vector HayateMessageBytes.extension))))

def listOf {X : Type} {n : ℕ} (cap : n < 2^64) (f : Fin n → X) : Vec X :=
  ⟨List.ofFn f,by simpa only [List.length_ofFn]⟩

def pack {t : ℕ} (a : Tables t) (fit : t < 2^64)
    (x v : Vec HayateLeaves.Sextic) : Payload :=
  (listOf fit (fun j => (a.desc j).tree),listOf fit (fun j => (a.desc j).slot),
    listOf fit (fun j => (a.desc j).count),x,v)

def claimsLabel := "hayate/prs/batchfold/claims/v1"
def seedLabel := "hayate/prs/batchfold/seed/v1"
def layoutLabel := "LiftWHIR deferred row layouts v1"

def requestFrame : TranscriptFrame.Frame := ⟨2,utf8 seedLabel,littleEndian 8 64⟩

def stream (pre : Stream) (u : Payload) :=
  pre ++ [message claimsLabel (payload.encode u),requestFrame]

def key (pre : Stream) (u : Payload) := encodeMany (stream pre u)

theorem encode_append (xs ys : Stream) :
    encodeMany (xs ++ ys) = encodeMany xs ++ encodeMany ys := by
  induction xs <;> simp_all [encodeMany]

theorem key_input (pre : Stream) (u : Payload) (profile : Digest) :
    key pre u = NativeTranscript.requestInput
      (NativeTranscript.appendBytes ⟨encodeMany pre,profile⟩ (utf8 claimsLabel) (payload.encode u))
      (utf8 seedLabel) 64 := by
  simp [key,stream,encode_append,encodeMany,NativeTranscript.requestInput,NativeTranscript.absorb,
    NativeTranscript.appendBytes,message,requestFrame]

def readFrames (xs : Stream) : Option (Stream × Payload) := do
  let req::msg::pre ← some xs.reverse | none
  guard (req = requestFrame ∧ msg.kind = 1 ∧ msg.label = utf8 claimsLabel)
  let u ← NativeExactCodec.read payload msg.message
  return (pre.reverse,u)

def readKey (xs : Bytes) := (decodeAll xs).bind readFrames

theorem read_key (pre : Stream) (u : Payload)
    (valid : ∀ f ∈ stream pre u, TranscriptFrame.Valid f) :
    readKey (key pre u) = some (pre,u) := by
  rw [readKey,key,TranscriptFrame.decodeAll_encodeMany _ valid]
  simp [readFrames,stream,message,guard,NativeExactCodec.read_encode]

def readRows (dense : ℕ) (pre : Stream) (u : Payload) : Option (List ℕ) :=
  match HayatePayload.fields layoutLabel pre with
  | [] => some (List.replicate u.1.val.length (if u.2.2.2.1.val.length = 11 then 1 else dense))
  | [xs] => (NativeExactCodec.read (vector HayateDeferredBytes.layout) xs).map
      (fun layouts => layouts.val.map (fun l => l.1.val))
  | _ => none

theorem explicit_rows {dense : ℕ} {pre : Stream} (u : Payload)
    (maps : Vec HayateDeferredBytes.Layout)
    (present : HayatePayload.fields layoutLabel pre =
      [(vector HayateDeferredBytes.layout).encode maps]) :
    readRows dense pre u = some (maps.val.map (fun l => l.1.val)) := by
  simp only [readRows,present,NativeExactCodec.read_encode,Option.map_some]

theorem implicit_rows {dense : ℕ} {pre : Stream} (u : Payload)
    (absent : HayatePayload.fields layoutLabel pre = []) :
    readRows dense pre u = some (List.replicate u.1.val.length
      (if u.2.2.2.1.val.length = 11 then 1 else dense)) := by
  rw [readRows,absent]

end Seed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
