module
import all Init.Data.String.Defs
public import FormalProof4FHE.HasteBoots.WhirNativeFractionProgram

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionBounds
open InputIndexedOracle (Input World)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGkrLayout (Chain Index Layer)
open WhirGkrExecution (Wires muTag zkTag alphaTag rhoTag)
open WhirLookupRegistration (Setup)
open WhirForkExecution (Step Series scalar)
open WhirHonestLoop (Run parts done)
noncomputable section

open WhirRowSearch (streamKey source)
open WhirRowReplay (stride)
open NativeTranscript (beginField absorb)
open TranscriptFrame (encode_length littleEndian_length)

set_option maxRecDepth 8192 in
theorem scalarStride (pr : Digest) (tag : Input) :
    stride pr tag = 1296 + 2*tag.length := by
  unfold stride streamKey source TypedFieldRequest.scalarPhase beginField absorb
  simp only [WriterT.run_mk,List.length_append,encode_length,littleEndian_length]
  have size : (NativeExtensionRequest.prepare
      (TypedFieldRequest.prepare ⟨[],pr⟩ .scalar) 4 7).input.length = 1158 := by
    simp only [NativeExtensionRequest.prepare,TypedFieldRequest.prepare,
      NativeTranscript.appendBytes,absorb,List.length_append,encode_length,List.length_nil,
      NativeExtensionDescriptor.descriptor,NativeExtensionDescriptor.tableBytes_length]
    decide +kernel
  rw [size]
  omega

open WhirNativeFractionReplay (Event Replay lengthStep)

/-- Charged bytes exclude the initial domain selection. The request stream
receives the entire pending transcript, the receipt stream receives 34
fixed bytes and eight more bytes per trial. -/
def after (n : ℕ) (x : Event) := n + x.extra.length + 2*x.tag.length + 1296

def finish (n : ℕ) : List Event → ℕ
  | [] => n
  | x::xs => finish (after n x) xs

def fixedBytes (n : ℕ) : List Event → ℕ
  | [] => 0
  | x::xs => n + x.extra.length + x.tag.length + 1233 + fixedBytes (after n x) xs

theorem finishAppend (n : ℕ) (xs ys : List Event) :
    finish n (xs++ys) = finish (finish n xs) ys := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => exact ih (after n x)

theorem fixedAppend (n : ℕ) (xs ys : List Event) :
    fixedBytes n (xs++ys) = fixedBytes n xs + fixedBytes (finish n xs) ys := by
  induction xs generalizing n with
  | nil => simp [fixedBytes,finish]
  | cons x xs ih => rw [List.cons_append,fixedBytes,fixedBytes,finish,ih]; omega

theorem finishReplay {pr : Digest} {fuel : ℕ} {w : World} {a b : Input}
    {xs : List Event} {log : List Observation} (path : Replay pr fuel w a xs b log) :
    finish a.length xs = b.length := by
  induction path with
  | nil => rfl
  | @next a mid post x es head tail run _ ih =>
    have len := lengthStep (a := a) (x := x) run
    rw [scalarStride] at len
    rw [finish,show after a.length x = mid.length by unfold after; omega,ih]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionBounds
