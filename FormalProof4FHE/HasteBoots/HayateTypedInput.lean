module
public import FormalProof4FHE.HasteBoots.HayateDrawSizes
public import FormalProof4FHE.HasteBoots.HayateReply
public import FormalProof4FHE.HasteBoots.HayateCosets
public import FormalProof4FHE.HasteBoots.NativePrimeRequest
import all Init.Data.String.Defs

@[expose] public section
/-!
# Typed input suffixes of the planned requests

The prime vectors use the vector getter. A sextic draw uses the
scalar getter, then the complete multiplication table. A coset
draw uses the bytes getter. The prelude starts at the current
transcript after all preceding messages.
-/
namespace FormalProof4FHE.HasteBoots.HayateTypedInput

open InputIndexedOracle (Input World)
open NativeTranscript (Transcript appendBytes requestInput utf8)
open TranscriptFrame (Frame encode encodeMany decodeAll lengthLimit littleEndian fromLittleEndian)
open HayateDomains (framed challenge)
open HayateCollector (prime)
open HayateDrawPlan (Kind Draw Entry)
open HayateDrawSizes (Fits)
open HayateFieldRequest (address)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

def typed (vector : Bool) : Frame :=
  ⟨1,utf8 "typed request kind",if vector then utf8 "vector" else utf8 "scalar"⟩

def marker (ext : Bool) : Frame :=
  ⟨1,utf8 "field challenge kind",if ext then utf8 "extension vector" else utf8 "prime vector"⟩

def basis : Frame :=
  ⟨1,utf8 "extension basis",NativeExtensionDescriptor.descriptor 6 7⟩

def pre : Kind → List Frame
  | .prime _ => [typed true,marker false]
  | .extension => [typed false,marker true,basis]
  | .cosets _ => []

def prepare (s : Transcript) : Kind → Transcript
  | .prime _ => NativePrimeRequest.prepare s .vector
  | .extension => NativeExtensionRequest.prepare (TypedFieldRequest.prepare s .scalar) 6 7
  | .cosets _ => s

def field (a : Input) (n : ℕ) : Frame := ⟨4,a,littleEndian 16 prime ++ littleEndian 8 n⟩

def last (a : Input) : Kind → Frame
  | .prime n => field a n
  | .extension => field a 6
  | .cosets t => ⟨2,a,littleEndian 8 (t*8)⟩

def query (s : Transcript) (d : Draw) :=
  let t := prepare s d.kind
  let a := utf8 d.label
  match d.kind with
  | .prime n => address t a n
  | .extension => address t a (1*6)
  | .cosets n => requestInput t a (n*8)

def suffix (d : Draw) := pre d.kind ++ [last (utf8 d.label) d.kind]

def matchesDraw (d : Draw) (x : Input) := ∃ ps, decodeAll x = some (ps ++ suffix d)

theorem descriptor :
    basis.message = NativeExtensionDescriptor.basisDescriptor HayateGoldSix.basis :=
  HayateGoldSix.descriptor_eq.symm

theorem validBasis : TranscriptFrame.Valid basis :=
  ⟨by change (utf8 "extension basis").length < lengthLimit; decide +kernel,
    by rw [descriptor,HayateGoldSix.descriptor_length]; decide⟩

theorem validPre (k : Kind) : ∀ f ∈ pre k, TranscriptFrame.Valid f := by
  have ta (b : Bool) : TranscriptFrame.Valid (typed b) := by
    cases b <;> unfold TranscriptFrame.Valid <;> decide +kernel
  have ma (b : Bool) : TranscriptFrame.Valid (marker b) := by
    cases b <;> unfold TranscriptFrame.Valid <;> decide +kernel
  cases k <;> simp [pre,ta,ma,validBasis]

theorem validLast (a : Input) (fit : a.length < lengthLimit) (k : Kind) :
    TranscriptFrame.Valid (last a k) := by
  cases k <;> refine ⟨fit,?_⟩ <;>
    simp only [last,field,List.length_append,TranscriptFrame.littleEndian_length] <;> decide

theorem appendMany (xs ys : List Frame) : encodeMany (xs ++ ys) = encodeMany xs ++ encodeMany ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,encodeMany,ih,List.append_assoc]

theorem prelude (s : Transcript) (k : Kind) :
    (prepare s k).input = s.input ++ encodeMany (pre k) := by
  cases k with
  | prime => exact NativePrimeRequest.prepare_input s .vector
  | extension =>
    simp only [prepare,NativeExtensionRequest.prepare_input,TypedFieldRequest.prepare,
      NativeTranscript.appendBytes,NativeTranscript.absorb,pre,typed,marker,basis,
      TypedFieldRequest.kindBytes,encodeMany,List.append_assoc,↓reduceIte]
    rfl
  | cosets => exact (List.append_nil _).symm

theorem encoded (s : Transcript) (d : Draw) :
    query s d = s.input ++ encodeMany (suffix d) := by
  have h : query s d = (prepare s d.kind).input ++ encode (last (utf8 d.label) d.kind) := by
    cases d with
    | mk label k cost => cases k <;> rfl
  rw [h,prelude,suffix,HayateDomains.snoc,List.append_assoc]

theorem recognized (s : Transcript) (ok : framed s) (d : Draw)
    (fit : (utf8 d.label).length < lengthLimit) : matchesDraw d (query s d) := by
  obtain ⟨_,ps,ep⟩ := ok
  have h := TranscriptFrame.decodeAll_sound _ _ ep
  refine ⟨ps,?_⟩
  rw [encoded,h.2,← appendMany]
  apply TranscriptFrame.decodeAll_encodeMany
  intro f hf
  rcases List.mem_append.mp hf with h₁|h₂
  · exact h.1 _ h₁
  rcases List.mem_append.mp h₂ with h₁|h₂
  · exact validPre _ _ h₁
  rw [List.mem_singleton.mp h₂]
  exact validLast _ fit _

end
end FormalProof4FHE.HasteBoots.HayateTypedInput
