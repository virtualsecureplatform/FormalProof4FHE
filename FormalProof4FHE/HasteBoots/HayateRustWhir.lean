module
public import FormalProof4FHE.HasteBoots.HayateRustChannel
public import FormalProof4FHE.HasteBoots.HayateReadWhir
public import FormalProof4FHE.HasteBoots.HayateSumcheckScript
public import FormalProof4FHE.HasteBoots.HayateFlow

@[expose] public section
/-!
# The transcript of a WHIR sumcheck call

The polynomial, its step number and the outer round number are posted
before the challenge. Keep both reader inputs for every successful step.
The conversion to a fixed tape needs only the local sampler condition.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustWhir

open InputIndexedOracle (Input World)
open TranscriptFrame (Frame encodeMany decodeAll Valid lengthLimit)
open NativeTranscript (Transcript finishField appendBytes utf8)
open HayateLeaves (Sextic decode)
open HayateReadWhir (poly coeff)
open HayatePayload (Stream fields atSlot)
open HayateGoldSix (K basis)
open HayateSumcheck (Message Messages Bytes)
open HayateQuantumFold (scalar)
open HayateReply (Available)
open HayateTypedInput (query prepare suffix)
open NativeFieldVector (State)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

abbrev Poly := Fin 3 → Sextic
abbrev post := "WHIR sumcheck poly v1"
abbrev alpha := "WHIR sumcheck alpha v1"
def draw := HayateDrawPlan.scalar alpha

def payload (r i : ℕ) (p : Poly) := (poly r i).encode p

theorem length (r i : ℕ) (p : Poly) : (payload r i p).length ≤ 165 := by
  change (HayatePayload.ordinal r ++ HayatePayload.ordinal i ++
    HayateMessageBytes.quadratic.encode p).length ≤ _
  have a (n : ℕ) : (HayatePayload.ordinal n).length ≤ 9 := NativeUsizeMessage.encode_length _
  have l : (HayateMessageBytes.quadratic.encode p).length = 3*49 := HayateMessageBytes.shape _
  rw [List.length_append,List.length_append,l]
  exact (Nat.add_le_add (Nat.add_le_add (a r) (a i)) le_rfl).trans (by decide)

def offered (s : Transcript) (r i : ℕ) (p : Poly) :=
  appendBytes s (utf8 post) (payload r i p)

def prompted (s : Transcript) (r i : ℕ) (p : Poly) :=
  prepare (offered s r i p) .extension

def request (s : Transcript) (r i : ℕ) (p : Poly) :=
  query (offered s r i p) draw

export HayateRustChannel (Reader value)
abbrev reply := HayateRustChannel.reply

def channel (r : ℕ) : HayateRustChannel.Channel Poly where
  post := post
  alpha := alpha
  payload := payload r
  title := by decide +kernel
  label := by decide +kernel
  valid i p := (length r i p).trans_lt (by decide)
  untouched := by decide +kernel

abbrev Batch (w : World) (r : ℕ) := HayateRustChannel.Batch w (channel r)

variable {w : World} {r : ℕ} {s t : Transcript}
    {as : List Sextic} {xs : List Reader} {k : ℕ}

/-- The native challenge input itself contains all polynomial messages
through the current step in the order required by the packet reader. -/
theorem Batch.published {v : Fin k → Poly}
    (ok : Batch w r 0 s (List.ofFn v) as t xs)
    {ys : Stream} (init : decodeAll s.input = some ys) (j : Fin k) (x : Reader)
    (whereAt : xs[j.val]? = some x) :
    HayateTypedInput.matchesDraw draw x.1 ∧
    ∃ fs, decodeAll x.1 = some fs ∧
      HayateReadWhir.Posted fs r (fields post ys).length (coeff ∘ v) j.val := by
  obtain ⟨typed,fs,hf,h⟩ := ok.slot init _ _ whereAt
  exact ⟨typed,fs,hf,fun a le => ⟨v a,h a le,rfl⟩⟩

end
end FormalProof4FHE.HasteBoots.HayateRustWhir
