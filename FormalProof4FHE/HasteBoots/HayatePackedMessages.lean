module
public import FormalProof4FHE.HasteBoots.HayateMessageRead

@[expose] public section
/-!
# Exact packed zerocheck messages for degree two

A packed first message has eight vectors of length 31. Each
subsequent message has 46 evaluations. Both length prefixes and
the raw little-endian coefficients are part of the transcript.
Different products share the same labels on the parent.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedMessages

open InputIndexedOracle (Input Byte)
open NativeTranscript (utf8)
open TranscriptFrame (Frame decodeAll)
open NativePrefixCodec (Codec usize fixed product readCount)
open NativeUsizeMessage (Usize)
open NativeExactCodec (read)
open WhirMultiProof (Raw raw array baseValue)
open WhirProofBytes (word)
open HayateLeaves (Sextic decode)
open HayateGoldSix (K basis)
open HayateProfiles (Tape)
open HayateHistory (Page)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000


open HayateMessageBytes (tuple extension)
open HayatePayload (Stream child parent fields atSlot get found collect collected prefixed ordinal)
open HayateMessageRead (Supplied supplied both both_eq pair_eq whenReady ready mask masked slots)
open HayateDelivered (packed each)
open HayateHadamard (shape)
open HayateAtomic (F)

structure Offset where
  first : ℕ
  rounds : ℕ

def Offset.shift (o : Offset) (n k : ℕ) : Offset := ⟨o.first+k,o.rounds+n*k⟩

variable {n t : ℕ} {A : Type}

def first := fixed (fixed word 31 (by decide)) 8 (by decide)
def round := fixed word 46 (by decide)

def lanes (d : Fin 8 → Fin 31 → Raw) : Fin 8 → Fin 31 → F :=
  fun j => baseValue ∘ d j

def values (d : Fin 46 → Raw) : Fin 46 → F := baseValue ∘ d

def parse (xs : Stream) (o : Offset) (n i : ℕ) :=
  both Prod.mk (mask (1 ≤ i) (get xs "packed zero first message" o.first first lanes))
    (collect fun j : Fin n => mask (j.val+2 ≤ i)
      (get xs "packed round" (o.rounds+j.val) round values))

def Posted (xs : Stream) (o : Offset) (u : HayateZero.Proof (shape t) n) (i : ℕ) :=
  (1 ≤ i → Supplied xs "packed zero first message" o.first first lanes u.first) ∧
  ∀ j : Fin n, j.val+2 ≤ i → Supplied xs "packed round" (o.rounds+j.val) round values (u.rest j)

theorem parsed (xs : Stream) (o : Offset) (u : HayateZero.Proof (shape t) n) (i : ℕ) :
    parse xs o n i = some (packed u i) ↔ Posted xs o u i := by
  unfold parse packed Posted
  erw [pair_eq,collected]
  apply and_congr
  · erw [masked,supplied]
  apply forall_congr'
  intro j
  erw [masked,supplied]

def active (len : ℕ) (parse : Fin n → ℕ → Option A) (i : ℕ) :=
  collect fun j =>
    if j.val*len ≤ i ∧ i < (j.val+1)*len then (parse j (i-j.val*len)).map some
    else some none

theorem selected (len : ℕ) (parse : Fin n → ℕ → Option A) (data : Fin n → ℕ → A) (i : ℕ) :
    active len parse i = some (each len data i) ↔
      ∀ j : Fin n, j.val*len ≤ i → i < (j.val+1)*len →
        parse j (i-j.val*len) = some (data j (i-j.val*len)) := by
  rw [active,collected]
  apply forall_congr'
  intro j
  by_cases lo : j.val*len ≤ i
  · by_cases hi : i < (j.val+1)*len <;> simp [each,lo,hi]
  simp [each,lo]

def trials (xs : Stream) (o : Offset) (n i : ℕ) :=
  active (n+2) (fun j : Fin 6 => parse xs (o.shift n j.val) n) (i-1)

theorem repeated (xs : Stream) (o : Offset)
    (u : Fin 6 → HayateZero.Proof (shape t) n) (i : ℕ) :
    trials xs o n i = some (each (n+2) (fun j => packed (u j)) (i-1)) ↔
      ∀ j : Fin 6, j.val*(n+2) ≤ i-1 → i-1 < (j.val+1)*(n+2) →
        Posted xs (o.shift n j.val) (u j) (i-1-j.val*(n+2)) := by
  erw [trials,selected]
  refine forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  exact parsed xs (o.shift n j.val) (u j) _

end
end FormalProof4FHE.HasteBoots.HayatePackedMessages
