module
public import FormalProof4FHE.HasteBoots.HayateMessageRead

@[expose] public section
/-!
# Reading the WHIR child at any challenge

The first extension root is numbered one in the verifier.
Steps within a sumcheck start at zero. Each OOD evaluation is
visible before the corresponding coset query and batching draw.
-/
namespace FormalProof4FHE.HasteBoots.HayateReadWhir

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
open NativeByteCodec (digest)
open NativeRootMessage (Digest)
open HayateMessageBytes (quadratic final)
open HayateWhirMessages (part atTime shown liftData plainData)
open HayateSumcheck (Messages)
open HayateSuffix (Main Key)
variable {A : Type} {k : ℕ}

def coeff (v : Fin 3 → Sextic) : HayateSumcheck.Message := decode ∘ v

def poly (r j : ℕ) := prefixed (ordinal r ++ ordinal j) quadratic

variable (xs : Stream)

def readRound (r k : ℕ) (next : ℕ → Option A) (i : ℕ) :=
  both Prod.mk
    (whenReady k i (get xs "WHIR round root v1" (r-1) (prefixed (ordinal r) digest) id))
    (both Prod.mk
      (whenReady (k+1) i (get xs "WHIR ood eval v1" (r-1) (prefixed (ordinal r) extension) decode))
      (whenReady (k+3) i (next (i-(k+3)))))

def Sent (r k : ℕ) (root : Digest) (y : K) (i : ℕ) :=
  (k ≤ i → Supplied xs "WHIR round root v1" (r-1) (prefixed (ordinal r) digest) id root) ∧
  (k+1 ≤ i → Supplied xs "WHIR ood eval v1" (r-1) (prefixed (ordinal r) extension) decode y)

theorem round (r k : ℕ) (root : Digest) (y : K) (next : ℕ → Option A) (data : ℕ → A) (i : ℕ) :
    readRound xs r k next i = some (part k root y data i) ↔
      Sent xs r k root y i ∧ (k+3 ≤ i → next (i-(k+3)) = some (data (i-(k+3)))) := by
  simp only [readRound,part,pair_eq,ready,supplied,Sent,and_assoc]

def sumcheck (r start k i : ℕ) :=
  collect fun j : Fin k => mask (j.val ≤ i)
    (get xs "WHIR sumcheck poly v1" (start+j.val) (poly r j.val) coeff)

def Posted (r start : ℕ) (m : Messages k) (i : ℕ) :=
  ∀ j : Fin k, j.val ≤ i →
    Supplied xs "WHIR sumcheck poly v1" (start+j.val) (poly r j.val) coeff (m j)

theorem messages (r start : ℕ) (m : Messages k) (i : ℕ) :
    sumcheck xs r start k i = some (shown m i) ↔ Posted xs r start m i := by
  unfold sumcheck shown
  rw [collected]
  simp only [masked,supplied,Posted]

def last (k i : ℕ) :=
  whenReady k i (get xs "WHIR final poly v1" 0 final (fun v => decode ∘ v))

def Final (k : ℕ) (f : Fin 64 → K) (i : ℕ) :=
  k ≤ i → Supplied xs "WHIR final poly v1" 0 final (fun v => decode ∘ v) f

theorem terminal (k : ℕ) (f : Fin 64 → K) (i : ℕ) :
    last xs k i = some (atTime k f i) ↔ Final xs k f i := by
  rw [last,ready,supplied]
  rfl

def rotation :=
  readRound xs 1 0 fun i =>
    both Prod.mk (sumcheck xs 1 0 4 i) (readRound xs 2 4 (fun j =>
      both Prod.mk (sumcheck xs 2 4 4 j) (readRound xs 3 4 (fun k =>
        both Prod.mk (sumcheck xs 3 8 4 k) (last xs 4 k)) j)) i)

def switching :=
  readRound xs 1 0 fun i =>
    both Prod.mk (sumcheck xs 1 0 3 i) (readRound xs 2 3 (fun j =>
      both Prod.mk (sumcheck xs 2 3 2 j) (last xs 2 j)) i)

def Rotation (y : K) (p : Main) (i : ℕ) :=
  Sent xs 1 0 p.first.tree.root y i ∧ (3 ≤ i →
  let a := i-3
  Posted xs 1 0 p.first.msg a ∧ Sent xs 2 4 p.second.tree.root p.a a ∧ (7 ≤ a →
  let b := a-7
  Posted xs 2 4 p.second.msg b ∧ Sent xs 3 4 p.third.tree.root p.b b ∧ (7 ≤ b →
  let c := b-7
  Posted xs 3 8 p.third.msg c ∧ Final xs 4 p.poly c)))

def Switching (y : K) (p : Key) (i : ℕ) :=
  Sent xs 1 0 p.first.tree.root y i ∧ (3 ≤ i →
  let a := i-3
  Posted xs 1 0 p.first.msg a ∧ Sent xs 2 3 p.second.tree.root p.a a ∧ (6 ≤ a →
  let b := a-6
  Posted xs 2 3 p.second.msg b ∧ Final xs 2 p.poly b))

theorem lift (y : K) (p : Main) (i : ℕ) :
    rotation xs i = some (liftData y p i) ↔ Rotation xs y p i := by
  simp only [rotation,liftData,round,pair_eq,messages,terminal,Rotation]

theorem plain (y : K) (p : Key) (i : ℕ) :
    switching xs i = some (plainData y p i) ↔ Switching xs y p i := by
  simp only [switching,plainData,round,pair_eq,messages,terminal,Switching]

end
end FormalProof4FHE.HasteBoots.HayateReadWhir
