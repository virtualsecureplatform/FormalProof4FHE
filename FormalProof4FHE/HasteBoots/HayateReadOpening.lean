module
public import FormalProof4FHE.HasteBoots.HayateReadRows
public import FormalProof4FHE.HasteBoots.HayateReadBatch

@[expose] public section
/-!
# Both openings at their native offsets

Only the extension roots and replies are used to reconstruct the folds.
The first two DEEP replies are needed together for the first
row draw. Switching uses a single eta draw before WHIR.
-/
namespace FormalProof4FHE.HasteBoots.HayateReadOpening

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
open WhirProofBytes (index Vec Index)
open NativePrefixCodec (vector)
open HayateOpeningScript (Replies)
open HayateTables (Layout)
open HayateBatchFold (Requests)
open HayateBatchScript (Batch bill)
open HayateBatchPrefix (visible)
open HayateStageMessages (published)
open HayateWhirMessages (atTime)
open HayateReadRows (Plan)
open HayateReadBatch (stage)
open HayateStagePrefix (Size)
open HayateOpeningMessages (lift plain)
open HayateAnnouncements (Body Lift Plain)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)

variable {r g d : ℕ} {prof : Protocol16BlowupProfile} {A : Type}
variable (xs : Stream) (p : Plan r)

def answer (i : ℕ) : Option (Lift r) :=
  both Prod.mk (whenReady 2 i (p.replies xs))
    (whenReady (2+(HayateRowScript.bill r).length) i
      (HayateReadWhir.rotation xs (i-2-(HayateRowScript.bill r).length)))

def eta (i : ℕ) : Option Plain :=
  whenReady 1 i (HayateReadWhir.switching xs (i-1))

theorem answered (a : Replies r) (y : K) (u : HayateSuffix.Main) (i : ℕ) :
    answer xs p i = some (lift a y u i) ↔
      (2 ≤ i → p.Sent xs "LiftWHIR batch DEEP evals" a.first ∧
        p.Sent xs "LiftWHIR batch DEEP evals round 2" a.second) ∧
      (2+(r+2) ≤ i → HayateReadWhir.Rotation xs y u (i-2-(r+2))) := by
  have len : (HayateRowScript.bill r).length = r+2 := by simp [HayateRowScript.bill]
  simp only [answer,lift,pair_eq,ready,Plan.answered,HayateReadWhir.lift,len]

theorem switched (y : K) (u : HayateSuffix.Key) (i : ℕ) :
    eta xs i = some (plain y u i) ↔ (1 ≤ i → HayateReadWhir.Switching xs y u (i-1)) := by
  rw [eta,plain,ready,HayateReadWhir.plain]

abbrev Query (r : ℕ) (z : Size) := Requests K z.stages z.terms r z.queries z.width
abbrev Entry (r : ℕ) := Σ z : Size, Query r z

def body (d : ℕ) (req : Entry r) (opened : Option (Fin r → K)) (read : ℕ → Option A)
    (i : ℕ) : Option (Body d r A) :=
  (stage xs d (some req.2) opened read i).map (Sigma.mk req.1)

theorem checked {size : Size} (req : Entry r) (opened : Option (Fin r → K))
    (read : ℕ → Option A) (a : size.Sparse d r) (rest : ℕ → A) (i : ℕ) :
    body xs d req opened read i = some ⟨size,published a rest i⟩ ↔
      (req = ⟨size,a.req⟩ ∧ HayateReadBatch.Sent xs a.sent i) ∧
      (d+2 ≤ i → opened = some a.opened ∧ read (i-(d+2)) = some (rest (i-(d+2)))) := by
  rcases req with ⟨z,q⟩
  by_cases e : z = size
  · subst z
    simp only [body,Option.map_eq_some_iff,Sigma.mk.injEq,heq_eq_eq,true_and,exists_eq_right,
      HayateReadBatch.checked,Option.some.injEq]
  simp [body,Option.map_eq_some_iff,e]

def rotation (req : Entry r) (i : ℕ) :=
  body xs 18 req (p.lift xs) (answer xs p) i

def switching (size : p.count = r) (req : Entry r) (i : ℕ) :=
  body xs 11 req (p.plain xs size) (eta xs) i

theorem main (req : Entry r) (u : Main prof r) (i : ℕ) :
    rotation xs p req i = some (HayateAnnouncements.main u i) ↔
      (req = ⟨u.size,u.batch.req⟩ ∧ HayateReadBatch.Sent xs u.batch.sent i) ∧
      (20 ≤ i → p.Opened xs u.batch.opened ∧
        (2 ≤ i-20 → p.Sent xs "LiftWHIR batch DEEP evals" u.replies.first ∧
          p.Sent xs "LiftWHIR batch DEEP evals round 2" u.replies.second) ∧
        (2+(r+2) ≤ i-20 → HayateReadWhir.Rotation xs u.y u.tail (i-20-2-(r+2)))) := by
  rw [rotation,HayateAnnouncements.main,checked,Plan.lifted,answered]

theorem key (v : Plan (26*g+13)) (size : v.count = 26*g+13) (req : Entry (26*g+13))
    (u : Key prof g) (i : ℕ) :
    switching xs v size req i = some (HayateAnnouncements.key u i) ↔
      (req = ⟨u.size,u.batch.req⟩ ∧ HayateReadBatch.Sent xs u.batch.sent i) ∧
      (13 ≤ i → v.plain xs size = some u.batch.opened ∧
        (1 ≤ i-13 → HayateReadWhir.Switching xs u.y u.tail (i-13-1))) := by
  rw [switching,HayateAnnouncements.key,checked,switched]

end
end FormalProof4FHE.HasteBoots.HayateReadOpening
