module
public import FormalProof4FHE.HasteBoots.HayateMessageRead

@[expose] public section
/-!
# BatchFold messages and the transition to a WHIR opening

A step is a pair of coefficients. The transcript also records
the position of the step. This prefix is common to both roles.
-/
namespace FormalProof4FHE.HasteBoots.HayateReadBatch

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

variable {d s m r q w : ℕ} {A : Type}

def coeff (p : Sextic × Sextic) := (decode p.1,decode p.2)

def poly (j : ℕ) := prefixed (ordinal j) HayateMessageBytes.pair

variable (xs : Stream)

def steps (d i : ℕ) :=
  collect fun j : Fin d => mask (j.val+2 ≤ i)
    (get xs "LiftWHIR sparse BatchFold polynomial v1" j.val (poly j.val) coeff)

def Sent (v : Fin d → K × K) (i : ℕ) :=
  ∀ j : Fin d, j.val+2 ≤ i →
    Supplied xs "LiftWHIR sparse BatchFold polynomial v1" j.val (poly j.val) coeff (v j)

theorem parsed (v : Fin d → K × K) (i : ℕ) :
    steps xs d i = some (fun j => if j.val+2 ≤ i then v j else 0) ↔ Sent xs v i := by
  rw [steps,collected]
  simp only [Sent,masked,supplied]

def stage (d : ℕ) (req : Option (Requests K s m r q w)) (opened : Option (Fin r → K))
    (read : ℕ → Option A) (i : ℕ) :=
  both Prod.mk (both Prod.mk req (steps xs d i))
    (whenReady (bill d).length i (both Prod.mk opened (read (i-(bill d).length))))

theorem checked (req : Option (Requests K s m r q w)) (opened : Option (Fin r → K))
    (read : ℕ → Option A) (a : Batch d s m r q w) (rest : ℕ → A) (i : ℕ) :
    stage xs d req opened read i = some (published a rest i) ↔
      (req = some a.req ∧ Sent xs a.sent i) ∧
      (d+2 ≤ i → opened = some a.opened ∧ read (i-(d+2)) = some (rest (i-(d+2)))) := by
  have len : (bill d).length = d+2 := by simp [bill]
  simp only [stage,published,visible,pair_eq,ready,parsed,len]

end
end FormalProof4FHE.HasteBoots.HayateReadBatch
