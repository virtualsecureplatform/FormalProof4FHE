module
public import FormalProof4FHE.HasteBoots.HayateMessageRead

@[expose] public section
/-!
# Decoding the multiplicative GKR child transcript

At a batching challenge, the new layer has no prover message yet.
At rho the corresponding cubic has already been absorbed. The two
child evaluations per request appear only at the fold challenge.
-/
namespace FormalProof4FHE.HasteBoots.HayateGkrMessages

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
open HayateMessageBytes (cubic evaluations)
open HayateProductLayer (Proof Pairs)
open HayateProductTree (calls)
open HayateBranches (visible sent)
variable {k n jobs : ℕ}

def pairs (d : Fin jobs → Sextic × Sextic) : Pairs jobs :=
  fun j => (decode (d j).1,decode (d j).2)

def coefficients (d : Fin 4 → Sextic) : HayateCubic.Message := decode ∘ d

def slot (k j : ℕ) := k*(k-1)/2 + j

def poly (k j : ℕ) := prefixed (ordinal k ++ ordinal j) cubic

def kids (k : ℕ) (fit : jobs < 2^64) :=
  prefixed (ordinal k) (evaluations jobs fit)

variable (xs : Stream) (fit : jobs < 2^64)

def layer (k i : ℕ) : Option (Proof jobs k) :=
  both Proof.mk
    (collect fun j : Fin k => mask (j.val < i)
      (get xs "Mult-GKR sumcheck poly v1" (slot k j.val) (poly k j.val) coefficients))
    (mask (k < i) (get xs "Mult-GKR child evals v1" (k-1) (kids k fit) pairs))

def SentLayer (u : Proof jobs k) (i : ℕ) :=
  (∀ j : Fin k, j.val < i → Supplied xs "Mult-GKR sumcheck poly v1"
    (slot k j.val) (poly k j.val) coefficients (u.msg j)) ∧
  (k < i → Supplied xs "Mult-GKR child evals v1" (k-1) (kids k fit) pairs u.child)

theorem decode_layer (u : Proof jobs k) (i : ℕ) :
    layer xs fit k i = some (sent u i) ↔ SentLayer xs fit u i := by
  unfold layer sent SentLayer
  rw [both_eq _ (fun _ _ _ _ => Proof.mk.inj),collected]
  simp only [masked,supplied]

def cut : (n : ℕ) → ℕ → Option (HayateProductTree.Path jobs n)
  | 0,_ => (get xs "Mult-GKR top evals v1" 0 (evaluations jobs fit) pairs).map HayateProductTree.Path.top
  | n+1,i => both HayateProductTree.Path.step (cut n i) (layer xs fit (n+1) (i-(calls n).length))

def Sent : {n : ℕ} → HayateProductTree.Path jobs n → ℕ → Prop
  | 0,.top v,_ => Supplied xs "Mult-GKR top evals v1" 0 (evaluations jobs fit) pairs v
  | n+1,.step p u,i => Sent p i ∧ SentLayer xs fit u (i-(calls n).length)

theorem decode_path (p : HayateProductTree.Path jobs n) (i : ℕ) :
    cut xs fit n i = some (visible p i) ↔ Sent xs fit p i := by
  induction p with
  | top => simp [cut,visible,Sent,Option.map_eq_some_iff,supplied]
  | step p u ih =>
    rw [cut,visible,Sent,both_eq _ (fun _ _ _ _ => HayateProductTree.Path.step.inj),ih,decode_layer]

def reveal (jobs n : ℕ) (fit : jobs < 2^64) (i : ℕ) :=
  whenReady (2*jobs) i (cut xs fit n (i-2*jobs))

theorem decode_branch (p : HayateProductTree.Path jobs n) (i : ℕ) :
    reveal xs jobs n fit i =
      some (if 2*jobs ≤ i then some (visible p (i-2*jobs)) else none) ↔
      (2*jobs ≤ i → Sent xs fit p (i-2*jobs)) := by
  unfold reveal
  rw [← decode_path]
  exact ready _ _ _ _

end
end FormalProof4FHE.HasteBoots.HayateGkrMessages
