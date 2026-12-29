module
public import FormalProof4FHE.HasteBoots.HayateReadWhir

@[expose] public section
/-!
# Row order and multiroot opening payloads

The lifted instance records a vector for each physical table.
There can be fewer rows in a table than the nominal capacity.
The other instance records one scalar for each root.
-/
namespace FormalProof4FHE.HasteBoots.HayateReadRows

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

variable {n r : ℕ} {A : Type}

abbrev Nested (n : ℕ) := Fin n → Vec Sextic

def nested (fits : n < 2^64) := fixed (vector extension) n fits

structure Plan (r : ℕ) where
  count : ℕ
  layout : Layout count
  size : layout.size = r
  fits : count < 2^64

namespace Plan

variable (p : Plan r)

def Valid (v : Nested p.count) :=
  ∀ j, (v j).val.length = p.layout.rows j

def cell (v : Nested p.count) (ok : p.Valid v) (k : Σ i, Fin (p.layout.rows i)) : K :=
  decode ((v k.1).val[k.2.val]'(by rw [ok]; exact k.2.isLt))

def flatten (v : Nested p.count) (ok : p.Valid v) (j : Fin r) : K :=
  p.cell v ok (p.layout.unpackRow (j.cast p.size.symm))

def global (a : Fin p.count) (b : Fin (p.layout.rows a)) : Fin r :=
  (finSigmaFinEquiv (n := p.layout.rows) ⟨a,b⟩).cast p.size

theorem position (v : Nested p.count) (ok : p.Valid v)
    (a : Fin p.count) (b : Fin (p.layout.rows a)) :
    p.flatten v ok (p.global a b) = p.cell v ok ⟨a,b⟩ := by
  unfold flatten global
  exact congrArg (p.cell v ok) (WhirLookupLayout.unpack p.layout.rows ⟨a,b⟩)

theorem offset (a : Fin p.count) (b : Fin (p.layout.rows a)) :
    (p.global a b).val = WhirTableRows.offset p.layout.rows a + b.val := by
  rw [global,Fin.val_cast,finSigmaFinEquiv_apply]
  rfl

def metadata :=
  product (fixed digest p.count p.fits)
    (product (fixed index p.count p.fits) (fixed index p.count p.fits))

def instanceCodec (c : Codec A) :=
  prefixed (digest.encode p.layout.ctx ++ (fixed digest p.count p.fits).encode p.layout.commit)
    (product p.metadata c)

def values (v : Nested p.count) :=
  if ok : p.Valid v then some (p.flatten v ok) else none

variable (xs : Stream)

def rows (name : String) :=
  (get xs name 0 (nested p.fits) id).bind p.values

def Sent (name : String) (claims : Fin r → K) :=
  ∃ v, atSlot xs name 0 = some ((nested p.fits).encode v) ∧
    ∃ ok : p.Valid v, p.flatten v ok = claims

theorem parsed (name : String) (claims : Fin r → K) :
    p.rows xs name = some claims ↔ p.Sent xs name claims := by
  rw [rows,Option.bind_eq_some_iff]
  apply exists_congr
  intro v
  rw [found]
  simp only [id_eq,exists_eq_right]
  apply and_congr_right
  intro _
  unfold values
  split
  · rename_i ok
    simp [ok]
  · rename_i bad
    simp [bad]

def replies :=
  both Replies.mk (p.rows xs "LiftWHIR batch DEEP evals")
    (p.rows xs "LiftWHIR batch DEEP evals round 2")

theorem answered (a : Replies r) :
    p.replies xs = some a ↔
      p.Sent xs "LiftWHIR batch DEEP evals" a.first ∧
      p.Sent xs "LiftWHIR batch DEEP evals round 2" a.second := by
  cases a
  rw [replies,both_eq _ (fun _ _ _ _ => Replies.mk.inj),parsed,parsed]

def lift :=
  (get xs "HasteBoots LiftWHIR multi-root v3" 0
    (p.instanceCodec (nested p.fits)) Prod.snd).bind p.values

def Opened (claims : Fin r → K) :=
  ∃ v, Supplied xs "HasteBoots LiftWHIR multi-root v3" 0
    (p.instanceCodec (nested p.fits)) Prod.snd v ∧ ∃ ok : p.Valid v, p.flatten v ok = claims

theorem lifted (claims : Fin r → K) : p.lift xs = some claims ↔ p.Opened xs claims := by
  rw [lift,Option.bind_eq_some_iff]
  apply exists_congr
  intro v
  rw [supplied]
  apply and_congr_right
  intro _
  unfold values
  split
  · rename_i ok
    simp [ok]
  · rename_i bad
    simp [bad]

def decodePlain (size : p.count = r) (v : Fin p.count → Sextic) (i : Fin r) :=
  decode (v (i.cast size.symm))

def plain (size : p.count = r) :=
  get xs "WHIR shared multi-root instance v2" 0
    (p.instanceCodec (fixed extension p.count p.fits)) (p.decodePlain size ∘ Prod.snd)

theorem simple (size : p.count = r) (claims : Fin r → K) :
    p.plain xs size = some claims ↔
      Supplied xs "WHIR shared multi-root instance v2" 0
        (p.instanceCodec (fixed extension p.count p.fits)) (p.decodePlain size ∘ Prod.snd) claims :=
  supplied _ _ _ _ _ _

end Plan
end
end FormalProof4FHE.HasteBoots.HayateReadRows
