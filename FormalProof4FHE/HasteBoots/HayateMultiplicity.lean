module
public import FormalProof4FHE.HasteBoots.HayateGkrMessages

@[expose] public section
/-!
# Integer preflight and reconstruction of lookup jobs

The parent supplies one vector of u32 multiplicities per request.
The public request map may reuse a vector across repetitions.
Every decoded row has the public table length and exact integer sum.
The parent occurrence number distinguishes the two roles.
-/
namespace FormalProof4FHE.HasteBoots.HayateMultiplicity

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
open WhirProofBytes (Index Vec index)
open NativePrefixCodec (vector)
open HayateCandidates (Row)
open HayateGrand (Job)
open HayateGkrMessages (Sent reveal decode_branch)
open HayateBranches (announced)

variable {I : Type} {r n j : ℕ}

structure Request (I : Type) where
  degree : ℕ
  columns : degree ≤ 2
  entries : ℕ
  bound : entries ≤ 1024
  table : HayateLookup.Rows K entries degree
  source : I → Fin (degree+1) → Row

structure Plan (I : Type) (r j : ℕ) where
  requests : Fin r → Request I
  order : Fin j → Fin r
  covers : Function.Surjective order
  fits : r < 2^64
  width : j < 2^64

abbrev Counts (r : ℕ) := Fin r → Vec Index

def codec (fits : r < 2^64) : Codec (Counts r) := fixed (vector index) r fits

def mult (m : Vec Index) (l : ℕ) := (m.val[l]?.getD 0).val

theorem atIndex (m : Vec Index) (l : ℕ) (h : l < m.val.length) :
    mult m l = m.val[l].val := by simp [mult,h]

def Valid (p : Plan I r j) (n : ℕ) (m : Counts r) :=
  ∀ a : Fin r, (m a).val.length = (p.requests a).entries ∧
    ∑ l : Fin (p.requests a).entries, mult (m a) l.val = 2^n

theorem no_wrap (p : Plan I r j) (m : Counts r) (a : Fin r) :
    ∑ l : Fin (p.requests a).entries, mult (m a) l.val < 2^64 :=
  HayateGrand.no_overflow _ (fun _ => Fin.isLt _) (p.requests a).bound

def fill (p : Plan I r j) (n : ℕ) (m : Counts r) (ok : Valid p n m) :
    Fin j → Job I n := fun i =>
  let a := p.order i
  let t := p.requests a
  ⟨t.degree,t.columns,t.entries,t.bound,t.table,fun l => mult (m a) l.val,(ok a).2,t.source⟩

def load (p : Plan I r j) (n : ℕ) (xs : Stream) (slot : ℕ) :=
  (get xs "canonical mult-gkr multiplicities v1" slot (codec p.fits) id).bind fun m =>
    if ok : Valid p n m then some (fill p n m ok) else none

def Provided (p : Plan I r j) (xs : Stream) (slot : ℕ) (t : Fin j → Job I n) :=
  ∃ m : Counts r, atSlot xs "canonical mult-gkr multiplicities v1" slot =
    some ((codec p.fits).encode m) ∧ ∃ ok : Valid p n m, fill p n m ok = t

theorem loaded (p : Plan I r j) (xs : Stream) (slot : ℕ) (t : Fin j → Job I n) :
    load p n xs slot = some t ↔ Provided p xs slot t := by
  unfold load Provided
  rw [Option.bind_eq_some_iff]
  apply exists_congr
  intro m
  rw [found]
  simp only [id_eq,exists_eq_right]
  apply and_congr_right
  intro _
  split
  · rename_i ok
    simp [ok]
  · rename_i bad
    simp [bad]

def lookup (p : Plan I r j) (n slot : ℕ) (z : Page) (i : ℕ) :=
  both Prod.mk (load p (n+1) (parent z) slot) (reveal (child z) j n p.width i)

theorem decoded (p : Plan I r (j+1)) (slot : ℕ) (z : Page) (i : ℕ)
    (u : HayateGkr.Data I j n) :
    lookup p n slot z i = some (announced u i) ↔
      Provided p (parent z) slot u.tasks ∧
      (2*(j+1) ≤ i → Sent (child z) p.width u.path (i-2*(j+1))) := by
  rw [lookup,announced,pair_eq,loaded,decode_branch]

end
end FormalProof4FHE.HasteBoots.HayateMultiplicity
