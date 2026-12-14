module
public import FormalProof4FHE.HasteBoots.WhirMultiplicity
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLookupTop
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirMultiProof (Quartic array array_len extValue)
open WhirGateWire (Four four four_size scalar scalar_size ordinal chunk chunk_array readScalar read_scalar)
open WhirMultiplicity (Slot)
open WhirStageWeights (usable)
noncomputable section

def tag := utf8 "LogUp-GKR hvzk top evals v1"

structure Top (n : ℕ) where
  evals : Fin n → Four
  sums : Fin n → Quartic
  dens : Fin n → Quartic
  invs : Fin n → Quartic

variable {n : ℕ}
def header (t : Top n) := ordinal n ++ array four t.evals ++ ordinal n
def tail (t : Top n) := ordinal n ++ array scalar t.dens ++ ordinal n ++ array scalar t.invs

def frame (t : Top n) := TranscriptFrame.encode
  ⟨1,tag,header t ++ (array scalar t.sums ++ tail t)⟩

def offset (n : ℕ) := 17 + tag.length + ((ordinal n).length + n*132 + (ordinal n).length)

def read (n : ℕ) (xs : Input) : Fin n → K :=
  let sums := (xs.drop (offset n)).take (n*33)
  fun j => extValue (readScalar (chunk 33 j.val sums))

theorem slice (head body rest : Input) (i k : ℕ) (h : head.length = i) (l : body.length = k) :
    ((head ++ (body ++ rest)).drop i).take k = body := by
  rw [← h,← l,List.drop_left,List.take_left]

theorem extracted (t : Top n) (rest : Input) :
    read n (frame t ++ rest) = fun j => extValue (t.sums j) := by
  have h : ((frame t ++ rest).drop (offset n)).take (n*33) = array scalar t.sums := by
    let msg := header t ++ (array scalar t.sums ++ tail t)
    let head : Input := ⟨1,by decide⟩ :: (TranscriptFrame.sized tag ++
      TranscriptFrame.littleEndian 8 msg.length ++ header t)
    have eq : frame t ++ rest = head ++ (array scalar t.sums ++ (tail t ++ rest)) := by
      simp only [head,frame,msg,TranscriptFrame.encode,TranscriptFrame.sized,List.cons_append,List.append_assoc]
      rfl
    rw [eq]
    refine slice _ _ _ _ _ ?_ (array_len scalar scalar_size _)
    simp only [head,TranscriptFrame.sized,List.length_cons,List.length_append,
      TranscriptFrame.littleEndian_length,header,array_len four four_size,offset]
    omega
  funext j
  simp only [read,h,chunk_array scalar scalar_size,read_scalar]

def masks (layers : ℕ) := (∑ k ∈ Finset.range layers, (1 + 3*(k+1))) * 4
def first (off len layers : ℕ) := off + len + 4 + masks layers
def sumOffset (off len layers i : ℕ) := first off len layers + 28*i + 16

/-- Each request repetition registers four evaluations, the sum, the
denominator and its inverse, with four base elements per slot. -/
def allocate (start : ℕ) : ℕ → ℕ
  | 0 => start
  | k+1 => allocate start k + 4 + 4 + 4 + 4 + 4 + 4 + 4

theorem cursor (start i : ℕ) : allocate start i = start + 28*i := by
  induction i with
  | zero => simp [allocate]
  | succ i ih => rw [allocate,ih]; omega

theorem location (off len layers i : ℕ) :
    allocate (first off len layers) i + 4 + 4 + 4 + 4 = sumOffset off len layers i := by
  rw [cursor,sumOffset]

structure Layout where
  off : ℕ
  len : ℕ
  layers : ℕ
  count : ℕ
  slots : ℕ
  assignment : Fin slots → Fin count
  fits : first off len layers + 28*slots ≤ usable

variable (l : Layout)
def slots (sums : Fin l.slots → K) (i : Fin l.slots) : Slot l.count :=
  ⟨l.assignment i,sumOffset l.off l.len l.layers i.val,sums i⟩

theorem capacity : l.off + l.len + 4 ≤ usable := by
  have h := l.fits
  unfold first at h
  omega

theorem safe (sums : Fin l.slots → K) (i : Fin l.slots) :
    (slots l sums i).offset + 4 ≤ usable := by
  have h := l.fits
  simp only [slots,sumOffset]
  omega
end
end FormalProof4FHE.HasteBoots.WhirLookupTop
