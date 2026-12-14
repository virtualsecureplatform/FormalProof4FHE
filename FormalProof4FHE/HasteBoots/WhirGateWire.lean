module
public import FormalProof4FHE.HasteBoots.WhirGateReplay
public import FormalProof4FHE.HasteBoots.NativeUsizeMessage

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGateWire
open WhirGoldFour (K)
open WhirMultiProof (Raw Quartic raw raw_len array array_len extValue)
open WhirGateSteps (Msg)
open InputIndexedOracle NativeTranscript TranscriptFrame
noncomputable section

abbrev Four := Fin 4 → Quartic
def values (p : Four) : Msg := fun j => extValue (p j)

def yTag := utf8 "AuxZkBatch y_lin_gate v1"
def polyTag := utf8 "AuxZkBatch gate sc poly v1"
def endTag := utf8 "AuxZkBatch gate terminal v1"

/-- Standard bincode encodes the quartic sequence length in one byte.
Goldilocks serializes the underlying word as an array of eight bytes. -/
def scalar (x : Quartic) : Input := NativeUsizeMessage.encode 4 ++ array raw x
def four (p : Four) := array scalar p
def ordinal (i : ℕ) := NativeUsizeMessage.encode ⟨i % 2^64,Nat.mod_lt _ (by decide)⟩

def yFrame (y : Quartic) := encode ⟨1,yTag,scalar y⟩
def polyFrame (i : ℕ) (p : Four) := encode ⟨1,polyTag,ordinal i ++ four p⟩
def endFrame (p : Four) := encode ⟨1,endTag,four p⟩

def ySize := 17 + yTag.length + 33
def polySize := 17 + polyTag.length + 133
def endSize := 17 + endTag.length + 132

theorem scalar_size (y : Quartic) : (scalar y).length = 33 := by
  rw [scalar,List.length_append,array_len raw raw_len]
  rfl

theorem four_size (p : Four) : (four p).length = 132 := array_len scalar scalar_size p

theorem ordinal_small (i : ℕ) (lt : i < 12) : ordinal i = [⟨i,by omega⟩] := by
  unfold ordinal NativeUsizeMessage.encode
  simp only [Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  rw [dite_eq_left (by omega)]

theorem sizes (i : ℕ) (lt : i < 12) (y : Quartic) (p : Four) :
    (yFrame y).length = ySize ∧ (polyFrame i p).length = polySize ∧
    (endFrame p).length = endSize := by
  simp only [yFrame,polyFrame,endFrame,encode_length,scalar_size,
    List.length_append,ordinal_small i lt,List.length_singleton,four_size]
  exact ⟨rfl,rfl,rfl⟩

def chunk (w j : ℕ) (xs : Input) := (xs.drop (j*w)).take w

theorem chunk_array {A : Type} {w n : ℕ} (f : A → Input) (len : ∀ x, (f x).length = w)
    (xs : Fin n → A) (j : Fin n) : chunk w j.val (array f xs) = f (xs j) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [array,List.ofFn_succ,List.flatMap_cons]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [chunk,Fin.val_zero,zero_mul,List.drop_zero]
      exact (len (xs 0)) ▸ List.take_left
    · have off : (i.val+1)*w = (f (xs 0)).length + i.val*w := by rw [len,Nat.succ_mul,add_comm]
      rw [chunk,Fin.val_succ,off,← List.drop_drop,List.drop_left]
      exact ih (Fin.tail xs) i

/-- Only used on complete transcript prefixes ending in a four-element payload. -/
def readRaw (xs : Input) : Raw := ⟨fromLittleEndian xs % 2^64,Nat.mod_lt _ (by decide)⟩
def readScalar (xs : Input) : Quartic := fun j => readRaw (chunk 8 j.val (xs.drop 1))
def readFour (xs : Input) : Four := fun j => readScalar (chunk 33 j.val xs)
def tailBytes (n : ℕ) (xs : Input) := xs.drop (xs.length-n)
def message (xs : Input) : Msg := values (readFour (tailBytes 132 xs))

theorem read_raw (x : Raw) : readRaw (raw x) = x := by
  apply Fin.ext
  simp only [readRaw,raw,fromLittleEndian_littleEndian 8 x.val x.isLt,Nat.mod_eq_of_lt x.isLt]

theorem read_scalar (x : Quartic) : readScalar (scalar x) = x := by
  funext j
  change readRaw (chunk 8 j.val (array raw x)) = x j
  rw [chunk_array raw raw_len,read_raw]

theorem read_four (p : Four) : readFour (four p) = p := by
  funext j
  rw [readFour,four,chunk_array scalar scalar_size,read_scalar]

theorem payload (pre label extra bytes : Input) :
    tailBytes bytes.length (pre ++ encode ⟨1,label,extra ++ bytes⟩) = bytes := by
  have last (a : Input) : tailBytes bytes.length (a ++ bytes) = bytes := by
    rw [tailBytes,List.length_append,Nat.add_sub_cancel,List.drop_left]
  unfold encode sized
  rw [← List.append_assoc,← List.append_assoc,← List.cons_append,← List.append_assoc]
  exact last _

theorem read_poly (pre : Input) (i : ℕ) (p : Four) :
    message (pre ++ polyFrame i p) = values p := by
  have h := payload pre polyTag (ordinal i) (four p)
  rw [four_size] at h
  rw [message,polyFrame,h,read_four]

theorem read_end (pre : Input) (p : Four) :
    message (pre ++ endFrame p) = values p := by
  have h := payload pre endTag [] (four p)
  rw [four_size,List.nil_append] at h
  rw [message,endFrame,h,read_four]

theorem read_y (pre : Input) (y : Quartic) :
    readScalar (tailBytes 33 (pre ++ yFrame y)) = y := by
  have h := payload pre yTag [] (scalar y)
  rw [scalar_size,List.nil_append] at h
  rw [yFrame,h,read_scalar]

end
end FormalProof4FHE.HasteBoots.WhirGateWire
