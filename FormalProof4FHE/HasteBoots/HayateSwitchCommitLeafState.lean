module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitLeafVM

@[expose] public section
/-! The inner loop invariant records exactly the encoded prefix of the
selected column. The outer loop advances across the eight columns in
one group. Buffer contents on entry to the group are unrestricted. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

namespace Leaf
open NativeFieldRepresentation
open WhirMultiProof (Raw raw)
open TranscriptFrame (littleEndian)

structure Work where
  w : ℕ
  n : ℕ
  c : ℕ → Column w
  group : ℕ
  old : Store
  room : group*8+8 ≤ n
  fits : n < 2^64
  canon : ∀ i, i < n → ∀ r, goldCanonical (c i r) = (c i r).val

namespace Work

def rows (x : Work) := Rows.matrix x.n x.c
def lanes (x : Work) : V := .vector x.w x.rows
def index (x : Work) (j : ℕ) := x.group*8+j
def header (x : Work) (j : ℕ) :=
  NativeTranscript.utf8 "PRS-col1" ++ littleEndian 8 (x.index j) ++ littleEndian 8 x.w

def prefixBytes (x : Work) (j r : ℕ) := x.header j ++
  ((List.ofFn (x.c (x.index j))).take r).flatMap raw

def message (x : Work) (j : ℕ) := leaf (x.index j) (x.c (x.index j))

theorem bound (x : Work) {j : ℕ} (h : j < 8) : x.index j < x.n := by
  unfold index
  have := x.room
  omega

theorem empty (x : Work) (j : ℕ) : x.prefixBytes j 0 = x.header j := by
  simp [prefixBytes]

theorem snoc (x : Work) (j r : ℕ) (hr : r < x.w) :
    x.prefixBytes j (r+1) = x.prefixBytes j r ++ raw (x.c (x.index j) ⟨r,hr⟩) := by
  rw [prefixBytes,List.take_succ_eq_append_getElem (by simpa using hr),prefixBytes]
  simp [List.append_assoc]

theorem full (x : Work) (j : ℕ) : x.prefixBytes j x.w = x.message j := by
  rw [prefixBytes,List.take_of_length_le (by simp)]
  rfl

def live (x : Work) (j : ℕ) (g : Store) : Live Data :=
  [(1,single x.lanes),(3,.ptr buf),(5,.word x.group),(6,.ptr dst),(12,cursor j),
    (dst,.vector 8 x.old),(buf,.vector 8 g)]

def loop (x : Work) (j : ℕ) (g : Store) : Frame := ⟨7,x.live j g,()⟩

def reading (x : Work) (j r : ℕ) (g : Store) : Frame :=
  ⟨37,[(18,slot j),(19,.word (x.index j)),(49,.iter x.w x.rows r)] ++
    x.live (j+1) (put g j (x.prefixBytes j r)),()⟩

theorem start (x : Work) (h : HashFn) (g : Store) :
    (x.loop 0 g).has (Code.invoke (vm h) p 4
      (arguments x.lanes x.group (.vector 8 x.old) (.vector 8 g)) ()) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Work

end Leaf

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
