module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseParent

@[expose] public section
/-! Read one live position and its digest, retaining the unconsumed
suffix and advancing the cursor exactly once. The right-neighbor test
is a bounded optional lookup. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw Pair Entry Group node single group)
open TranscriptFrame (littleEndian)
open Wire

namespace Merkle
variable {n d width : ℕ}


def Walk.inc (w : Walk) : Walk := {w with i := w.i + 1}

def Walk.holding (w : Walk) (pc : ℕ) (x : Entry) :=
  w.frame pc [(71,.word x.1),(75,.custom (.hash x.2))]

def Walk.peek (w : Walk) :=
  optionNum (if w.i < w.row.n then .present (w.get w.i) else .absent)

theorem test_more (fn : Hashing) (w : Walk) :
    Path fn (w.frame 59) 2 (w.frame (if decide (w.i < w.row.n) then 65 else 66)) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem get_position (fn : Hashing) (w : Walk) (i : ℕ)
    (inRange : w.i < w.row.n) (read : w.get w.i = .word i) :
    Path fn (w.frame 65) 1 (w.frame 70 [(72,.word i)]) := by
  intro b
  let m := (w.frame 65).before (vm fn) Code.sparse b 0
  change (w.frame 70 [(72,.word i)]).has (Code.resume 72 70
    (if w.i < w.row.n then some (w.get w.i,m) else none))
  rw [ite_eq_left inRange,read]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem get_hash (fn : Hashing) (w : Walk) (x : Entry)
    (read : w.row.hashes[w.i]? = some x.2) :
    Path fn (w.frame 70 [(72,.word x.1)]) 1
      (w.frame 74 [(71,.word x.1),(76,.custom (.hash x.2))]) := by
  intro b
  let m := (w.frame 70 [(72,.word x.1)]).before (vm fn) Code.sparse b 0
  change Code.Entry.has _ (Code.resume 76 74
    (w.row.hashes[w.i]?.map fun d => (.custom (Data.hash d),m)))
  rw [read]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem next_index (fn : Hashing) (w : Walk) (x : Entry)
    (bound : w.i + 1 < 2^64) :
    Path fn (w.frame 74 [(71,.word x.1),(76,.custom (.hash x.2))]) 2
      (w.inc.holding (if decide (x.1 % 2 = 0) then 82 else 83) x) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  exact congrArg Cell.word (Nat.mod_eq_of_lt bound)

theorem read_index (fn : Hashing) (w : Walk) (x : Entry)
    (inRange : w.i < w.row.n) (size : w.row.n < 2^64)
    (pos : w.get w.i = .word x.1) (hash : w.row.hashes[w.i]? = some x.2) :
    Path fn (w.frame 59) 6
      (w.inc.holding (if decide (x.1 % 2 = 0) then 82 else 83) x) := by
  have test := test_more fn w
  simp only [decide_eq_true inRange,↓reduceIte] at test
  exact ((test.trans (get_position fn w x.1 inRange pos)).trans (get_hash fn w x hash)).trans
    (next_index fn w x (by omega))

theorem test_sibling (fn : Hashing) (w : Walk) (x : Entry) (bound : x.1 < 2^32) :
    Path fn (w.holding 82 x) 4
      (w.holding (if decide (w.peek = some (x.1 + 1)) then 94 else 95) x) := by
  intro b
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change (if decide (w.peek = some ((x.1 + 1) % 2^64)) then 94 else 95) = _
  rw [Nat.mod_eq_of_lt (show x.1 + 1 < 2^64 by omega)]
  rfl

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
