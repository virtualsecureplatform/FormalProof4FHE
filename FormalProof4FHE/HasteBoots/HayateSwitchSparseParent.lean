module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseCalls

@[expose] public section
/-! Execute the parent write and byte copies. The positions buffer
retains its full length until the end of the level. -/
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


structure Row where
  root : Digest
  level : ℕ
  more : ℕ
  trace : List Input
  n : ℕ
  hashes : List Digest

structure Walk where
  row : Row
  get : ℕ → V
  aux : List Digest
  us : List Input
  i : ℕ

def Walk.frame (w : Walk) (pc : ℕ) (extra : Live Data := []) : Frame :=
  ⟨pc,extra ++ [(2,.custom (.hash w.row.root)),(39,.vector w.row.n w.get),
    (41,.custom (.hashes w.row.hashes)),(48,.custom (.hashes w.aux)),(52,.custom (.buffers w.us)),
    (58,.custom (.range (w.row.level+1) w.row.more)),(63,.word w.row.level),(66,.word w.i)],
    w.row.trace⟩

def Walk.write (w : Walk) (p : ℕ) : Walk :=
  {w with get := fun j => if j = w.us.length then .word p else w.get j}

def Walk.add (w : Walk) (g : Group) : Walk :=
  {w.write g.1 with us := w.us ++ [node w.row.level g.1 g.2]}

def parent (w : Walk) (idx : ℕ) (pair : Pair) :=
  w.frame 105 [(79,.custom (.hash pair.1)),(80,.custom (.hash pair.2)),(118,.word idx)]

def indexed (w : Walk) (p : ℕ) (pair : Pair) :=
  w.frame 107 [(79,.custom (.hash pair.1)),(80,.custom (.hash pair.2)),(117,.word p),
    (120,.word p),(121,.subptr 39 [w.us.length])]

def marked (w : Walk) (p : ℕ) (pair : Pair) :=
  (w.write p).frame 108 [(79,.custom (.hash pair.1)),(80,.custom (.hash pair.2)),(117,.word p),
    (125,.vector 134 (fun _ => .word 0)),(126,.word 0)]

theorem index_parent (fn : Hashing) (w : Walk) (i : ℕ) (p : Pair)
    (bound : w.us.length < w.row.n) :
    Path fn (parent w i p) 2 (indexed w (i/2) p) := by
  intro b
  let m := (parent w i p).before (vm fn) Code.sparse b 1
  change (indexed w (i/2) p).has (Code.resume 121 107
    (if w.us.length < w.row.n then some (.subptr 39 [w.us.length],m) else none))
  rw [ite_eq_left bound]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write_parent (fn : Hashing) (w : Walk) (i : ℕ) (p : Pair)
    (bound : w.us.length < w.row.n) :
    Path fn (indexed w i p) 1 (marked w i p) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change (if w.us.length < w.row.n then Cell.vector w.row.n (w.write i).get
    else .vector w.row.n w.get) = _
  rw [ite_eq_left bound]
  rfl

theorem copy_parent (fn : Hashing) (w : Walk) (i : ℕ) (p : Pair) (fit : i < 2^32) :
    Path fn (marked w i p) 12 ((w.add (i,p)).frame 59) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
  change Cell.custom (Data.buffers (w.us ++ [parentBytes w.row.level i p.1 p.2])) = _
  rw [parent_bytes _ _ _ _ fit]
  rfl

theorem emit_parent (fn : Hashing) (w : Walk) (i : ℕ) (p : Pair)
    (bound : w.us.length < w.row.n) (fit : i < 2^32) :
    Path fn (parent w i p) 15 ((w.add (i/2,p)).frame 59) := by
  exact ((index_parent fn w i p bound).trans (write_parent fn w (i/2) p bound)).trans
    (copy_parent fn w (i/2) p (by omega))

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
