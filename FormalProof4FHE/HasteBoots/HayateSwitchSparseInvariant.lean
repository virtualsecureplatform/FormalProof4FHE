module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseSibling

@[expose] public section
/-! The write cursor never runs ahead of the read cursor. Earlier
parent positions are preserved, and each unread position still matches
the digest in the old level. No invariant is needed in the gap. -/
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


structure LiveRow (w : Walk) (gs : List Group) (xs : List Entry) : Prop where
  fits : w.row.n < 2^64
  size : w.i + xs.length = w.row.n
  gap : gs.length ≤ w.i
  buffers : w.us = Backend.inputs w.row.level gs
  done : ∀ j (h : j < gs.length), w.get j = .word gs[j].1
  small : ∀ g ∈ gs, g.1 < 2^32
  unread : ∀ j (h : j < xs.length),
    w.get (w.i+j) = .word xs[j].1 ∧ w.row.hashes[w.i+j]? = some xs[j].2 ∧ xs[j].1 < 2^32

variable {w : Walk} {gs : List Group} {x : Entry} {xs : List Entry}

namespace LiveRow

theorem count (h : LiveRow w gs xs) : w.us.length = gs.length := by
  rw [h.buffers,Backend.inputs,List.length_map]

theorem head (h : LiveRow w gs (x::xs)) :
    w.i < w.row.n ∧ w.get w.i = .word x.1 ∧ w.row.hashes[w.i]? = some x.2 ∧ x.1 < 2^32 := by
  refine ⟨?_,h.unread 0 (by simp)⟩
  have len := h.size
  rw [List.length_cons] at len
  omega

theorem read (h : LiveRow w gs (x::xs)) (fn : Hashing) :
    Path fn (w.frame 59) 6
      (w.inc.holding (if decide (x.1 % 2 = 0) then 82 else 83) x) :=
  read_index fn w x h.head.1 h.fits h.head.2.1 h.head.2.2.1

theorem skip (h : LiveRow w gs (x::xs)) : LiveRow w.inc gs xs := by
  refine ⟨h.fits,?_,Nat.le_succ_of_le h.gap,h.buffers,h.done,h.small,?_⟩
  · simpa [Walk.inc,add_assoc,add_comm,add_left_comm] using h.size
  intro j hj
  have pair := h.unread (j+1) (by simpa)
  simpa [Walk.inc,add_assoc,add_comm,add_left_comm] using pair

theorem withAux (h : LiveRow w gs xs) (ss : List Digest) : LiveRow (w.withAux ss) gs xs :=
  ⟨h.fits,h.size,h.gap,h.buffers,h.done,h.small,h.unread⟩

theorem peek (h : LiveRow w gs xs) : w.peek = xs.head?.map Prod.fst := by
  cases xs with
  | nil =>
    have eq : w.i = w.row.n := h.size
    simp [Walk.peek,eq,optionNum,Cell.absent]
  | cons y ys =>
    rw [Walk.peek,ite_eq_left h.head.1,h.head.2.1]
    rfl

theorem add (h : LiveRow w gs xs) (room : gs.length < w.i) (g : Group) (fit : g.1 < 2^32) :
    LiveRow (w.add g) (gs ++ [g]) xs := by
  refine ⟨h.fits,h.size,?_,?_,?_,?_,?_⟩
  · simpa [Walk.add,Walk.write] using room
  · simp [Walk.add,Walk.write,h.buffers,Backend.inputs]
  · intro j lt
    by_cases early : j < gs.length
    · rw [List.getElem_append_left early]
      change (if j = w.us.length then Cell.word g.1 else w.get j) = _
      rw [h.count,ite_eq_right (ne_of_lt early),h.done j early]
    · have eq : j = gs.length := by simp at lt; omega
      subst j
      simp [Walk.add,Walk.write,h.count]
  · intro z hz
    rcases List.mem_append.mp hz with prev|last
    · exact h.small z prev
    rw [List.mem_singleton.mp last]
    exact fit
  · intro j lt
    have diff : w.i + j ≠ w.us.length := by rw [h.count]; omega
    simpa only [Walk.add,Walk.write,ite_eq_right diff] using h.unread j lt

theorem one (h : LiveRow w gs (x::xs)) (s : Digest) (ss : List Digest) :
    LiveRow ((w.inc.withAux ss).add (single x s)) (gs ++ [single x s]) xs :=
  (h.skip.withAux ss).add (Nat.lt_succ_of_le h.gap) _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) h.head.2.2.2)

theorem two {y : Entry} (h : LiveRow w gs (x::y::xs)) :
    LiveRow (w.inc.inc.add (x.1/2,x.2,y.2)) (gs ++ [(x.1/2,x.2,y.2)]) xs :=
  h.skip.skip.add (Nat.lt_succ_of_le h.skip.gap) _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) h.head.2.2.2)

end LiveRow

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
