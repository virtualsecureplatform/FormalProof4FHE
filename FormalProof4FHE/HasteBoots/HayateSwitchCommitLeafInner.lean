module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitLeafLookup
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitLeafHeader

@[expose] public section
/-! The exact inner loop, including the exhausted branch. Each seven
steps append one canonical u64 and advance the iterator. No row is
read on exit, even for an empty matrix. -/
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

namespace Work
variable (x : Work) (h : HashFn) (g : Store) {j r : ℕ}

theorem extend (hj : j < 8) (hr : r < x.w) :
    Path (vm h) p (x.valued g j r (x.c (x.index j) ⟨r,hr⟩)) 3
      (x.reading j (r+1) g) := by
  intro b
  let u := x.c (x.index j) ⟨r,hr⟩
  let m := (x.valued g j r u).before (vm h) p b 1
  have cont : (vm h).run p ((x.valued g j r u).start b) 2 =
      Code.resume 55 49 ((edit (.vector 8 (put g j (x.prefixBytes j r))) j (some (raw u))).map
        fun v => (.empty,m.write buf v)) := rfl
  rw [append _ hj,← x.snoc j r hr] at cont
  rw [show 3 = 2+1 from rfl,Machine.run_add,cont]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem read (hj : j < 8) (hr : r < x.w) :
    Path (vm h) p (x.reading j r g) 7 (x.reading j (r+1) g) :=
  (((x.select h g j hr).trans (x.fetch h g hj hr)).trans (x.value h g hj hr)).trans
    (x.extend h g hj hr)

theorem rows_read (hj : j < 8) (hr : r ≤ x.w) :
    Path (vm h) p (x.reading j 0 g) (r*7) (x.reading j r g) := by
  induction r with
  | zero =>
    intro b
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ r ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans (x.read h g hj hr)

theorem back (j : ℕ) :
    Path (vm h) p (x.reading j x.w g) 3 (x.loop (j+1) (put g j (x.message j))) := by
  intro b
  let m := (x.reading j x.w g).before (vm h) p b 0
  have first : (vm h).run p ((x.reading j x.w g).start b) 1 = Code.resume 50 39
      (some ((step x.w x.rows x.w).1,m.write 49 (step x.w x.rows x.w).2)) := rfl
  rw [step,ite_eq_right (Nat.lt_irrefl _)] at first
  rw [show 3 = 1+2 from rfl,Machine.run_add,first,← x.full]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem column (hj : j < 8) :
    Path (vm h) p (x.loop j g) (14+x.w*7) (x.loop (j+1) (put g j (x.message j))) := by
  rw [show 14+x.w*7 = 11+x.w*7+3 by omega]
  exact ((x.opened h g hj).trans (x.rows_read h g hj le_rfl)).trans (x.back h g j)

end Work

end Leaf

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
