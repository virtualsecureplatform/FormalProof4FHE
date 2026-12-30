module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitLeafState

@[expose] public section
/-! Advancing the row iterator yields the next complete vector. Its
column index is below the row length. Goldilocks::value executes on
the selected symbol before conversion to little-endian bytes. -/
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

def inner (j r : ℕ) : Live Data :=
  [(18,slot j),(19,.word (x.index j)),(49,.iter x.w x.rows (r+1))] ++
    x.live (j+1) (put g j (x.prefixBytes j r))

def selected (j r : ℕ) (lane : V) : Frame := ⟨41,(50,.present lane) :: x.inner g j r,()⟩
def fetched (j r : ℕ) (u : Raw) : Frame :=
  ⟨43,[(56,slot j),(63,Rows.word u)] ++ x.inner g j r,()⟩

def valued (j r : ℕ) (u : Raw) : Frame :=
  ⟨45,[(56,slot j),(61,.word u.val)] ++ x.inner g j r,()⟩

theorem select (j : ℕ) (hr : r < x.w) :
    Path (vm h) p (x.reading j r g) 2 (x.selected g j r (x.rows r)) := by
  intro b
  let m := (x.reading j r g).before (vm h) p b 0
  have first : (vm h).run p ((x.reading j r g).start b) 1 = Code.resume 50 39
      (some ((step x.w x.rows r).1,m.write 49 (step x.w x.rows r).2)) := rfl
  rw [step,ite_eq_left hr] at first
  rw [show 2 = 1+1 from rfl,Machine.run_add,first]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem fetch (hj : j < 8) (hr : r < x.w) :
    Path (vm h) p (x.selected g j r (x.rows r)) 1
      (x.fetched g j r (x.c (x.index j) ⟨r,hr⟩)) := by
  intro b
  let f := fun i => Rows.word (x.c i ⟨r,hr⟩)
  have eq : x.rows r = array x.n f := Rows.matrix_eq _ x.c hr
  rw [eq]
  let m := (x.selected g j r (array x.n f)).before (vm h) p b 0
  change (x.fetched g j r _).has (Code.resume 63 43
    ((atIndex x.n (crop x.n f) (x.index j)).map (·,m)))
  rw [atIndex,ite_eq_left (x.bound hj),crop_eq f (x.bound hj)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem value (hj : j < 8) (hr : r < x.w) :
    Path (vm h) p (x.fetched g j r (x.c (x.index j) ⟨r,hr⟩)) 1
      (x.valued g j r (x.c (x.index j) ⟨r,hr⟩)) := by
  intro b
  let u := x.c (x.index j) ⟨r,hr⟩
  let m := (x.fetched g j r u).before (vm h) p b 0
  change (x.valued g j r u).has (Code.resume 61 45 ((scalar (Rows.word u)).map (·,m)))
  rw [scalar_eq,x.canon _ (x.bound hj)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Work

end Leaf

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
