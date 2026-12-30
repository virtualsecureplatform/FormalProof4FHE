module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedMask

@[expose] public section
/-! The two pointer additions and two eight-row gathers in one
iteration. Each bound is proved for the original operand slice, even
when the two lengths differ. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

open Wire (Sextic value)
namespace Tile
open Source.Code (Entry Path Total)

namespace Task
variable (t : Task) (last i : ℕ) (x : Sextic) (s : Buffer)

def selected : Entry Reg Unit := {t.inner last i x s with pc := 32}
def pointer (n : ℕ) (a : Rows) (j : ℕ) : V := .iter n (fun k => row (a k)) j

def firstPtr : Entry Reg Unit :=
  ⟨43,(34,pointer t.n t.a i)::(t.inner last i x s).live,()⟩

def firstLoad : Entry Reg Unit :=
  ⟨48,(33,array (columns t.a i))::(t.inner last i x s).live,()⟩

def secondPtr : Entry Reg Unit :=
  ⟨60,(39,pointer t.m t.b i)::(t.firstLoad last i x s).live,()⟩

def secondLoad : Entry Reg Unit :=
  ⟨66,(38,array (columns t.b i))::(t.firstLoad last i x s).live,()⟩

theorem select (lt : i < last) :
    Path vm body (t.inner last i x s) 1 (t.selected last i x s) := by
  intro b
  let m := (t.inner last i x s).before vm body b 0
  change Entry.has _ (.atBlock (if decide (i < last) then 32 else 33) m)
  rw [decide_eq_true lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem advanceA (le : i ≤ t.n) :
    Path vm body (t.selected last i x s) 2 (t.firstPtr last i x s) := by
  intro b
  let m := (t.selected last i x s).before vm body b 1
  change Entry.has _ (Code.resume 34 43 (if i ≤ t.n then some (pointer t.n t.a i,m) else none))
  rw [ite_eq_left le]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem gatherA (le : i+8 ≤ t.n) :
    Path vm body (t.firstPtr last i x s) 1 (t.firstLoad last i x s) := by
  intro b
  let m := (t.firstPtr last i x s).before vm body b 0
  change Entry.has _ (Code.resume 33 48 (if i+8 ≤ t.n then
    (fast.load (readRows (fun k => row (t.a k))) i).map (fun a => (array a,m)) else none))
  rw [ite_eq_left le,read_rows]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem advanceB (le : i ≤ t.m) :
    Path vm body (t.firstLoad last i x s) 2 (t.secondPtr last i x s) := by
  intro b
  let m := (t.firstLoad last i x s).before vm body b 1
  change Entry.has _ (Code.resume 39 60 (if i ≤ t.m then some (pointer t.m t.b i,m) else none))
  rw [ite_eq_left le]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem gatherB (le : i+8 ≤ t.m) :
    Path vm body (t.secondPtr last i x s) 1 (t.secondLoad last i x s) := by
  intro b
  let m := (t.secondPtr last i x s).before vm body b 0
  change Entry.has _ (Code.resume 38 66 (if i+8 ≤ t.m then
    (fast.load (readRows (fun k => row (t.b k))) i).map (fun a => (array a,m)) else none))
  rw [ite_eq_left le,read_rows]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] applyStep combine

theorem update (fit : i+8 ≤ 2^63) :
    Path vm body (t.secondLoad last i x s) 2
      (t.inner last (i+8) x (combine s (columns t.a i) (columns t.b i))) := by
  intro b
  let e := t.secondLoad last i x s
  let m := e.before vm body b 0
  have call : vm.run body (e.start b) 1 = Code.resume 43 72
      ((applyStep fast (pack s) (array (columns t.a i)) (array (columns t.b i))).map
        (fun v => (.empty,m.write 28 v))) := by rfl
  rw [apply_step] at call
  rw [show 2 = 1+1 from rfl,Machine.run_add,call]
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change Cell.word ((i+8)%2^64) = Cell.word (i+8)
  rw [Nat.mod_eq_of_lt (by omega)]

attribute [local irreducible] Machine.run

theorem step (le : i+8 ≤ last) (bound : last ≤ t.limit) (fit : t.limit ≤ 2^63) :
    Path vm body (t.inner last i x s) 9
      (t.inner last (i+8) x (combine s (columns t.a i) (columns t.b i))) := by
  have ha := le.trans (bound.trans (min_le_left t.n t.m))
  have hb := le.trans (bound.trans (min_le_right t.n t.m))
  exact (((((t.select last i x s (by omega)).trans
    (t.advanceA last i x s (by omega))).trans (t.gatherA last i x s ha)).trans
    (t.advanceB last i x s (by omega))).trans (t.gatherB last i x s hb)).trans
    (t.update last i x s (by omega))

end Task

end Tile

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
