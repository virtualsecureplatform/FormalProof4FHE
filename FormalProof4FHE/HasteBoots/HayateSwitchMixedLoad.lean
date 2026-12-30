module
public import FormalProof4FHE.HasteBoots.HayateSwitchMixedColumns

@[expose] public section
/-! Load one group of eight contiguous scalars and the six
deinterleaved registers of weights. The vector loop starts at zero
and advances by group, so both accesses are bounded by the minimum
length. -/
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
open Tile (Rows row rows iter)

namespace Mixed
open Source.Code (Entry Path Total)

namespace Task
variable (t : Task) (i : ℕ) (s : Limbs)

def xs (k : ℕ) : V := .iter t.m (fun j => single (t.x j)) k

def fetched : Entry Reg Unit :=
  ⟨30,(34,.word (i*8))::(39,t.xs 0)::(t.loop (i+1) s).live,()⟩

def moved : Entry Reg Unit :=
  ⟨34,(34,.word (i*8))::(38,t.xs (i*8))::(t.loop (i+1) s).live,()⟩

def loaded : Entry Reg Unit :=
  ⟨37,(34,.word (i*8))::(36,.custom (block t.x (i*8)))::(t.loop (i+1) s).live,()⟩

def pointed : Entry Reg Unit :=
  ⟨45,(43,Tile.Task.pointer t.n t.a (i*8))::(36,.custom (block t.x (i*8)))::
    (t.loop (i+1) s).live,()⟩

theorem get_group (lt : i < t.groups) (fit : t.limit < 2^34) :
    Path vm body (t.loop i s) 3 (t.fetched i s) := by
  intro bank
  let e := t.loop i s
  let m := e.before vm body bank 0
  have h : vm.run body (e.start bank) 1 = Code.resume 29 23
      (if i < t.groups then some (.present (.word i),m.write 28 (iter (i+1) t.groups))
        else some (.absent,m)) := by rfl
  rw [ite_eq_left lt] at h
  rw [show 3 = 1+2 from rfl,Machine.run_add,h]
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change Cell.word ((i*8)%2^64) = Cell.word (i*8)
  unfold groups at lt
  rw [Nat.mod_eq_of_lt (by omega)]

theorem move_x (le : i*8 ≤ t.m) :
    Path vm body (t.fetched i s) 1 (t.moved i s) := by
  intro bank
  let m := (t.fetched i s).before vm body bank 0
  change Entry.has _ (Code.resume 38 34 (if i*8 ≤ t.m then some (t.xs (i*8),m) else none))
  rw [ite_eq_left le]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem load_x (le : i*8+8 ≤ t.m) :
    Path vm body (t.moved i s) 1 (t.loaded i s) := by
  intro bank
  let m := (t.moved i s).before vm body bank 0
  change Entry.has _ (Code.resume 36 37
    (if i*8+8 ≤ t.m then some (.custom (block t.x (i*8)),m) else none))
  rw [ite_eq_left le]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem move_w (le : i*8 ≤ t.n) :
    Path vm body (t.loaded i s) 2 (t.pointed i s) := by
  intro bank
  let m := (t.loaded i s).before vm body bank 1
  change Entry.has _ (Code.resume 43 45
    (if i*8 ≤ t.n then some (Tile.Task.pointer t.n t.a (i*8),m) else none))
  rw [ite_eq_left le]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem load_w (le : i*8+8 ≤ t.n) :
    Path vm body (t.pointed i s) 3
      (t.col (i+1) s (columns t.a (i*8)) (block t.x (i*8)) 0) := by
  intro bank
  let e := t.pointed i s
  let m := e.before vm body bank 0
  have h : vm.run body (e.start bank) 1 = Code.resume 42 49 (if i*8+8 ≤ t.n then
    (Tile.fast.load (Tile.readRows (fun k => row (t.a k))) (i*8)).map (fun a => (array a,m))
    else none) := rfl
  rw [ite_eq_left le,Tile.read_rows] at h
  rw [show 3 = 1+2 from rfl,Machine.run_add,h,col,partial_zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] Machine.run

theorem group (lt : i < t.groups) (fit : t.limit < 2^34) :
    Path vm body (t.loop i s) 61
      (t.loop (i+1) (advance s (columns t.a (i*8)) (block t.x (i*8)))) := by
  obtain ⟨wa,xb⟩ := t.window lt
  exact (((((t.get_group i s lt fit).trans (t.move_x i s (by omega))).trans
    (t.load_x i s xb)).trans (t.move_w i s (by omega))).trans (t.load_w i s wa)).trans
    (t.six _ _ _ _)

end Task

end Mixed

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
