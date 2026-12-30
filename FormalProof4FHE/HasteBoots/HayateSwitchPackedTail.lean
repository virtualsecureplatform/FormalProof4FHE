module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedJoins

@[expose] public section
/-! The scalar branch indexes both slices at [main_n,n) and calls
the extracted scalar dot product. Its output fills exactly the
missing suffix of the mathematical sum. -/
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
variable (t : Task) (x : Sextic)

def rest (pc : ℕ) : Entry Reg Unit :=
  ⟨pc,[(1,rows t.n t.a),(2,rows t.m t.b),(3,.word t.limit),(17,.word t.main),(15,row x)],()⟩

def size := t.limit - t.main
def cutA := rows t.size (portion t.a t.main)
def cutB := rows t.size (portion t.b t.main)

def firstSlice : Entry Reg Unit :=
  ⟨27,(77,t.cutA)::(t.rest x 22).live,()⟩

def secondSlice : Entry Reg Unit :=
  ⟨31,[(75,t.cutA),(84,t.cutB),(15,row x)],()⟩

theorem checkEnd :
    Path vm body (t.outer t.main x) 2
      (t.rest x (if decide (t.main < t.limit) then 22 else 23)) := by
  intro b
  let e := t.outer t.main x
  let m := e.before vm body b 0
  have h : vm.run body (e.start b) 1 =
      .atBlock (if decide (t.main < t.main) then 18 else 19) m := rfl
  rw [decide_eq_false (lt_irrefl _)] at h
  rw [show 2 = 1+1 from rfl,Machine.run_add,h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem sliceA :
    Path vm body (t.rest x 22) 1 (t.firstSlice x) := by
  intro b
  let m := (t.rest x 22).before vm body b 0
  change Entry.has _ (Code.resume 77 27
    ((suffix t.n (fun i => row (t.a i)) t.main t.limit).map (·,m)))
  rw [suffix,ite_eq_left (And.intro t.main_le (show t.limit ≤ t.n from min_le_left t.n t.m))]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem sliceB :
    Path vm body (t.firstSlice x) 1 (t.secondSlice x) := by
  intro b
  let m := (t.firstSlice x).before vm body b 0
  change Entry.has _ (Code.resume 84 31
    ((suffix t.m (fun i => row (t.b i)) t.main t.limit).map (·,m)))
  rw [suffix,ite_eq_left (And.intro t.main_le (show t.limit ≤ t.m from min_le_right t.n t.m))]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] tail

theorem scalar (fit : t.limit ≤ 2^63) :
    ∃ y, Path vm body (t.secondSlice x) 1 (ending x y) ∧ t.upto t.main + value y = t.upto t.limit := by
  let a := portion t.a t.main
  let z := portion t.b t.main
  obtain ⟨y,r,ok⟩ := tail_run t.size t.size a z (by unfold size; omega)
  refine ⟨y,?_,?_⟩
  · intro b
    let m := (t.secondSlice x).before vm body b 0
    change Entry.has _ (Code.resume 74 35
      ((tail t.size t.size (readRows (fun i => row (a i)))
        (readRows (fun i => row (z i)))).map (fun c => (row c,m))))
    rw [read_rows,read_rows,r]
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  · rw [ok,min_self]
    have h := Finset.sum_range_add t.atIndex t.main t.size
    rw [show t.main+t.size = t.limit from Nat.add_sub_of_le t.main_le] at h
    exact h.symm

theorem noTail (b : Bank Reg) :
    vm.run body ((t.rest x 23).start b) 2 = .returned (row x) () := by rfl

attribute [local irreducible] Machine.run

theorem exit (fit : t.limit ≤ 2^63) (ok : value x = t.upto t.main) :
    Total vm body (t.outer t.main x) 47
      (fun v _ => value (Output.unpackRow v) = t.upto t.limit) := by
  have h := t.checkEnd x
  by_cases lt : t.main < t.limit
  · rw [decide_eq_true lt] at h
    obtain ⟨y,j,add⟩ := t.scalar x fit
    have run := ((h.trans (t.sliceA x)).trans (t.sliceB x)).trans j
    refine (Code.Total.returned (summed x y) ?_).after run (by decide)
    rw [read_row,Arithmetic.addRow_value,ok,add]
  · rw [decide_eq_false lt] at h
    refine (Code.Total.returned (t.noTail x) ?_).after h (by decide)
    rw [read_row,ok,le_antisymm t.main_le (le_of_not_gt lt)]

end Task

end Tile

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
