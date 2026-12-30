module
public import FormalProof4FHE.HasteBoots.HayateSwitchMixedGroups

@[expose] public section
/-! Handle the remaining scalar indices. The x and w bounds use
different slice metadata. Both the ULLBC assertion and the following
indexed read are checked at each site. -/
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
variable (t : Task) (i : ℕ) (y : Sextic)

def selected : Entry Reg Unit :=
  ⟨43,[(1,rows t.n t.a),(2,scalars t.m t.x),(75,row y),(87,iter (i+1) t.limit),
    (88,.present (.word i))],()⟩

def coordinate (d : ℕ) : Entry Reg Unit :=
  ⟨54,[(1,rows t.n t.a),(2,scalars t.m t.x),(87,iter (i+1) t.limit),
    (75,Tile.written y (scaled (t.a i) (t.x i)) d),(92,.word i),(93,single (t.x i)),
    (99,iter d 6)],()⟩

theorem start (lt : i < t.limit) :
    Path vm body (t.rest i y) 2 (t.selected i y) := by
  intro bank
  let e := t.rest i y
  let m := e.before vm body bank 0
  have h : vm.run body (e.start bank) 1 = Code.resume 88 39
      (if i < t.limit then some (.present (.word i),m.write 87 (iter (i+1) t.limit))
        else some (.absent,m)) := rfl
  rw [ite_eq_left lt] at h
  rw [show 2 = 1+1 from rfl,Machine.run_add,h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem scalar_x (le : i < t.m) :
    Path vm body (t.selected i y) 3 (t.coordinate i y 0) := by
  intro bank
  let e := t.selected i y
  let m := e.before vm body bank 0
  have h : vm.run body (e.start bank) 1 =
      if decide (i < t.m) then .atBlock 47 m else .stopped := rfl
  rw [ite_eq_left (decide_eq_true le)] at h
  rw [show 3 = 1+2 from rfl,Machine.run_add,h]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,trivial⟩
  change (if i < t.m then single (t.x i) else .empty) = _
  rw [ite_eq_left le]

def lookup (b : Bank Reg) : V :=
  Bank.view Tile.globals b (.index (.index (.deref (.slot 1 11695) 6099)
    (.copy 111 555) 3502) (.copy 114 555) 554)

theorem lookup_eq (d : Fin 6) (b : Bank Reg) (le : i < t.n)
    (a : b 1 = rows t.n t.a) (j : b 111 = .word i) (k : b 114 = .word d.val) :
    lookup b = single (t.a i d) := by
  simp only [lookup,Bank.view,a,j,k,rows,Cell.deref,ite_eq_left le,row,ite_eq_left d.isLt,
    dite_eq_left d.isLt]

attribute [local irreducible] NativeGoldArithmetic.add NativeGoldArithmetic.mul

theorem scalar_w (le : i < t.n) (d : Fin 6) :
    Path vm body (t.coordinate i y d.val) 8 (t.coordinate i y (d.val+1)) := by
  intro bank
  let e := t.coordinate i y d.val
  let m := e.before vm body bank 3
  have h : vm.run body (e.start bank) 4 =
      if decide (i < t.n) then .atBlock 69 m else .stopped := by
    fin_cases d <;> rfl
  rw [ite_eq_left (decide_eq_true le)] at h
  let f := (Entry.mk 69 [] ()).before vm body m.slots 0
  let p := (Entry.mk 69 [] ()).before vm body m.slots 1
  have r : vm.run body (.atBlock 69 m) 2 = Code.resume 109 77
      (calls Tile.fast fast 206
        [lookup f.slots,single (t.x i)] p) := by
    fin_cases d <;> rfl
  have eq : lookup f.slots = single (t.a i d) := by
    apply t.lookup_eq i d f.slots le <;> fin_cases d <;> rfl
  rw [eq] at r
  rw [show 8 = 4+(2+2) from rfl,Machine.run_add,h,Machine.run_add,r]
  fin_cases d <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem coordinate_exit :
    Path vm body (t.coordinate i y 6) 3
      (t.rest (i+1) (Arithmetic.addRow y (scaled (t.a i) (t.x i)))) := by
  intro bank
  rw [coordinate,Tile.written_row]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Task

end Mixed

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
