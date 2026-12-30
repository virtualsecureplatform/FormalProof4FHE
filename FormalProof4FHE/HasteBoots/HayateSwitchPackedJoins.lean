module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedLoop

@[expose] public section
/-! Both accumulation loops use six successive add_assign calls.
Keep the actual sequence of indexed writes until the end of each
loop, then convert the resulting array back to a sextic row. -/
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
open Arithmetic (addRow addRow_value)

def written (a b : Sextic) : ℕ → V
  | 0 => row a
  | n+1 => if h : n < 6 then
      (written a b n).replace [n] (single (addRow a b ⟨n,h⟩))
    else written a b n

attribute [local irreducible] NativeGoldArithmetic.add

theorem written_row (a b : Sextic) : written a b 6 = row (addRow a b) := by
  change Cell.vector 6 _ = Cell.vector 6 _
  congr 1
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl

namespace Task
variable (t : Task) (last : ℕ) (x y : Sextic)

def joining (n : ℕ) : Entry Reg Unit :=
  ⟨49,(57,iter n 6)::(15,written x y n)::(50,row y)::(24,.word last)::t.common,()⟩

theorem joinEnter :
    Path vm body (t.join last x y) 2 (t.joining last x y 0) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem joinStep (i : Fin 6) :
    Path vm body (t.joining last x y i.val) 6 (t.joining last x y (i.val+1)) := by
  fin_cases i <;> exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem joinExit :
    Path vm body (t.joining last x y 6) 3 (t.outer last (addRow x y)) := by
  intro b
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact written_row x y

def ending : Entry Reg Unit := ⟨35,[(15,row x),(74,row y)],()⟩

def summing (n : ℕ) : Entry Reg Unit :=
  ⟨46,[(91,iter n 6),(15,written x y n),(74,row y)],()⟩

theorem sumEnter :
    Path vm body (ending x y) 2 (summing x y 0) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem sumStep (i : Fin 6) :
    Path vm body (summing x y i.val) 6 (summing x y (i.val+1)) := by
  fin_cases i <;> exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem sumExit (b : Bank Reg) :
    vm.run body ((summing x y 6).start b) 4 = .returned (row (addRow x y)) () := by
  rw [← written_row]
  rfl

attribute [local irreducible] Machine.run

theorem joined :
    Path vm body (t.join last x y) 41 (t.outer last (addRow x y)) := by
  have h := t.joinStep last x y
  exact (((((((t.joinEnter last x y).trans (h 0)).trans (h 1)).trans (h 2)).trans
    (h 3)).trans (h 4)).trans (h 5)).trans (t.joinExit last x y)

theorem summed (b : Bank Reg) :
    vm.run body ((ending x y).start b) 42 = .returned (row (addRow x y)) () := by
  have h := sumStep x y
  have path : Path vm body (ending x y) 38 (summing x y 6) :=
    ((((((sumEnter x y).trans (h 0)).trans (h 1)).trans (h 2)).trans (h 3)).trans (h 4)).trans
      (h 5)
  obtain ⟨c,r⟩ := Entry.restart (path b)
  rw [show 42 = 38+4 from rfl,Machine.run_add,r]
  exact sumExit x y c

end Task

end Tile

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
