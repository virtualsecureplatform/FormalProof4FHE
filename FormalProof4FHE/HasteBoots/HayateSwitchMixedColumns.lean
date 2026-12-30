module
public import FormalProof4FHE.HasteBoots.HayateSwitchMixedMachine

@[expose] public section
/-! Six inner iterations of dot_base_ext6_avx512. Each call
uses the selected weight register, the same eight scalar values,
and the three distinct borrowed entries at the selected index. -/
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
variable (t : Task) (i : ℕ) (s : Limbs) (a : Columns) (b : Reg)

def col (d : ℕ) : Entry Reg Unit :=
  ⟨55,(49,iter d 6)::(42,array a)::(36,.custom b)::(t.loop i (partialAt s a b d)).live,()⟩

attribute [local irreducible] put addProduct

theorem col_step (d : Fin 6) :
    Path vm body (t.col i s a b d.val) 8 (t.col i s a b (d.val+1)) := by
  intro bank
  let p := partialAt s a b d.val
  let e := t.col i s a b d.val
  let m := e.before vm body bank 6
  have h : vm.run body (e.start bank) 7 = Code.resume 55 83
      ((put fast (low p) (middle p) (high p) d.val (a d) b).map
        (fun w => (.empty,stores m 16 18 20 w))) := by
    fin_cases d <;> rfl
  rw [put_eq s a b d] at h
  rw [show 8 = 7+1 from rfl,Machine.run_add,h]
  fin_cases d <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem col_exit :
    Path vm body (t.col i s a b 6) 3 (t.loop i (advance s a b)) := by
  intro bank
  rw [col,partial_end]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] Machine.run

theorem six :
    Path vm body (t.col i s a b 0) 51 (t.loop i (advance s a b)) := by
  have h := t.col_step i s a b
  exact ((((((h 0).trans (h 1)).trans (h 2)).trans (h 3)).trans (h 4)).trans (h 5)).trans
    (t.col_exit i s a b)

end Task

end Mixed

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
