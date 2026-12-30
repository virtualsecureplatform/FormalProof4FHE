module
public import FormalProof4FHE.HasteBoots.HayateSwitchMixedInvariant

@[expose] public section
/-! Each mixed product writes one register into each of three
distinct local arrays. Prove that precisely the processed coordinates
hold their updated values, including all three carry words. -/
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

abbrev Product := Tris → Reg → Reg → Option Tris
def actual : Product := fun s a b => mac s a b E B I
def fast : Product := fun s a b => some (addProduct s a b)

theorem actual_eq : actual = fast :=
  funext fun s => funext fun a => funext (mac_run s a)

def write (x y z : V) (i : ℕ) (r : Tris) :=
  (x.replace [i] (.custom r.1),y.replace [i] (.custom r.2.1),z.replace [i] (.custom r.2.2))

def put (op : Product) (x y z : V) (i : ℕ) (a b : Reg) : Option (V × V × V) := do
  let .custom l := x.part i | none
  let .custom h := y.part i | none
  let .custom k := z.part i | none
  (op (l,h,k) a b).map (write x y z i)

def patch (s t : Limbs) (i : ℕ) : Limbs :=
  fun j => if j.val < i then t j else s j

theorem adjust (s t : Limbs) (i : Fin 6) (f : Tris → Reg) :
    (plane (patch s t i.val) f).replace [i.val] (.custom (f (t i))) =
      plane (patch s t (i.val+1)) f := by
  simp only [plane,Cell.replace,ite_eq_left i.isLt]
  congr 1
  funext j
  by_cases e : j = i.val
  · subst j
    simp [i.isLt,patch]
  · have eq : j < i.val+1 ↔ j < i.val := by omega
    simp [e,patch,eq]

attribute [local irreducible] addProduct

theorem write_eq (s t : Limbs) (i : Fin 6) :
    let p := patch s t i.val
    let q := patch s t (i.val+1)
    write (low p) (middle p) (high p) i.val (t i) =
      (low q,middle q,high q) := by
  have h := adjust s t i
  exact Prod.ext (h Prod.fst)
    (Prod.ext (h (fun u => u.2.1)) (h (fun u => u.2.2)))

def partialAt (s : Limbs) (a : Columns) (b : Reg) := patch s (advance s a b)

theorem put_eq (s : Limbs) (a : Columns) (b : Reg) (i : Fin 6) :
    let p := partialAt s a b i.val
    let q := partialAt s a b (i.val+1)
    put fast (low p) (middle p) (high p) i.val (a i) b =
      some (low q,middle q,high q) := by
  let p := partialAt s a b i.val
  have h : put fast (low p) (middle p) (high p) i.val (a i) b =
      some (write (low p) (middle p) (high p) i.val (advance s a b i)) := by
    fin_cases i <;> rfl
  exact h.trans (congrArg some (write_eq s (advance s a b) i))

theorem partial_zero (s : Limbs) (a : Columns) (b : Reg) : partialAt s a b 0 = s := by
  funext i
  simp [partialAt,patch]

theorem partial_end (s : Limbs) (a : Columns) (b : Reg) : partialAt s a b 6 = advance s a b := by
  funext i
  exact ite_eq_left i.isLt

end Mixed

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
