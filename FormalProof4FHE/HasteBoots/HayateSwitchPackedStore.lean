module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedBuffer

@[expose] public section
/-! Pass through the three exclusive borrows and write all three
returned registers in the caller. The call adapter accepts indices
in one diagonal and rejects nonconsecutive or aliased fields. -/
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

namespace Diagonals

def overwrite {n : ℕ} (s : Fin n → Tris) (i : Fin n) (t : Tris) : Fin n → Tris :=
  fun j => if j.val = i.val then t else s j

def low (s : Buffer) (i : Fin 6) (a b : Reg) : Buffer :=
  {s with u := overwrite s.u i (addProduct (s.u i) a b)}

def high (s : Buffer) (i : Fin 5) (a b : Reg) : Buffer :=
  {s with w := overwrite s.w i (addProduct (s.w i) a b)}

def put (v : V) (f i : ℕ) (t : Tris) : V :=
  ((v.replace [f,i] (.custom t.1)).replace [f+1,i] (.custom t.2.1)).replace
    [f+2,i] (.custom t.2.2)

theorem adjust {n : ℕ} (s : Fin n → Tris) (i : Fin n) (x : Tris) (f : Tris → Reg) :
    (array (f ∘ s)).replace [i.val] (.custom (f x)) =
      array (f ∘ overwrite s i x) := by
  simp only [array,Cell.replace,ite_eq_left i.isLt]
  congr 1
  funext j
  by_cases e : j = i.val
  · subst j
    simp [i.isLt,overwrite]
  · simp [e,overwrite]

theorem storeU (s : Buffer) (i : Fin 6) (a b : Reg) :
    put (pack s) 0 i.val (addProduct (s.u i) a b) = pack (low s i a b) := by
  have h := adjust s.u i (addProduct (s.u i) a b)
  unfold put pack
  rw [Cell.replace,Cell.replace,Cell.replace]
  congr 1
  funext k
  match k with
  | 0 => exact h Prod.fst
  | 1 => exact h (fun x => x.2.1)
  | 2 => exact h (fun x => x.2.2)
  | 3 | 4 | 5 | _+6 => rfl

theorem storeW (s : Buffer) (i : Fin 5) (a b : Reg) :
    put (pack s) 3 i.val (addProduct (s.w i) a b) = pack (high s i a b) := by
  have h := adjust s.w i (addProduct (s.w i) a b)
  unfold put pack
  rw [Cell.replace,Cell.replace,Cell.replace]
  congr 1
  funext k
  match k with
  | 3 => exact h Prod.fst
  | 4 => exact h (fun x => x.2.1)
  | 5 => exact h (fun x => x.2.2)
  | 0 | 1 | 2 | _+6 => rfl

def applyMac (v : V) (f i : ℕ) (a b : Reg) (e t z : V) : Option V := do
  let .custom l := (v.field f).part i | none
  let .custom h := (v.field (f+1)).part i | none
  let .custom k := (v.field (f+2)).part i | none
  (mac (l,h,k) a b e t z).map (put v f i)

attribute [local irreducible] mac addProduct

theorem applyU (s : Buffer) (i : Fin 6) (a b : Reg) :
    applyMac (pack s) 0 i.val a b E B I = some (pack (low s i a b)) := by
  have r : applyMac (pack s) 0 i.val a b E B I =
      (mac (s.u i) a b E B I).map (put (pack s) 0 i.val) := by
    fin_cases i <;> rfl
  rw [r,mac_run,Option.map_some,storeU]

theorem applyW (s : Buffer) (i : Fin 5) (a b : Reg) :
    applyMac (pack s) 3 i.val a b E B I = some (pack (high s i a b)) := by
  have r : applyMac (pack s) 3 i.val a b E B I =
      (mac (s.w i) a b E B I).map (put (pack s) 3 i.val) := by
    fin_cases i <;> rfl
  rw [r,mac_run,Option.map_some,storeW]

def calls (id : ℕ) (xs : List V) (m : Locals Reg Unit) : Reply Reg Unit :=
  match id,xs with
  | 512,[.subptr p [f,i],.subptr q [g,j],.subptr r [h,k],.custom a,.custom b,e,t,z] =>
    if p = q ∧ p = r ∧ g = f+1 ∧ h = f+2 ∧ i = j ∧ i = k then
      (applyMac (m.slots p) f i a b e t z).map fun w => (.empty,m.write p w)
    else none
  | _,_ => none

end Diagonals

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
