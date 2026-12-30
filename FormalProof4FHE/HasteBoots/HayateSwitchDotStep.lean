module
public import FormalProof4FHE.HasteBoots.HayateSwitchDotVM

@[expose] public section
/-! One iteration of the scalar dot product. Both compiler bounds
checks refer to the original slices, whose lengths can differ. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

namespace Dot
open Source.Code (Entry Path Total)

abbrev M := Locals Unit Unit

def guard (m : M) (p : Prop) [Decidable p] (pc : ℕ) : Progress Unit Unit :=
  if decide p = true then .atBlock pc m else .stopped

theorem guard_ok (m : M) {p : Prop} [Decidable p] (h : p) (pc : ℕ) :
    guard m p pc = .atBlock pc m := ite_eq_left (decide_eq_true h)

namespace Task

variable (t : Task) (start last i : ℕ) (acc : V) (s : Buffer)

def selected : Entry Unit Unit :=
  ⟨20,(24,.present (.word i))::(t.inner start last (i+1) acc s).live,()⟩

def left : Entry Unit Unit :=
  ⟨27,(28,.word i)::(30,.ptr 18)::(33,.word i)::(t.inner start last (i+1) acc s).live,()⟩

def right : Entry Unit Unit :=
  ⟨31,(30,.ptr 18)::(31,row (t.a i))::(38,.word i)::(t.inner start last (i+1) acc s).live,()⟩

theorem select (lt : i < last) :
    Path vm body (t.inner start last i acc s) 1 (t.selected start last i acc s) := by
  intro b
  let m := (t.inner start last i acc s).before vm body b 0
  change Entry.has _ (Code.resume 24 20
    (if i < last then some (.present (.word i),m.write 23 (iter (i+1) last))
     else some (.absent,m)))
  rw [ite_eq_left lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem checkA (lt : i < t.n) :
    Path vm body (t.selected start last i acc s) 2 (t.left start last i acc s) := by
  intro b
  let m := (t.selected start last i acc s).before vm body b 1
  change Entry.has _ (guard m (i < t.n) 27)
  rw [guard_ok m lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem checkB (ha : i < t.n) (hb : i < t.m) :
    Path vm body (t.left start last i acc s) 1 (t.right start last i acc s) := by
  intro b
  let m := (t.left start last i acc s).before vm body b 0
  change Entry.has _ (guard m (i < t.m) 31)
  rw [guard_ok m hb]
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change (if i < t.n then row (t.a i) else Cell.empty).deref _ = _
  rw [ite_eq_left ha]
  rfl

theorem write (hb : i < t.m) :
    Path vm body (t.right start last i acc s) 2
      (t.inner start last (i+1) acc (mac s (t.a i) (t.b i))) := by
  intro b
  let e := t.right start last i acc s
  let m := e.before vm body b 0
  let y : V := m.slots 36
  have first : vm.run body (e.start b) 1 = Code.resume 29 36 (some (.absent,
      m.write 18 (pack (mac (read (pack s)) (unpackRow (row (t.a i))) (unpackRow y))))) := by rfl
  have hy : y = row (t.b i) := by
    change (if i < t.m then row (t.b i) else Cell.empty).deref _ = _
    rw [ite_eq_left hb]
    rfl
  rw [hy,read_pack,read_row,read_row] at first
  rw [show 2 = 1+1 from rfl,Machine.run_add,first]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Task

end Dot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
