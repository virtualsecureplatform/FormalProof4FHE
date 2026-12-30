module
public import FormalProof4FHE.HasteBoots.HayateSwitchNativeForward
public import FormalProof4FHE.HasteBoots.HayateSwitchDifVisitor

@[expose] public section
/-! Allocation, bounded prefix copying and the field
operations shared by the two FFT entry points. Rows store residues,
so canonicalization preserves the row. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)
open Buffers
open Sweep (capture)

namespace Base

def zeros : Row := fun _ => 0

def bound (v : V) (k : ℕ) : Option V := do
  let .custom (.slice i n) := v | none
  if k ≤ n then some (slice i k) else none

abbrev Clean := ℕ → ℕ → Row → Option Row

def clean (start size : ℕ) (v : Row) :=
  (Native.canonicalize size (dropAt v start)).map (writeAt v start size)

def same : Clean := fun _ _ v => some v

theorem clean_eq : clean = same := by
  funext start size v
  rw [clean,Native.canonicalize_eq,Option.map_some]
  apply congrArg some
  funext i
  rw [writeAt]
  split
  · rename_i h
    rw [dropAt,Nat.add_sub_of_le h.1]
  · rfl

def vectorWith (op : Words.FieldOps) (normalize : Clean) : Calls Data Row := fun id xs m =>
  match id,xs with
  | 274,[] => some (base op.zero,m)
  | 276,[.custom (.base x),.word n] =>
    some (slice 0 n,{m with state := fun _ => x})
  | 270,[.vector n _] | 270,[.custom (.slice _ n)] => some (.word n,m)
  | 456,[.ptr p,r] => do
    let .word k := r.field 0 | none
    (bound (m.slots p) k).map (·,m)
  | 457,[.custom (.slice start n),.vector k f] =>
    if n = k then some (.absent,{m with state := writeAt m.state start n (read f)}) else none
  | 458,[.ptr p] => some (m.slots p,m)
  | 497,[.custom (.slice p n)] =>
    (normalize p n m.state).map (fun v => (.absent,{m with state := v}))
  | _,_ => none

def vector := vectorWith Words.fieldModel same

theorem write_zero (v u : Row) (n : ℕ) : writeAt v 0 n u = patch n v u := by
  funext i
  simp [writeAt,patch]

abbrev Make := F → ℕ → Option V
abbrev Visit := ℕ → V → Row → Option (V × Row)

def engine (op : Words.FieldOps) (normalize : Clean) (make : Make) (visit : Visit) : Machine Data Row :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 495,[.word n,.custom (.base w)] => (make w n).map (·,m)
    | 496,[.word n,.ptr p] => do
      let v := m.slots p
      let .word k := v.field 0 | none
      let .ptr u := v.field 1 | none
      let .data 0 _ := v.field 3 | none
      let cap := capture k (m.slots u) (v.field 2) .absent
      let (x,a) ← visit n cap m.state
      some (x,{m with state := a})
    | _,_ => vectorWith op normalize id xs m⟩

abbrev vm := engine Words.fieldModel same

def powers : Make := fun w => Powers.pre w Powers.compute

variable (make : Make) (visit : Visit) (v : Row) (w : F)

def args : List V := [vec 32 v,.word 32,base w]
def padded := writeAt zeros 0 32 v

def prepared : Frame Row :=
  ⟨24,[(2,.word 32),(3,base w),(11,slice 0 32)],padded v⟩

theorem prepare :
    (prepared v w).has (Code.invoke (vm make visit) Code.fftBase 7 (args v w) zeros) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def ready : Frame Row :=
  ⟨25,[(2,.word 32),(11,slice 0 32),(24,Powers.partialVec w 16)],padded v⟩

theorem compute (h : make w 32 = some (Powers.partialVec w 16)) :
    Code.Path (vm make visit) Code.fftBase (prepared v w) 1 (ready v w) := by
  intro b
  let m := (prepared v w).before (vm make visit) Code.fftBase b 0
  change Code.Entry.has _ (Code.resume 24 25 ((make w 32).map (·,m)))
  rw [h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def finished (z : Row) : Frame Row :=
  ⟨27,[(11,slice 0 32)],z⟩

theorem transform {z : Row}
    (h : visit 32 (Sweep.Visitor.env w) (padded v) = some (.absent,z)) :
    Code.Path (vm make visit) Code.fftBase (ready v w) 1 (finished z) := by
  intro b
  let m := (ready v w).before (vm make visit) Code.fftBase b 0
  change Code.Entry.has _ (Code.resume 28 27 (show Option (V × Locals Data Row) from do
    let (x,a) ← visit 32 (Sweep.Visitor.env w) (padded v)
    some (x,{m with state := a})))
  rw [h]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem finish (z : Row) :
    Code.Total (vm make visit) Code.fftBase (finished z) 4
      (fun x a => x = slice 0 32 ∧ a = z) :=
  Code.Total.returned (v := slice 0 32) (s := z) (fun _ => rfl) ⟨rfl,rfl⟩

theorem run {z : Row} (hm : make w 32 = some (Powers.partialVec w 16))
    (hv : visit 32 (Sweep.Visitor.env w) (padded v) = some (.absent,z)) :
    Code.eval (vm make visit) Code.fftBase 13 (args v w) zeros = some (slice 0 32,z) := by
  have h := (compute make visit v w hm).trans (transform make visit v w hv)
  have done := (finish make visit z).after h (m := 6) le_rfl
  obtain ⟨x,t,e,hx,ht⟩ := done.use (prepare make visit v w)
  apply Code.eval_iff.mpr
  rw [Code.invoke_add _ _ 7 6,e,hx,ht]

def fallback (n : ℕ) (w : F) (v : Row) :=
  Code.eval (engine Words.fieldSource clean powers Sweep.Visitor.run) Code.fftBase 13 [vec n v,.word n,base w] zeros

theorem fallback_eq :
    ∃ z, fallback 32 w v = some (slice 0 32,z) ∧ Same 32 z (dif 5 w v) := by
  obtain ⟨z,h,done⟩ := Sweep.Visitor.run_eq (padded v) w
  rw [fallback,Words.fieldSource_eq,clean_eq]
  refine ⟨z,run powers _ v w (Powers.twiddles w 32) h,done.trans ?_⟩
  have eq : Same (2^5) (padded v) v := by
    intro i hi
    rw [padded,write_zero,patch,ite_eq_left (show i < 32 from hi)]
  exact eq.dif w

end Base

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
