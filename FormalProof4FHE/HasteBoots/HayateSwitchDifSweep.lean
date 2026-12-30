module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifPass
public import FormalProof4FHE.HasteBoots.HayateSwitchDifLaneRun
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeDifBase

@[expose] public section
/-! Services of the WHIR 32-point stage callback. Chunks and split
slices are contiguous views in a single buffer. Each call to dif_lanes
runs the two-slice machine and writes back just that chunk. -/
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

namespace Sweep


def partition (n h s : ℕ) : Option V := do
  let v ← Code.evaluate (Code.plain (fun _ _ => none)) Code.difPartition 5
    [.word n,.word h,.word s]
  pure (.pair (v.field 0) (v.field 1))

def item (start n i : ℕ) := slice (start+i*n) n

def chunks (start count n : ℕ) : Option V :=
  if n = 0 then none else some (.iter (count/n) (item start n) 0)

def split (start size h : ℕ) : Option V :=
  if h ≤ size then some (.pair (slice start h) (slice (start+h) (size-h))) else none

def capture (n : ℕ) (a tw op : V) : V :=
  .data 0 fun
    | 0 => .word n
    | 1 => a
    | 2 => tw
    | 3 => op
    | _ => .empty

def action (l r tw : V) (s : ℕ) (a : Row) : Option Row := do
  let .custom (.slice p h) := l | none
  let .custom (.slice q k) := r | none
  if q = p+h ∧ k = h then
    let (u,v) ← Lanes.lanes h s tw (dropAt a p) (dropAt a q)
    pure (writeBoth a p h u v)
  else none

abbrev Action := V → V → V → ℕ → Row → Option Row

def vm (f : Action) : Machine Data Row :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 530,[.word n,.word h,.word s] => (partition n h s).map (·,m)
    | 458,[v] | 464,[v] | 101,[v] => some (v,m)
    | 462,[.custom (.slice i n),.word k] => (chunks i n k).map (·,m)
    | 466,[.ptr p] => moveNext m p
    | 467,[.custom (.slice i n),.word h] => (split i n h).map (·,m)
    | 532,[l,r,tw,.word 0,.word s,.data 0 _] =>
      (f l r tw s m.state).map (fun u => (.absent,{m with state := u}))
    | _,_ => none⟩

theorem split_eq (p h : ℕ) :
    split p (h+h) h = some (.pair (slice p h) (slice (p+h) h)) := by
  rw [split,ite_eq_left (by omega),Nat.add_sub_cancel_left]

structure Stage where
  h : ℕ
  s : ℕ
  w : F
  fit : h*s = 16

namespace Stage

variable (q : Stage)

theorem bounds : 0 < q.h ∧ q.h ≤ 16 ∧ 0 < q.s ∧ q.s ≤ 16 := by
  have fit := q.fit
  have pos : 0 < q.h*q.s := by omega
  have a := Nat.pos_of_mul_pos_left pos
  have b := Nat.pos_of_mul_pos_right pos
  exact ⟨b,fit ▸ Nat.le_mul_of_pos_right _ a,a,fit ▸ Nat.le_mul_of_pos_left _ b⟩

theorem count : 32 / (q.h+q.h) = q.s := by
  have e : 32 = q.s*(q.h+q.h) := by rw [mul_add,mul_comm,q.fit]
  rw [e,Nat.mul_div_cancel _ (by have := q.bounds; omega)]

theorem choose : partition 32 q.h q.s = some (.pair (.flag false) (.word q.h)) := by
  let p := Code.difPartition
  let vm' := Code.plain (X := Data) (fun _ _ => none)
  let xs : List V := [.word 32,.word q.h,.word q.s]
  let m := Code.before vm' p 2 xs ()
  have branch : Code.invoke vm' p 3 xs () =
      Progress.atBlock (if decide (q.h ≥ 4096) then 6 else 7) m := rfl
  have small := q.bounds
  rw [partition,Code.evaluate,Code.eval,Code.invoke_add _ _ 3 2,branch,
    decide_eq_false (show ¬ q.h ≥ 4096 by omega)]
  rfl

def tw := Powers.partialVec q.w 16
def op := layer q.h (q.w ^ q.s)
def next (a : Row) (j : ℕ) := done (q.h+q.h) q.op a j

theorem action_eq (a : Row) (j : ℕ) :
    let p := j*(q.h+q.h)
    action (slice p q.h) (slice (p+q.h) q.h) q.tw q.s (q.next a j) =
      some (q.next a (j+1)) := by
  intro p
  let t : Lanes.Task := ⟨q.h,q.s,q.w,dropAt a p,dropAt a (p+q.h)⟩
  have l : dropAt (q.next a j) p = t.l := next_read _ _ _ _ le_rfl
  have r : dropAt (q.next a j) (p+q.h) = t.r := next_read _ _ _ _ (Nat.le_add_right _ _)
  change (if p+q.h = p+q.h ∧ q.h = q.h then do
      let (u,v) ← Lanes.lanes q.h q.s q.tw (dropAt (q.next a j) p) (dropAt (q.next a j) (p+q.h))
      pure (writeBoth (q.next a j) p q.h u v)
    else none) = _
  rw [ite_eq_left ⟨rfl,rfl⟩,l,r]
  have lanes : Lanes.lanes q.h q.s q.tw t.l t.r = some (t.finalL,t.finalR) := t.lanes_eq q.fit
  rw [lanes]
  apply congrArg some
  apply step_layer
  · intro i hi
    change patch q.h t.l t.left i = _
    rw [patch,ite_eq_left hi]
    rfl
  · intro i hi
    change patch q.h t.r t.right i = _
    rw [patch,ite_eq_left hi,Lanes.Task.right]
    simp only [t,p,dropAt,mul_comm i,pow_mul]

end Stage

end Sweep

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
