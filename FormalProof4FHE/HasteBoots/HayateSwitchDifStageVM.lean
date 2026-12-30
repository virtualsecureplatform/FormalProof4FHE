module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifPadding
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeDifTop

@[expose] public section
/-! Dispatch the external calls of fft_bit_reversed_ntt_staged.
A chunk descriptor records the quotient and chunk length. The tiled
path keeps the original slice offsets through zip and enumerate.
Calls outside the proved branches have no successful reply. -/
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
open Parallel (Padded Zeros Limits bulk dense sparse serial tiles)

namespace Top

structure Ops where
  finish : ℕ → ℕ → F → Row → Option Row
  low : ℕ → ℕ → ℕ → ℕ → F → Row → Option Row
  full : ℕ → ℕ → ℕ → F → Row → Option Row
  tile : ℕ → ℕ → ℕ → F → Row → Option Row

def ops : Ops where
  finish n c w := bulk n c (serial n w)
  low n c h a w v := if n = h+h then bulk n c (sparse h a w) v else none
  full n c h w v := if n = h+h then bulk n c (dense h w) v else none
  tile := tiles

def batch (v cap : V) : Option (ℕ × ℕ × F) := do
  let .word items := v.field 0 | none
  let .word size := v.field 1 | none
  let .custom (.base w) := cap | none
  pure (size,items,w)

def invoke (f : Ops) (id : ℕ) (v cap : V) (u : Row) : Option Row := do
  match id with
  | 461 =>
    let (n,c,w) ← batch v (cap.field 0)
    f.finish n c w u
  | 463 =>
    let .word h := cap.field 0 | none
    let .word a := cap.field 1 | none
    let (n,c,w) ← batch v (cap.field 2)
    f.low n c h a w u
  | 465 =>
    let .word h := cap.field 0 | none
    let (n,c,w) ← batch v (cap.field 1)
    f.full n c h w u
  | 477 =>
    let .custom (.base w) := cap.field 0 | none
    let .data 1 get := v | none
    let x := (get 0).field 0
    let y := (get 0).field 1
    let .custom (.slice p a) := x.field 0 | none
    let .custom (.slice q b) := y.field 0 | none
    let .word 2048 := x.field 1 | none
    let .word 2048 := y.field 1 | none
    if a = b then f.tile p q a w u else none
  | _ => none

def desc (c n : ℕ) := Cell.pair (X := Data) (.word c) (.word n)

def group (n k : ℕ) : Option V :=
  if k = 0 then none else some (desc (n/k) k)

def engine (op : Words.FieldOps) (normalize : Base.Clean) (f : Ops) : Machine Data Row :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 461,[v,cap] | 463,[v,cap] | 465,[v,cap] | 477,[v,cap] =>
      (invoke f id v cap m.state).map (fun u => (.absent,{m with state := u}))
    | 78,[r] => do
      let .word 0 := r.field 0 | none
      let .word n := r.field 1 | none
      some (.iter n Cell.word 0,m)
    | 79,[.ptr p] | 466,[.ptr p] => moveNext m p
    | 161,[.ptr p,.custom (.base x)] => do
      let .custom (.base y) := m.slots p | none
      some (.absent,m.write p (base (op.write .times y x)))
    | 459,[.custom (.slice 0 n),.word k] => (group n k).map (·,m)
    | 462,[.custom (.slice p n),.word k] => (Sweep.chunks p n k).map (·,m)
    | 464,[v] => some (v,m)
    | 467,[.custom (.slice p n),.word h] => (Sweep.split p n h).map (·,m)
    | 468,[v,r] | 471,[v,r] => do
      let .word a := r.field 0 | none
      (Base.bound v a).map (·,m)
    | 469,[v,.word n] | 470,[v,.word n] =>
      if n = 0 then none else some (.pair v (.word n),m)
    | 474,[x,y] => some (.pair x y,m)
    | 476,[v] => some (.present v,m)
    | _,_ => Base.vectorWith op normalize id xs m⟩

abbrev vm := engine Words.fieldModel Base.same

abbrev body := Code.fftStaged
abbrev Path := Code.Path (vm ops) body
abbrev Total := Code.Total (vm ops) body

def state (n len a t e : ℕ) (w : F) (v : Row) : Frame Row :=
  ⟨28,[(2,.word n),(17,slice 0 n),(28,.word len),(29,base w),(30,.word a),
       (35,.iter t Cell.word e)],v⟩

def args (n k t : ℕ) (w : F) (v : Row) : List V :=
  [vec k v,.word n,base w,.word t]

def alloc (n k t : ℕ) (w : F) (v : Row) : Frame Row :=
  ⟨8,[(1,vec k v),(2,.word n),(3,base w),(4,.word t)],Base.zeros⟩

theorem opening {n : ℕ} (k t : ℕ) (w : F) (v : Row) (h : 64 ≤ n) :
    (alloc n k t w v).has (Code.invoke (vm ops) body 2 (args n k t w v) Base.zeros) := by
  let m := Code.before (vm ops) body 1 (args n k t w v) Base.zeros
  change Code.Entry.has _ (.atBlock (if decide (n < 64) then 7 else 8) m)
  rw [decide_eq_false (not_lt.mpr h)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Top

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
