module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifPair
public import FormalProof4FHE.HasteBoots.HayateSwitchDifExponent

@[expose] public section
/-! The sparse top-stage closures share the same seven-block
loop. In the first two stages Rayon visits tiles of at most 2048
entries. Later it visits whole chunks. The starting power is
different, as are the locals used for the shared left slice. -/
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

namespace Parallel


abbrev Power := F → ℕ → Option V

def dispatch (op : Words.FieldOps) (first : ℕ) (power : Power) : Calls Data Unit := fun id xs m =>
  match id,xs with
  | 467,[.custom (.slice 0 n),.word h] =>
    if h ≤ n then some (.pair (.ptr first) (.ptr (first+1)),m) else none
  | 270,[.vector n _] => some (.word n,m)
  | 78,[r] => do
    let .word 0 := r.field 0 | none
    let .word n := r.field 1 | none
    some (.iter n Cell.word 0,m)
  | 79,[.ptr p] => moveNext m p
  | 509,[.custom (.base w),.word k] => (power w k).map (·,m)
  | _,_ => Exponent.callWith op id xs m

def calls := dispatch Words.fieldModel

def sourceMachine (body : Body) (power : Power) : Machine Data Unit :=
  ⟨globals,dispatch Words.fieldSource body.locals.length power⟩

def machine (body : Body) (power : Power) : Machine Data Unit :=
  ⟨globals,calls body.locals.length power⟩

theorem sourceMachine_eq (body : Body) (power : Power) :
    sourceMachine body power = machine body power := by
  rw [sourceMachine,Words.fieldSource_eq]
  rfl

theorem split_reply (first h : ℕ) (m : Locals Data Unit) :
    calls first Exponent.power 467 [slice 0 (h+h),.word h] m =
      some (.pair (.ptr first) (.ptr (first+1)),m) := by
  simp [calls,dispatch,slice]

namespace Sparse

inductive Kind where
  | whole
  | tile (block : ℕ)

structure Job where
  h : ℕ
  active : ℕ
  w : F
  l : Row
  r : Row

def body : Kind → Body
  | .whole => Code.sparseChunk
  | .tile _ => Code.sparseTile

def vm (k : Kind) := machine (body k) Exponent.power

def offset : Kind → ℕ
  | .whole => 0
  | .tile b => b*2048

def count : Kind → Job → ℕ
  | .whole,q => q.active
  | .tile _,q => q.h

def cap : Kind → Job → V
  | .whole,q => triple (.word q.h) (.word q.active) (base q.w)
  | .tile _,q => ok (base q.w)

def ls : Kind → ℕ
  | .whole => 36
  | .tile _ => 37

def left : Kind → Job → V
  | .whole,_ => .ptr 36
  | .tile _,q => vec q.h q.l

def input : Kind → Job → V
  | .whole,q => ok (slice 0 (q.h+q.h))
  | .tile b,q => ok (.pair (.word b) (.pair (vec q.h q.l) (.ptr 38)))

def shift : Kind → ℕ
  | .whole => 0
  | .tile _ => 1

def acc : Kind → ℕ
  | .whole => 9
  | .tile _ => 7

def cursor : Kind → ℕ
  | .whole => 13
  | .tile _ => 16

variable (k : Kind) (q : Job) (i : ℕ)

def output : Row := fun j => q.l j * q.w^(offset k+j)

def current := patch i q.r (output k q)

def args : List V := [cap k q,input k q]

def initial := Buffers.start (body k) (args k q) (vec q.h q.l) (vec q.h q.r) ()

def live (atIter : ℕ) : Live Data :=
  [(1,cap k q),(4+shift k,left k q),(5+shift k,.ptr (ls k+1)),
   (acc k,base (q.w^(offset k+i))),(cursor k,.iter (count k q) Cell.word atIter),
   (ls k,vec q.h q.l),(ls k+1,vec q.h (current k q i))]

def head : Frame Unit := ⟨7,live k q i i,()⟩
def frame (pc : ℕ) (extra : Live Data) : Frame Unit :=
  ⟨pc,extra ++ live k q i (i+1),()⟩

def Fits := count k q ≤ q.h ∧ offset k < 2^64

theorem whole_enter :
    (head .whole q 0).has ((vm .whole).run (body .whole) (initial .whole q) 4) := by
  let u := ((Code.args (args .whole q) ()).write 36 (vec q.h q.l)).write 37 (vec q.h q.r)
  let M : Locals Data Unit := ⟨Bank.update globals u.slots
    ((body .whole).blocks.headD ⟨0,[],.ret⟩).body,()⟩
  have openSlice : (vm .whole).run (body .whole) (initial .whole q) 1 =
      Code.resume 6 2 (calls 36 Exponent.power 467 [slice 0 (q.h+q.h),.word q.h] M) := rfl
  rw [head,live,current,patch_zero,offset,Nat.zero_add,pow_zero,
    show (4 : ℕ) = 1+3 from rfl,Machine.run_add,openSlice,split_reply]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem tile_enter (b : ℕ) (h : b*2048 < 2^64) :
    (head (.tile b) q 0).has ((vm (.tile b)).run (body (.tile b)) (initial (.tile b) q) 4) := by
  let k := Kind.tile b
  let u := ((Code.args (args k q) ()).write 37 (vec q.h q.l)).write 38 (vec q.h q.r)
  let m : Locals Data Unit := ⟨Bank.update globals u.slots
    ((body k).blocks.headD ⟨0,[],.ret⟩).body,()⟩
  have start : (vm k).run (body k) (initial k q) 1 =
      Code.resume 7 2 ((Exponent.power q.w ((b*2048)%2^64)).map (·,m)) := rfl
  rw [head,live,current,patch_zero,offset,Nat.add_zero,
    show (4 : ℕ) = 1+3 from rfl,Machine.run_add,start,Nat.mod_eq_of_lt h,
    Exponent.power_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Sparse

end Parallel

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
