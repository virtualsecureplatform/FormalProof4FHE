module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredCount

@[expose] public section
/-! Execute the lifted verifier's target-slicing closure,
including the mutable start offset. The last read of the captured
reference is before the closure returns. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
set_option maxRecDepth 36000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1024

namespace Library

variable {X H : Type}


namespace Deferred

def segment (get : Nat → Cell X) (start len : Nat) : Cell X :=
  .vector len (fun j => get (start+j))

def sliceVM (X : Type) : Machine X Unit where
  globals _ := .empty
  call id args m := match id,args with
    | 214,[.vector n get,r] =>
      match r.field 0,r.field 1 with
      | .word start,.word stop =>
        if start ≤ stop ∧ stop ≤ n then some (segment get start (stop-start),m)
        else none
      | _,_ => none
    | 215,[x] => some (x,m)
    | _,_ => none

def sliceCode (X : Type) : Code X Unit := ⟨sliceTargets,sliceVM X⟩

def forSlice (proof : Cell X) (start : Nat) (size : Cell X) : Site X Unit :=
  ⟨0,[(1,.ptr 21),(2,.pair size .empty),(20,.word start),(21,.pair proof (.ptr 20))],()⟩

def slice (proof : Cell X) (start : Nat) (size : Cell X) : Option (Cell X × Nat) :=
  let c := sliceCode X
  let s := forSlice proof start size
  let b : Bank X := fun _ => Cell.empty
  match c.run s b 3,(c.before s b 2 4).slots 20 with
  | .returned v _,.word next => some (v,next)
  | _,_ => none

theorem slice_eq (body : Nat → Cell X) (get : Nat → Cell X) (n start size : Nat)
    (eq : body 3 = .vector n get) (valid : start + size ≤ n) (fit : n < 2^64) :
    slice (.data 0 body) start (.word size) = some (segment get start size,start+size) := by
  let proof := Cell.data 0 body
  let c := sliceCode X
  let s := forSlice proof start (.word size)
  let b : Bank X := fun _ => Cell.empty
  let m := c.before s b 0 0
  let seg := segment get start size
  have first : c.run s b 1 = .atBlock 2 (m.write 7 seg) := by
    have e : Code.direct c.vm.globals m (c.exit 0) = some (2,7,214,
        [body 3,(m.slots 9)]) := rfl
    rw [eq] at e
    apply Code.call 0 0 rfl e
    change (if start ≤ (start+size)%2^64 ∧ (start+size)%2^64 ≤ n then
      some (segment get start ((start+size)%2^64-start),m) else none) = _
    rw [Nat.mod_eq_of_lt (by omega : start+size < 2^64),
      ite_eq_left ⟨by omega,valid⟩,Nat.add_sub_cancel_left]
  let u : Site X Unit := ⟨2,[],()⟩
  let m' := c.before u (m.write 7 seg).slots 0 2
  have second : c.run s b 2 = .atBlock 4 (m'.write 5 seg) := by
    change c.vm.next c.body (c.run s b 1) = _
    rw [first]
    rfl
  have offset : (c.before s b 2 4).slots 20 = .word (start+size) := by
    rw [Code.before,Code.atSite,second]
    change Cell.word ((start+size)%2^64) = Cell.word (start+size)
    rw [Nat.mod_eq_of_lt (by omega : start+size < 2^64)]
  have third : c.run s b 3 = .returned seg () := by
    change c.vm.next c.body (c.run s b 2) = _
    rw [second]
    rfl
  unfold slice
  dsimp only
  rw [third,offset]

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
