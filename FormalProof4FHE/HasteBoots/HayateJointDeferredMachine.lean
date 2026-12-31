module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredSegments
public import FormalProof4FHE.HasteBoots.HayateJointSites

@[expose] public section
/-! Normal semantics of the outer projected BatchFold verifier.
Result uses discriminant zero for success. The mutable parent and child
have distinct slots. Errors are distinguished from missing call results. -/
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

def ok (x : Cell X) : Cell X := .data 0 fun i => if i = 0 then x else .empty

def error : Cell X := .present .empty

def number : Cell X → Option Nat
  | .data 1 f => match f 0 with
    | .word n => some n
    | _ => none
  | _ => none

def mismatch (x y : Cell X) : Bool :=
  match number x,number y with
  | some n,some m => decide (n ≠ m)
  | none,none => false
  | _,_ => true

def executeMap (m : Locals X H) (n : Nat) (get : Nat → Cell X) (f : Cell X) : Reply X H :=
  match f.field 1 with
  | .ptr p =>
    match m.slots p with
    | .word 0 => (opened (f.field 0) n get).map fun r => (r.1,m.write p (.word r.2))
    | _ => none
  | _ => none

def core (srv : Service X H) (id : Nat) (args : List (Cell X)) (m : Locals X H) : Reply X H :=
  match id,args with
  | 2,[x] | 12,[x] | 21,[x] | 27,[x] | 41,[x] => some (x,m)
  | 3,[_] => some (error,m)
  | 5,[x] | 14,[x] | 15,[x] | 17,[x] | 22,[x] | 24,[x] | 30,[x] | 32,[x]
  | 35,[x] | 37,[x] | 38,[x] => some (x,m)
  | 6,[.vector n get] => some (.iter n get 0,m)
  | 7,[.ptr p,.word 0,_] =>
    match m.slots p with
    | .iter n get 0 => some (count n get,m)
    | _ => none
  | 8,[.vector n _] | 9,[.vector n _] => some (.word n,m)
  | 10,[x,y] => some (.flag (mismatch x y),m)
  | 13,[.vector n _] => some (.flag (decide (n = 0)),m)
  | 29,[.data n _] => some (.flag (decide (n = 1)),m)
  | 31,[.iter n get 0,f] => executeMap m n get f
  | 40,[.data 1 get,_] => some (ok (get 0),m)
  | 40,[.data 0 _,_] => some (error,m)
  | 1,[param,.ptr p,roots,stages,supplied] => srv.update id p [param,roots,stages,supplied] m
  | 16,.ptr p::xs | 18,.ptr p::xs | 23,.ptr p::xs | 25,.ptr p::xs | 36,.ptr p::xs =>
    srv.update id p xs m
  | 42,[.ptr p,.ptr q,d] => srv.update id p [m.slots q,d] m
  | 4,_ | 11,_ | 19,_ | 20,_ | 26,_ | 28,_ | 33,_ | 34,_ | 39,_ => srv.plain id args m
  | _,_ => none

def program (srv : Service X H) : Code X H :=
  ⟨Library.verifyDeferred,Machine.mk srv.global (core srv)⟩

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
