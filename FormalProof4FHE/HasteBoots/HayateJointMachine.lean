module
public import FormalProof4FHE.HasteBoots.HayateJointControl

@[expose] public section
/-! Concrete slice operations, iterator movements, checked multiplication
and Option branches in the release joint verifier. Each helper is
dispatched using the library's declaration number. -/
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


namespace JointVM

/-- Convert Option into ControlFlow. The residual also has type Option. -/
def branch (m : Locals X H) : Cell X → Reply X H
  | .data 1 get => some (.data 0 get,m)
  | .data 0 _ => some (.present .absent,m)
  | _ => none

def core (srv : Service X H) (id : Nat) (args : List (Cell X)) (m : Locals X H) : Reply X H :=
  match id,args with
  | 5,[x] | 24,[x] | 35,[x] | 151,[x] | 165,[x] | 174,[x] | 187,[x] | 199,[x]
  | 203,[x] => some (x,m)
  | 8,[.vector n _] | 9,[.vector n _] | 79,[.vector n _] | 123,[.vector n _]
  | 158,[.vector n _] | 159,[.vector n _] | 160,[.vector n _] | 161,[.vector n _] =>
    some (.word n,m)
  | 119,[.ptr p,x] => push m p x
  | 132,[] | 180,[] => some (.vector 0 (fun _ => .empty),m)
  | 134,[.vector n get,.word i] | 150,[.vector n get,.word i]
  | 177,[.vector n get,.word i] | 181,[.vector n get,.word i] =>
    if i < n then some (get i,m) else none
  | 152,[.vector n get] => some (if n = 0 then .absent else .present (get (n-1)),m)
  | 153,[x] | 157,[x] | 190,[x] => branch m x
  | 154,[.data 0 _] => some (.absent,m)
  | 155,[.word x] => if x = 0 then none else some (.word x.log2,m)
  | 156,[.word x,.word y] =>
    some (if x * y < 2^64 then .present (.word (x*y)) else .absent,m)
  | 162,[.vector n get,start] =>
    match start.field 0 with
    | .word i => if i ≤ n then some (.vector (n-i) (fun j => get (i+j)),m) else none
    | _ => none
  | 163,[.vector n get] | 195,[.vector n get] | 196,[.vector n get] =>
    some (.iter n get 0,m)
  | 164,[.iter n get 0,.vector k take] | 198,[.iter n get 0,.vector k take] =>
    some (.iter (min n k) (fun i => .pair (get i) (take i)) 0,m)
  | 166,[.ptr p] | 175,[.ptr p] | 197,[.ptr p] | 201,[.ptr p] => moveNext m p
  | 173,[.iter n get 0] => some (.iter n (fun i => .pair (.word i) (get i)) 0,m)
  | 176,[.vector n get,.word i] => some (if i < n then .present (get i) else .absent,m)
  | 183,[.vector n get] => some (.vector n get,m)
  | 184,[.vector n get,.vector k take] =>
    some (.vector (min n k) (fun i => .pair (get i) (take i)),m)
  | 206,[.flag flag,v] => some (if flag then .present v else .absent,m)
  | 168,.ptr p::xs | 169,.ptr p::xs | 170,.ptr p::xs | 179,.ptr p::xs
  | 182,.ptr p::xs | 194,.ptr p::xs | 200,.ptr p::xs => srv.update id p xs m
  | 193,[claims,.ptr p] => srv.update id p [claims] m
  | 185,[pairs,f] => srv.plain id [pairs,f.field 0,f.field 1] m
  | 205,[range,f] => srv.plain id
      [range.field 0,range.field 1,f.field 0,f.field 1,f.field 2,f.field 3,f.field 4] m
  | 34,_ | 167,_ | 171,_ | 172,_ | 178,_ | 186,_ | 188,_ | 189,_
  | 191,_ | 192,_ | 202,_ | 204,_ => srv.plain id args m
  | _,_ => none

def program (srv : Service X H) : Code X H :=
  ⟨verify,funVM⟩
where
  funVM := Machine.mk (fun i => if i = 15 then .word 6 else .empty) (core srv)

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
