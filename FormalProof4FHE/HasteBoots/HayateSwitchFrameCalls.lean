module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameRun

@[expose] public section
/-! The concrete slice, vector and iterator operations at the release
call sites. Calls use declaration numbers from the monomorphized crate.
The prepared weights accessor is evaluated from its own extracted body. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
variable {H : Type}

abbrev Reply (X H : Type) := Option (Cell X × Locals X H)

def accessor (x : Cell X) : Cell X :=
  let blank : Machine X Unit := ⟨fun _ => .empty, fun _ _ _ => none⟩
  let locals : Locals X Unit := ⟨fun i => if i = 1 then x else .empty,()⟩
  match blank.run values (.atBlock 0 locals) 1 with
  | .returned v _ => v
  | _ => .empty

theorem weight_slice (n : Nat) (get : Nat → Cell X) (tag : Cell X) :
    accessor (.pair (.vector n get) tag) = .vector n get := by rfl

def Locals.write (m : Locals X H) (i : Nat) (v : Cell X) :=
  {m with slots := m.slots.put i v}

def moveNext (m : Locals X H) (k : Nat) : Reply X H :=
  match m.slots k with
  | .iter n get i =>
    if i < n then some (.present (get i),m.write k (.iter n get (i+1)))
    else some (.absent,m)
  | _ => none

def push (m : Locals X H) (k : Nat) (v : Cell X) : Reply X H :=
  match m.slots k with
  | .vector n get => some (.empty,m.write k (.vector (n+1) (fun i => if i = n then v else get i)))
  | _ => none

def coreCalls (other : Calls X H) (id : Nat) (args : List (Cell X)) (m : Locals X H) :
    Reply X H :=
  match id, args with
  | 1,[.vector n get,.word i] | 18,[.vector n get,.word i]
  | 28,[.vector n get,.word i] | 50,[.vector n get,.word i] =>
    if i < n then some (get i,m) else none
  | 2,[v] | 14,[v] | 20,[v] | 33,[v] | 43,[v] | 47,[v] => some (v,m)
  | 3,[.vector n get] =>
    some (if n = 0 then .absent else .present (get (n-1)),m)
  | 4,[.data 1 get] => some (get 0,m)
  | 5,[.vector n _] | 7,[.vector n _] | 8,[.vector n _] | 9,[.vector n _]
  | 10,[.vector n _] | 19,[.vector n _] => some (.word n,m)
  | 6,[v] => some (accessor v,m)
  | 11,[.vector n get] | 42,[.vector n get] | 44,[.vector n get] =>
    some (.iter n get 0,m)
  | 12,[.iter n get 0,.vector k take] | 46,[.iter n get 0,.vector k take] =>
    some (.iter (min n k) (fun i => .pair (get i) (take i)) 0,m)
  | 13,[.iter n get 0] => some (.iter n (fun i => .pair (.word i) (get i)) 0,m)
  | 15,[.ptr p] | 45,[.ptr p] | 49,[.ptr p] => moveNext m p
  | 22,[.word n] => if n = 0 then none else some (.word n.log2,m)
  | 27,[.vector n get,.word i] => some (if i < n then .present (get i) else .absent,m)
  | 31,[] | 41,[] => some (.vector 0 (fun _ => .empty),m)
  | 53,[.ptr p,x] => push m p x
  | _,_ => other id args m

def machine (vm : Machine X H) : Machine X H :=
  ⟨vm.globals,coreCalls vm.call⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
