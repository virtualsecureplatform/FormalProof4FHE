module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredInitMap

@[expose] public section
/-! Machine for Parameters::begin. The three fallible geometry helpers return Result. The transcript call updates the borrowed parent and returns the child separately. -/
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

namespace Init

structure Hooks (X : Type) where
  classical : Cell X → Bool
  canonical : Cell X → Cell X → Cell X
  values : Cell X → Cell X → Nat → Cell X
  layouts : Cell X → Nat → Cell X → Cell X → Nat → Cell X
  start : List (Cell X) → Cell X × Cell X

def ones (n : Nat) : Slice X := ofList Cell.word (List.replicate n 1)

def advance (m : Locals X (Cell X)) (p : Nat) (r : Cell X × Cell X) :
    Reply X (Cell X) := some (r.2,{m.write p r.1 with state := r.1})

def core (f : Hooks X) (id : Nat) (args : List (Cell X)) (m : Locals X (Cell X)) :
    Reply X (Cell X) :=
  match id,args with
  | 47,[x] => some (.flag (f.classical x),m)
  | 48,[.vector n _] | 49,[.vector n _] => some (.flag (decide (n = 0)),m)
  | 50,[g,st] => some (f.canonical g st,m)
  | 51,[x] | 21,[x] | 59,[x] | 62,[x] => some (x,m)
  | 52,[_] => some (error,m)
  | 53,[.vector n get] | 64,[.vector n get] | 66,[.vector n get] =>
    some (.iter n get 0,m)
  | 54,[.ptr p] => moveNext m p
  | 5,[x] | 14,[x] | 15,[x] | 17,[x] | 70,[x] | 72,[x] => some (x,m)
  | 55,[st,qs,.word n] => some (f.values st qs n,m)
  | 56,[.vector n _] => some (.word n,m)
  | 57,[ids,.word n] => some (mask ids n,m)
  | 58,[.data 1 get,_] => some (ok (get 0),m)
  | 58,[.data 0 _,_] => some (error,m)
  | 60,[.data variant _] => some (.flag (decide (variant = 1)),m)
  | 61,[s,.word n,r,qs,.word w] => some (f.layouts s n r qs w,m)
  | 63,[.word 1,.word n] => some ((ones n).cell,m)
  | 65,[.iter n get 0,_] => some ((array (project physicalCount) (.vector n get)).cell,m)
  | 68,[.iter n get 0,_] => some ((array (project rootAt) (.vector n get)).cell,m)
  | 67,[x] | 69,[x] => some (x,m)
  | 71,[st] => some ((columns 0 st).cell,m)
  | 73,[g,.ptr p,ids,tables,qs,vs,ctx] =>
    advance m p (f.start [g,m.slots p,ids,tables,qs,vs,ctx])
  | _,_ => none

def run (f : Hooks X) : Code X (Cell X) :=
  ⟨Library.beginDeferred,Machine.mk (fun _ => .empty) (core f)⟩

def live (a : Job X) (p : Cell X) : Live X :=
  [(1,a.params),(2,.ptr 151),(3,a.roots.cell),(4,a.stages.cell),(5,a.supplied),(151,p)]

def entry (a : Job X) (p : Cell X) : Site X (Cell X) := ⟨0,live a p,p⟩

def checked (a : Job X) (p : Cell X) (qs : Slice X) :=
  (17,a.geometry)::(18,qs.cell)::live a p

def loop (a : Job X) (p : Cell X) (qs : Slice X) (i : Nat) : Site X (Cell X) :=
  ⟨32,(29,.iter a.stages.len a.stages.get i)::checked a p qs,p⟩

end Init

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
