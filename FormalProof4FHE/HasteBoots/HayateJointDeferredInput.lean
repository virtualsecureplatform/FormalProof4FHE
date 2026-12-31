module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredFlow

@[expose] public section
/-! Live locals of the BatchFold entry and the values
returned by begin. Slot 320 models the caller's mutable transcript
and lies outside the 320 local slots of the verifier. -/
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

structure Job (X : Type) where
  logical : Nat
  width : Nat
  inner : Cell X
  geo : Nat → Cell X
  code : X
  context : Cell X
  role : Nat
  roots : Slice X
  stages : Slice X
  supplied : Cell X
  directory : Cell X
  physical : Slice X
  rounds : Slice X
  targets : Slice X
  auth : Cell X

structure Info (X : Type) where
  queries : Slice X
  values : Slice X
  layouts : Cell X
  explicit : Bool
  counts : Slice X

namespace Job
variable (a : Job X)

def geometry : Cell X := .data 0 fun
  | 0 => .word a.logical
  | 1 => .word a.width
  | 7 => a.inner
  | i => a.geo i

def params : Cell X := .data 0 fun
  | 0 => a.geometry
  | 1 => .custom a.code
  | 2 => a.context
  | 3 => .word a.role
  | _ => .empty

def fields : Nat → Cell X
  | 0 => a.directory
  | 1 => a.physical.cell
  | 2 => a.rounds.cell
  | 3 => a.targets.cell
  | 4 => a.auth
  | _ => .empty

def proof : Cell X := .data 0 a.fields

def main (p : Cell X) : Live X :=
  [(1,a.params),(2,.ptr 320),(3,a.roots.cell),(4,a.stages.cell),(6,a.proof),(320,p)]

def entry (p : Cell X) (s : H) : Site X H := ⟨0,(5,a.supplied)::a.main p,s⟩

end Job

def Info.cell (b : Info X) (t : Cell X) : Cell X := .data 0 fun
  | 0 => b.queries.cell
  | 1 => b.values.cell
  | 2 => b.layouts
  | 3 => .flag b.explicit
  | 4 => b.counts.cell
  | 5 => t
  | _ => .empty

structure Initial (X : Type) where
  a : Job X
  b : Info X
  parent : Cell X

namespace Initial
variable (u : Initial X)

def prepared (t : Cell X) : Live X :=
  (7,u.b.queries.cell)::(8,u.b.values.cell)::(9,u.b.layouts)::(10,.flag u.b.explicit)::
  (11,u.b.counts.cell)::(12,t)::u.a.main u.parent

def sized (t : Cell X) (d : Nat) : Live X :=
  (25,u.a.geometry)::(26,.word d)::u.prepared t

def total := count u.b.counts.len u.b.counts.get

def testing (t : Cell X) (d : Nat) : Live X :=
  (29,u.total)::u.sized t d

def loaded (t : Cell X) (d : Nat) (groups : Slice X) : Live X :=
  (47,groups.cell)::u.sized t d

end Initial

structure Ready (X : Type) extends Initial X where
  d : Nat
  groups : Slice X

def Ready.live (a : Ready X) (t : Cell X) : Live X := a.loaded t a.d a.groups

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
