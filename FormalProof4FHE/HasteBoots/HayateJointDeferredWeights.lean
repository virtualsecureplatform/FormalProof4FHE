module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredLift

@[expose] public section
/-! Use the submitted round coefficients to verify the
BatchFold point, then use that exact point for the sparse weights. -/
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

def pointReturned (u : Ready X) (q : Statement X) (t r : Cell X) :=
  (168,r)::(61,q.gamma)::(62,q.support.cell)::(64,.word q.low)::u.live t

def atSum (u : Ready X) (t : Cell X) (z support : Slice X) (sum : Cell X) :=
  (166,z.cell)::(167,sum)::(62,support.cell)::u.live t

def weighted (u : Ready X) (t : Cell X) (z support : Slice X) (sum : Cell X) (weights : Slice X) :=
  (176,weights.cell)::atSum u t z support sum

variable (srv : Service X H) (u : Ready X) (h : H) (t : Cell X)

variable (q : Statement X) (z : Slice X) (sum : Cell X) (weights : Slice X)


theorem verify_point :
    writes srv ⟨76,pointState u q t,h⟩ 23 t [q.sum,u.a.rounds.cell] 81
      (fun r y => pointReturned u q y r) :=
  writing 0 76 168 12 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem sparse_weights :
    reads srv ⟨81,pointReturned u q t (.pair z.cell sum),h⟩ 26
      [u.a.geometry,u.a.stages.cell,u.b.queries.cell,q.gamma,z.cell,.word q.low,.word u.d]
      92 (fun x => (178,x)::atSum u t z q.support sum) :=
  reading 2 90 178 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem weights_err {g : Nat → Cell X} :
    fails (program srv) ⟨92,(178,.data 1 g)::atSum u t z q.support sum,h⟩ :=
  err srv h _ _ 16 (fun _ => ⟨_,rfl⟩)

theorem weights_ok :
    (program srv).leads ⟨92,(178,ok weights.cell)::atSum u t z q.support sum,h⟩
      ⟨99,weighted u t z q.support sum weights,h⟩ :=
  Code.path 3 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
