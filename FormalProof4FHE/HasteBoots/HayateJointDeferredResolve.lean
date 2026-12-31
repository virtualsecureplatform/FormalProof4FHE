module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredDimensions

@[expose] public section
/-! The directory is passed the caller's ordered roots
and the exact count vector that was checked for overflow. -/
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

variable (srv : Service X H) (a : Job X) (h : H) (p t : Cell X)
    (u : Initial X) (d : Nat)


theorem resolve :
    reads srv ⟨35,u.sized t d,h⟩ 11
      [u.a.directory,u.a.context,u.a.roots.cell,u.b.counts.cell] 39
      (fun x => (49,x)::u.sized t d) :=
  reading 1 37 49 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem resolve_err {g : Nat → Cell X} :
    fails (program srv) ⟨39,(49,.data 1 g)::u.sized t d,h⟩ :=
  err srv h _ _ 12 (fun _ => ⟨_,rfl⟩)

theorem resolved (v : Ready X) :
    (program srv).leads ⟨39,(49,ok v.groups.cell)::v.sized t v.d,h⟩
      ⟨45,v.live t,h⟩ :=
  Code.path 3 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
