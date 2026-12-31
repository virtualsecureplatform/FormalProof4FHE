module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredClaim

@[expose] public section
/-! The final call passes the Some digest to finish with
the two distinct mutable borrows. None and finish errors exit through
the error variant, including all cleanup blocks on each path. -/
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

variable (srv : Service X H) (h : H) (p t d : Cell X)

theorem rejected :
    fails (program srv) ⟨140,afterOpening p t .absent,h⟩ :=
  err srv h _ _ 17 (fun _ => ⟨_,rfl⟩)

theorem finish :
    writes srv ⟨140,afterOpening p t (.present d),h⟩ 42 p [t,d] 145
      (fun x _ => [(0,x)]) :=
  writing 3 143 0 320 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => ⟨rfl,trivial⟩)

theorem finish_err {g : Nat → Cell X} :
    fails (program srv) ⟨145,[(0,.data 1 g)],h⟩ :=
  err srv h _ _ 10 (fun _ => ⟨_,rfl⟩)

theorem finish_ok (t : H) :
    (program srv).agrees ⟨145,[(0,.absent)],h⟩ .absent t (h = t) := by
  apply (Code.ends 10 (ans := .absent) (out := h) (fun _ => rfl)).change
  simp

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
