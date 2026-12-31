module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredInitNext

@[expose] public section
/-! All stages pass through the position guard before registered_values. An invalid position list takes the residual return. -/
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

variable (f : Hooks X) (a : Job X) (p : Cell X) (qs vs : Slice X)

def wellPlaced (a : Job X) :=
  ∀ i : Fin a.stages.len, ∃ (stage : Nat → Cell X) (ids : Slice X),
    a.stages.get i = .data 0 stage ∧ stage 0 = ids.cell ∧ positions ids.cell a.roots.len

theorem position_error (i : Nat) :
    (run f).agrees (atMask a p qs i .absent) error p True :=
  (Code.ends 9 (fun _ => rfl)).change (by simp [error,Cell.present])

theorem checked_one (h : wellPlaced a) (i : Nat) (more : i < a.stages.len) :
    (run f).leads (loop a p qs i) (loop a p qs (i+1)) := by
  obtain ⟨stage,ids,read,field,pass⟩ := h ⟨i,more⟩
  have first := take f a p qs i more
  rw [read] at first
  have step := positions_call f a p qs (i+1) stage ids field
  rw [mask_some pass] at step
  exact first.trans (step.trans (Code.path 6 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)))

theorem checked_all (h : wellPlaced a) (i : Nat) (le : i ≤ a.stages.len) :
    (run f).leads (loop a p qs 0) (loop a p qs i) := by
  induction i with
  | zero => exact Code.path 0 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  | succ i ih => exact (ih (by omega)).trans (checked_one f a p qs h i le)

def registered (a : Job X) (p : Cell X) (qs vs : Slice X) :=
  (50,vs.cell)::checked a p qs

theorem values (has : f.values a.stages.cell qs.cell a.width = ok vs.cell) :
    (run f).leads ⟨36,checked a p qs,p⟩ ⟨47,registered a p qs vs,p⟩ := by
  let cut (x : Cell X) : Site X (Cell X) := ⟨40,(52,x)::checked a p qs,p⟩
  have eq : (run f).leads ⟨36,checked a p qs,p⟩
      (cut (f.values a.stages.cell qs.cell a.width)) := Code.path 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  rw [has] at eq
  exact eq.trans (Code.path 3 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

theorem preflight (h : opening f a p) (has : f.canonical a.geometry a.stages.cell = ok qs.cell)
    (valid : wellPlaced a) (given : f.values a.stages.cell qs.cell a.width = ok vs.cell) :
    (run f).leads (entry a p) ⟨47,registered a p qs vs,p⟩ :=
  (initial f a p h).trans ((queries f a p qs has).trans
    ((checked_all f a p qs valid a.stages.len le_rfl).trans
      ((exhausted f a p qs).trans (values f a p qs vs given))))

end Init

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
