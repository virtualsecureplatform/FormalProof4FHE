module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredInitMachine

@[expose] public section
/-! Check transcript mode, both nonempty tests and the exact role remainder before requesting the canonical queries. -/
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

def atPc (a : Job X) (p : Cell X) (pc : Nat) : Site X (Cell X) := ⟨pc,live a p,p⟩

def opening (f : Hooks X) (a : Job X) (p : Cell X) :=
  f.classical p = true ∧ 0 < a.roots.len ∧ 0 < a.stages.len ∧ a.role % 2 = 0

theorem initial (h : opening f a p) : (run f).leads (entry a p) (atPc a p 17) := by
  have mode := Code.branch (c := run f) (s := entry a p) (condition := f.classical p)
    (yes := atPc a p 3) (no := ⟨4,[],p⟩) 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩) (fun _ => ⟨rfl,trivial⟩)
  have roots := Code.branch (c := run f) (s := atPc a p 3) (condition := decide (a.roots.len = 0))
    (yes := ⟨8,[],p⟩) (no := atPc a p 9) 2 (fun _ => rfl) (fun _ => ⟨rfl,trivial⟩) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  have stages := Code.branch (c := run f) (s := atPc a p 9) (condition := decide (a.stages.len = 0))
    (yes := ⟨12,[],p⟩) (no := atPc a p 13) 2 (fun _ => rfl) (fun _ => ⟨rfl,trivial⟩) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  have role := Code.branch (c := run f) (s := atPc a p 13) (condition := decide (a.role%2 ≠ 0))
    (yes := ⟨16,[],p⟩) (no := atPc a p 17) 2 (fun _ => rfl) (fun _ => ⟨rfl,trivial⟩) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact (mode.1 h.1).trans ((roots.2 (by simp [h.2.1.ne'])).trans
    ((stages.2 (by simp [h.2.2.1.ne'])).trans (role.2 (by simp [h.2.2.2]))))

theorem queries (has : f.canonical a.geometry a.stages.cell = ok qs.cell) :
    (run f).leads (atPc a p 17) (loop a p qs 0) := by
  let cut (x : Cell X) : Site X (Cell X) := ⟨19,(20,x)::(17,a.geometry)::live a p,p⟩
  have eq : (run f).leads (atPc a p 17) (cut (f.canonical a.geometry a.stages.cell)) :=
    Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  rw [has] at eq
  exact eq.trans (Code.path 5 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

end Init

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
