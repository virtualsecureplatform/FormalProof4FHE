module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredInitEntry

@[expose] public section
/-! Step the mutable slice iterator by one. Exhaustion keeps the last cursor and yields the actual Option discriminant. -/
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

def takeAt (a : Job X) (p : Cell X) (qs : Slice X) (i : Nat) (x : Cell X) :
    Site X (Cell X) := ⟨35,(30,x)::(loop a p qs i).keep,p⟩

theorem advance_eq (i : Nat) (b : Bank X) :
    let m := (run f).before (loop a p qs i) b 0 32
    (run f).run (loop a p qs i) b 1 = resume 35 30
      (if i < a.stages.len then some (.present (a.stages.get i),
        m.write 29 (.iter a.stages.len a.stages.get (i+1))) else some (.absent,m)) := rfl

theorem take (i : Nat) (more : i < a.stages.len) :
    (run f).leads (loop a p qs i) (takeAt a p qs (i+1) (.present (a.stages.get i))) := by
  let m := fun b => (run f).before (loop a p qs i) b 0 32
  refine Code.hop 1 (m := fun b => ((m b).write 29
    (.iter a.stages.len a.stages.get (i+1))).write 30 (.present (a.stages.get i))) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  simpa only [ite_eq_left more] using! advance_eq f a p qs i b

theorem exhausted :
    (run f).leads (loop a p qs a.stages.len) ⟨36,checked a p qs,p⟩ := by
  have endp : (run f).leads (loop a p qs a.stages.len)
      (takeAt a p qs a.stages.len .absent) := by
    refine Code.hop 1 (m := fun b =>
      ((run f).before (loop a p qs a.stages.len) b 0 32).write 30 .absent) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    intro b
    simpa only [ite_eq_right (Nat.lt_irrefl _)] using! advance_eq f a p qs a.stages.len b
  exact endp.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

def atMask (a : Job X) (p : Cell X) (qs : Slice X) (i : Nat) (x : Cell X) :
    Site X (Cell X) := ⟨43,(38,x)::(loop a p qs i).keep,p⟩

theorem positions_call (i : Nat) (stage : Nat → Cell X) (ids : Slice X)
    (field : stage 0 = ids.cell) :
    (run f).leads (takeAt a p qs i (.present (.data 0 stage)))
      (atMask a p qs i (mask ids.cell a.roots.len)) := by
  let cut (x : Cell X) : Site X (Cell X) := ⟨39,(40,x)::(loop a p qs i).keep,p⟩
  have same : stage = fun j => if j = 0 then ids.cell else stage j := by
    funext j
    split
    · subst j
      exact field
    rfl
  rw [same]
  have eq : (run f).leads (takeAt a p qs i (.present (.data 0
      (fun j => if j = 0 then ids.cell else stage j)))) (cut ids.cell) :=
    Code.path 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact eq.trans (Code.path 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

end Init

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
