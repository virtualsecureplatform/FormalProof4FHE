module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredInitStages

@[expose] public section
/-! Trace both layout branches through the row-count construction. Plain mode checks the absent input. Lifted mode projects every physical count. -/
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

def configured (a : Job X) (inner supplied : Cell X) := {a with inner := inner, supplied := supplied}

theorem restore (x y : Cell X) (hx : a.inner = x) (hy : a.supplied = y) :
    configured a x y = a := by
  rw [←hx,←hy]
  rfl

def atCounts (a : Job X) (p : Cell X) (qs vs : Slice X) (l : Cell X) (cs : Slice X) :
    Site X (Cell X) :=
  ⟨89,(86,cs.cell)::(63,l)::registered a p qs vs,p⟩

def physical (l : Slice X) := array (project physicalCount) l.cell

theorem plain (mode : a.inner = .absent) (no : a.supplied = .absent) :
    (run f).leads ⟨47,registered a p qs vs,p⟩
      (atCounts a p qs vs .absent (ones a.roots.len)) := by
  rw [← restore a _ _ mode no]
  exact Code.path 8 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

def atLayouts (a : Job X) (p : Cell X) (qs vs : Slice X) (x : Cell X) :
    Site X (Cell X) := ⟨73,(72,x)::registered a p qs vs,p⟩

theorem lifted_call (n : Nat) (rest : Nat → Cell X)
    (mode : a.inner = lifted n rest) :
    (run f).leads ⟨47,registered a p qs vs,p⟩
      (atLayouts a p qs vs (f.layouts a.supplied a.roots.len (rest 2) qs.cell a.width)) := by
  rw [← restore a _ _ mode rfl]
  exact Code.path 4 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem counted (l : Slice X) :
    (run f).leads (atLayouts a p qs vs (ok l.cell))
      (atCounts a p qs vs (.present l.cell) (physical l)) := by
  refine Code.path 10 (fun _ => rfl) fun _ => ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  apply congrArg (Cell.data 1)
  funext j
  cases j <;> rfl

theorem lifted_counts (n : Nat) (rest : Nat → Cell X) (l : Slice X)
    (mode : a.inner = lifted n rest)
    (has : f.layouts a.supplied a.roots.len (rest 2) qs.cell a.width = ok l.cell) :
    (run f).leads ⟨47,registered a p qs vs,p⟩
      (atCounts a p qs vs (.present l.cell) (physical l)) := by
  have step := lifted_call f a p qs vs n rest mode
  rw [has] at step
  exact step.trans (counted f a p qs vs l)

end Init

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
