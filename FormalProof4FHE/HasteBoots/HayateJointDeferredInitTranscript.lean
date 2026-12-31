module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredInitLayouts

@[expose] public section
/-! The child transcript receives the dereferenced root IDs and the index sets in stage order, together with all canonical queries, registered values and context. -/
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

def treeIds (a : Job X) := array (project rootAt) a.roots.cell
def indexSets (a : Job X) := columns 0 a.stages.cell

def arguments (a : Job X) (p : Cell X) (qs vs : Slice X) :=
  [a.geometry,p,(treeIds a).cell,(indexSets a).cell,qs.cell,vs.cell,a.context]

def returned (s : Cell X) (qs vs : Slice X) (l : Cell X) (cs : Slice X)
    (t y : Cell X) : Site X (Cell X) :=
  ⟨108,[(5,s),(18,qs.cell),(50,vs.cell),(63,l),(86,cs.cell),(103,y),(151,t)],t⟩

theorem started (l : Cell X) (cs : Slice X) (t y : Cell X)
    (call : f.start (arguments a p qs vs) = (t,y)) :
    (run f).leads (atCounts a p qs vs l cs)
      (returned a.supplied qs vs l cs t y) := by
  let out := f.start (arguments a p qs vs)
  have path : (run f).leads (atCounts a p qs vs l cs)
      (returned a.supplied qs vs l cs out.1 out.2) :=
    Code.path 9 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  unfold out at path
  rw [call] at path
  exact path

def sealed (b : Info X) (t y : Cell X) : Site X (Cell X) :=
  ⟨112,[(126,b.queries.cell),(127,b.values.cell),(128,b.layouts),
    (129,.flag b.explicit),(86,b.counts.cell),(103,y),(151,t)],t⟩

def mode (x : Cell X) (e : Bool) :=
  ∃ (k : Nat) (fields : Nat → Cell X), x = .data k fields ∧ decide (k = 1) = e

theorem flag (s : Cell X) (b : Info X) (t y : Cell X) (isSome : mode s b.explicit) :
    (run f).leads (returned s b.queries b.values b.layouts b.counts t y) (sealed b t y) := by
  obtain ⟨k,fields,rfl,eq⟩ := isSome
  refine Code.path 2 (fun _ => rfl) fun _ => ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
  exact congrArg Cell.flag eq

theorem pending (b : Info X) (t y : Cell X) :
    (run f).agrees (sealed b t y) (ok (b.cell y)) t True := by
  refine (Code.ends (ans := ok (b.cell y)) (out := t) 2 ?_).change (by simp)
  intro bank
  apply congrArg (fun x => Progress.returned x t)
  apply congrArg (Cell.data 0)
  funext i
  cases i with
  | succ i => rfl
  | zero =>
    apply congrArg (Cell.data 0)
    funext j
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl

end Init

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
