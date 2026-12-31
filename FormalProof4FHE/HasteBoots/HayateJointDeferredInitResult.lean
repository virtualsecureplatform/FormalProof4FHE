module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredInitTranscript

@[expose] public section
/-! A normal begin returns exactly the prepared structure and the updated parent for every initial bank, conditional on the geometry helper results. -/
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

def shape (f : Hooks X) (a : Job X) (b : Info X) : Prop :=
  (a.inner = .absent ∧ a.supplied = .absent ∧ b.layouts = .absent ∧ b.counts = ones a.roots.len) ∨
  ∃ n rest l, a.inner = lifted n rest ∧
    f.layouts a.supplied a.roots.len (rest 2) b.queries.cell a.width = ok (Slice.cell l) ∧
    b.layouts = .present l.cell ∧ b.counts = physical l

structure Data (f : Hooks X) (a : Job X) (p : Cell X) (b : Info X) (t y : Cell X) : Prop where
  head : opening f a p
  queries : f.canonical a.geometry a.stages.cell = ok b.queries.cell
  valid : wellPlaced a
  registered : f.values a.stages.cell b.queries.cell a.width = ok b.values.cell
  branch : shape f a b
  explicit : mode a.supplied b.explicit
  transcript : f.start (arguments a p b.queries b.values) = (t,y)

variable {f a p} {b : Info X} {t y : Cell X}
variable (d : Data f a p b t y)
include d

theorem constructed :
    (run f).leads (entry a p) (atCounts a p b.queries b.values b.layouts b.counts) := by
  apply (preflight f a p b.queries b.values d.head d.queries d.valid d.registered).trans
  rcases d.branch with ⟨h,s,l,c⟩|⟨n,rest,ls,h,ok,l,c⟩
  · rw [l,c]
    exact plain f a p b.queries b.values h s
  rw [l,c]
  exact lifted_counts f a p _ _ n rest ls h ok

theorem output : (run f).agrees (entry a p) (ok (b.cell y)) t True :=
  (constructed d).agree ((started f a p _ _ _ _ _ _ d.transcript).agree
    ((flag f _ _ t y d.explicit).agree (pending f _ t y)))

theorem normal : (run f).normal (entry a p) = some (ok (b.cell y),t) :=
  Code.reached (output d)

theorem returns_iff (bank : Bank X) (x y' : Cell X) :
    (run f).attempts (entry a p) bank x y' ↔ x = ok (b.cell y) ∧ y' = t := by
  have run := (output d bank).mpr trivial
  exact ⟨fun h => Code.unique h run,fun ⟨hx,hy⟩ => hx.symm ▸ hy.symm ▸ run⟩

end Init

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
