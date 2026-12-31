module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceGroupWords

@[expose] public section
/-! Kernel reduction for one complete scan iteration, from the early or late index to the next slot, with every break edge accounted for. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateSwitch.Source HayateRustUllbc
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace Caller
open NativeBatch.Engine
open NativeRootMessage (Digest)
namespace Raw.Group
theorem enter {s t u : Point} {P : Prop} (go : code.leads s t) (next : Requires t P u) :
    Requires s P u := ⟨fun p => go.trans (next.1 p),fun bad => go.agree (next.2 bad)⟩

open WhirMultiProof (Descriptor)
namespace Args
variable (a : Args) (s j : ℕ) (d : ℕ → Descriptor)

structure Loaded : Prop where
  trees : ∀ i, i < a.trees.len → a.trees.get i = bytes64 (d i).tree
  slots : ∀ i, i < a.slots.len → a.slots.get i = .word (d i).slot.val
  counts : ∀ i, i < a.counts.len → a.counts.get i = .word (d i).count.val

def matchesAt :=
  let k := d (a.position s)
  k.tree = (d 0).tree ∧ k.slot.val = s ∧ k.count.val = a.size

theorem advance (fit : a.trees.len < 2^64) (h : a.ordered) (hs : s < a.size) :
    code.leads (a.indexed s j 43) (a.step (s+1)) := by
  have bound := (Nat.succ_le_of_lt hs).trans (a.size_le h)
  refine Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact congrArg Cell.word (Nat.mod_eq_of_lt (bound.trans_lt fit))

theorem iteration (fit : a.trees.len < 2^64) (h : a.ordered) (hs : s < a.size)
    (ok : a.Loaded d) : Requires (a.step s) (a.matchesAt s d) (a.step (s+1)) := by
  let idx := a.position s
  have lt := a.position_lt s h hs
  have go := (a.selected s fit h hs).trans ((a.tree_lt s idx lt).trans
    ((a.reference_lt s idx lt).trans (a.equality s idx lt _ _ (ok.trees idx lt)
      (ok.trees 0 (Nat.zero_lt_of_lt lt)))))
  have ls : idx < a.slots.len := h.2.2.2.2.1.symm ▸ lt
  have lc : idx < a.counts.len := h.2.2.2.2.2.symm ▸ lt
  have digest := (a.same s idx hs (decide ((d idx).tree = (d 0).tree))).change (iff_of_eq decide_eq_true_eq)
  have slot := enter (a.slots_lt s idx ls) (a.slots_read s idx hs ls (ok.slots idx ls))
  have count := enter (a.counts_lt s idx lc) (a.counts_read s idx hs lc (ok.counts idx lc))
  have test := enter go (digest.trans (slot.trans count))
  exact ⟨fun pass => (test.1 pass).trans (a.advance s idx fit h hs),test.2⟩

end Args

end Raw.Group

end Caller

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
