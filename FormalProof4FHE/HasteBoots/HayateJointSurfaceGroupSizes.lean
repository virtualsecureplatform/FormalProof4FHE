module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceGroupMachine

@[expose] public section
/-! All six size guards, including both wrapping subtractions, are necessary and sufficient to reach the loop. -/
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
namespace Args
variable (a : Args)

def diff (n k : ℕ) := (n+2^64-k) % 2^64

theorem positive :
    Requires (a.start) (¬decide (a.early = 0) = true) (a.test 4) :=
  check (pc := 3) 2 (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩) (fun _ => rfl)

theorem enough :
    Requires (a.test 4) (¬decide (a.early > a.trees.len) = true) (a.test 7) :=
  check (pc := 6) 1 (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩) (fun _ => rfl)

theorem keyFit :
    Requires (a.test 7) (¬decide (a.keys > diff a.trees.len a.early) = true) (a.test 9) :=
  check (pc := 8) 1 (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩) (fun _ => rfl)

theorem remaining :
    Requires (a.test 9) (¬decide (a.late ≠ diff (diff a.trees.len a.early) a.keys) = true) (a.test 11) :=
  check (pc := 10) 1 (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩) (fun _ => rfl)

theorem slotsFit :
    Requires (a.test 11) (¬decide (a.slots.len ≠ a.trees.len) = true) (a.test 15) :=
  check (pc := 14) 2 (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩) (fun _ => rfl)

theorem countsFit :
    Requires (a.test 15) (¬decide (a.counts.len ≠ a.trees.len) = true) (a.test 19) :=
  check (pc := 18) 2 (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩) (fun _ => rfl)

theorem lengths (fit : a.trees.len < 2^64) : Requires a.start a.ordered (a.test 19) := by
  apply (a.positive.trans (a.enough.trans (a.keyFit.trans (a.remaining.trans
    (a.slotsFit.trans a.countsFit))))).change
  have sub {x y : ℕ} (bound : x < 2^64) (le : y ≤ x) : diff x y = x-y := by
    rw [diff,show x + 2^64 - y = (x-y)+2^64 by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : x-y < 2^64)]
  simp only [decide_eq_true_eq,not_not,not_lt,gt_iff_lt,ordered]
  by_cases he : a.early ≤ a.trees.len
  · rw [sub fit he]
    by_cases hk : a.keys ≤ a.trees.len - a.early
    · rw [sub (by omega : a.trees.len - a.early < 2^64) hk]
      simp [Nat.pos_iff_ne_zero]
    simp [hk]
  simp [he]

end Args

end Raw.Group

end Caller

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
