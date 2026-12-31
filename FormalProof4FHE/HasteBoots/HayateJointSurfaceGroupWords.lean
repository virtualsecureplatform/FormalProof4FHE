module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceGroupTrees

@[expose] public section
/-! The two u32 to usize casts preserve the slot and count. A mismatch takes the break edge before incrementing the cursor. -/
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
variable (a : Args) (s j : ℕ)

theorem validated {pc bad good k : ℕ} {z : Point} {x y : ℕ} (hs : s < a.size)
    (run : ∀ b, code.run z b 1 = code.vm.finish (code.before z b 0 pc)
      (.bool (.move (.slot k 1848)) bad good))
    (test : ∀ b, (code.before z b 0 pc).slots k = .flag (decide (x ≠ y)))
    (ok : ∀ b, (a.indexed s j good).holds (code.before z b 0 pc))
    (fail : ∀ b, code.run (a.inspect s bad) b 3 =
      .returned (.flag (decide (s = a.size))) ()) :
    Requires z (x = y) (a.indexed s j good) := by
  have br (b) : code.run z b 1 =
      .atBlock (if decide (x ≠ y) then bad else good) (code.before z b 0 pc) := by
    rw [run]
    simp only [Machine.finish,Bank.operand,Bank.view,test]
  constructor
  · intro eq
    exact Code.hop 1 (fun b => by simpa only [eq,ne_eq,not_true_eq_false,decide_false,
      Bool.false_eq_true,ite_false] using! br b) ok
  intro diff
  have no : code.leads z (a.inspect s bad) := by
    refine Code.hop 1 (m := fun b => code.before z b 0 pc) ?_ (fun b => ⟨(ok b).1,(ok b).2.2⟩)
    intro b
    simpa only [decide_eq_true diff,ite_true] using! br b
  exact no.agree (a.failed_at s hs fail)

theorem slots_lt (lt : j < a.slots.len) :
    code.leads (a.indexed s j 33) (a.checking s j 36 59) := by
  let m := fun b => code.before (a.indexed s j 33) b 0 33
  refine Code.hop 1 (m := m) ?_
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  change (if decide (j < a.slots.len) then Progress.atBlock 36 (m b) else .stopped) = _
  rw [ite_eq_left (decide_eq_true lt)]
  rfl

theorem slots_read (hs : s < a.size) (lt : j < a.slots.len) {x : ℕ} (at_j : a.slots.get j = .word x) :
    Requires (a.checking s j 36 59) (x = s) (a.indexed s j 39) := by
  refine a.validated s j (pc := 36) (bad := 38) (k := 56) hs (fun _ => rfl) ?_
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩) (fun _ => rfl)
  intro b
  change Cell.binary .ne (if j < a.slots.len then a.slots.get j else .empty) (.word s) = _
  rw [ite_eq_left lt,at_j]
  rfl

theorem counts_lt (lt : j < a.counts.len) :
    code.leads (a.indexed s j 39) (a.checking s j 41 66) := by
  let m := fun b => code.before (a.indexed s j 39) b 0 39
  refine Code.hop 1 (m := m) ?_
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  change (if decide (j < a.counts.len) then Progress.atBlock 41 (m b) else .stopped) = _
  rw [ite_eq_left (decide_eq_true lt)]
  rfl

theorem counts_read (hs : s < a.size) (lt : j < a.counts.len) {x : ℕ} (at_j : a.counts.get j = .word x) :
    Requires (a.checking s j 41 66) (x = a.size) (a.indexed s j 43) := by
  refine a.validated s j (pc := 41) (bad := 42) (k := 63) hs (fun _ => rfl) ?_
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩) (fun _ => rfl)
  intro b
  change Cell.binary .ne (if j < a.counts.len then a.counts.get j else .empty) (.word a.size) = _
  rw [ite_eq_left lt,at_j]
  rfl

end Args

end Raw.Group

end Caller

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
