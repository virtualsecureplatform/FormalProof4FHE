module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceGroupStart

@[expose] public section
/-! Validate the two digest indices and run the exact call to the digest comparison before inspecting the small integer columns. -/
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

def checking (pc ix : ℕ) : Point :=
  ⟨pc,(ix,.word j)::(41,.word j)::a.keep s,()⟩
def reading : Point :=
  ⟨30,(53,.word 0)::(48,a.trees.get j)::(41,.word j)::a.keep s,()⟩
def compared (f : Bool) : Point :=
  ⟨32,(47,.flag f)::(41,.word j)::a.keep s,()⟩

theorem tree_lt (lt : j < a.trees.len) :
    code.leads (a.indexed s j 26) (a.checking s j 28 49) := by
  let m := fun b => code.before (a.indexed s j 26) b 0 26
  refine Code.hop 1 (m := m) ?_
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  change (if decide (j < a.trees.len) then Progress.atBlock 28 (m b) else .stopped) = _
  rw [ite_eq_left (decide_eq_true lt)]
  rfl

theorem reference_lt (lt : j < a.trees.len) :
    code.leads (a.checking s j 28 49) (a.reading s j) := by
  let m := fun b => code.before (a.checking s j 28 49) b 0 28
  refine Code.hop 1 (m := m) ?_
    (fun _ => ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  · intro b
    change (if decide (0 < a.trees.len) then Progress.atBlock 30 (m b) else .stopped) = _
    rw [ite_eq_left (decide_eq_true (Nat.zero_lt_of_lt lt))]
    rfl
  exact ite_eq_left lt

theorem equality (lt : j < a.trees.len) (x y : Digest)
    (lhs : a.trees.get j = bytes64 x) (rhs : a.trees.get 0 = bytes64 y) :
    code.leads (a.reading s j) (a.compared s j (decide (x = y))) := by
  let m := fun b => code.before (a.reading s j) b 0 30
  refine Code.hop 1 (m := fun b => (m b).write 47 (.flag (decide (x = y)))) ?_
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  refine Code.call (id := 880) (args := [bytes64 x,bytes64 y]) 0 30 rfl ?_ rfl
  have eq : (if 0 < a.trees.len then a.trees.get 0 else .empty) = bytes64 y :=
    (ite_eq_left (Nat.zero_lt_of_lt lt)).trans rhs
  rw [← lhs,← eq]
  rfl

theorem failed_at {pc : ℕ} (hs : s < a.size)
    (go : ∀ b, code.run (a.inspect s pc) b 3 =
      .returned (.flag (decide (s = a.size))) ()) : Yields (a.inspect s pc) False :=
  (Code.ends 3 go).change (by simp [Nat.ne_of_lt hs])

theorem same (hs : s < a.size) (f : Bool) :
    Requires (a.compared s j f) (f = true) (a.indexed s j 33) := by
  have br : code.split (a.compared s j f) (f = true) (a.indexed s j 33) (a.inspect s 34) :=
    Code.branch 1 (fun _ => rfl)
      (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
      (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact ⟨br.1,fun h => (br.2 h).agree (a.failed_at s hs (fun _ => rfl))⟩

end Args

end Raw.Group

end Caller

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
