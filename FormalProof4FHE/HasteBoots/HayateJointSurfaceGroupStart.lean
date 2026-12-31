module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceGroupSizes

@[expose] public section
/-! The loop enumerates the early and late commitments in order and skips exactly the public key interval. -/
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

theorem size_le (h : a.ordered) : a.size ≤ a.trees.len := by
  obtain ⟨_,early,keys,late,_⟩ := h
  unfold size
  omega

theorem position_lt (h : a.ordered) (hs : s < a.size) : a.position s < a.trees.len := by
  obtain ⟨_,early,keys,late,_⟩ := h
  unfold size at hs
  unfold position
  split <;> omega

theorem entered (fit : a.trees.len < 2^64) (h : a.ordered) :
    code.leads (a.test 19) (a.step 0) := by
  have len : (a.early + a.late) % 2^64 = a.size :=
    Nat.mod_eq_of_lt ((a.size_le h).trans_lt fit)
  refine Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact congrArg Cell.word len

def inspect (pc : ℕ) : Point := ⟨pc,a.keep s,()⟩
def indexed (pc : ℕ) : Point := ⟨pc,(41,.word j)::a.keep s,()⟩

theorem loop_guard :
    code.split (a.step s) (decide (s < a.size) = true) (a.inspect s 21) (a.inspect s 22) :=
  Code.branch 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem ended : Yields (a.step a.size) True := by
  apply ((a.loop_guard a.size).2 (by simp)).agree
  refine (Code.ends (ans := .flag (decide (a.size = a.size))) (out := ()) 2
    (fun _ => rfl)).change ?_
  simp

theorem index_guard :
    code.split (a.inspect s 21) (decide (s < a.early) = true) (a.inspect s 23) (a.inspect s 24) :=
  Code.branch 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem selected (fit : a.trees.len < 2^64) (h : a.ordered) (hs : s < a.size) :
    code.leads (a.step s) (a.indexed s (a.position s) 26) := by
  apply ((a.loop_guard s).1 (decide_eq_true hs)).trans
  by_cases before : s < a.early
  · apply ((a.index_guard s).1 (decide_eq_true before)).trans
    rw [position,ite_eq_left before]
    exact Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  apply ((a.index_guard s).2 (by simpa using before)).trans
  have lt := a.position_lt s h hs
  rw [position,ite_eq_right before] at lt ⊢
  refine Code.path 1 (fun _ => rfl)
    (fun _ => ⟨rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact congrArg Cell.word (Nat.mod_eq_of_lt (lt.trans fit))

end Args

end Raw.Group

end Caller

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
