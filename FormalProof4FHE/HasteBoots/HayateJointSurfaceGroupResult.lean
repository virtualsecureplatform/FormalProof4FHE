module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceGroupStep

@[expose] public section
/-! Turn the bounded scan into a characterization of normal Boolean success for arbitrary lengths and descriptor contents. -/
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

open WhirMultiProof (Descriptor)
variable (d : ℕ → Descriptor)

def rest := ∀ k, s ≤ k → k < a.size → a.matchesAt k d

theorem rest_step (hs : s < a.size) : a.rest s d ↔ a.matchesAt s d ∧ a.rest (s+1) d := by
  constructor
  · intro every
    exact ⟨every s le_rfl hs,fun k lo => every k (by omega)⟩
  rintro ⟨now,later⟩ k lo hi
  by_cases eq : k = s
  · exact eq.symm ▸ now
  exact later k (by omega) hi

theorem scan (fit : a.trees.len < 2^64) (h : a.ordered)
    (ok : a.Loaded d) (le : s ≤ a.size) : Yields (a.step s) (a.rest s d) := by
  induction le using Nat.decreasingInduction with
  | self =>
    apply Code.agrees.change a.ended
    exact iff_of_true trivial (fun _ l u => False.elim (Nat.not_le.mpr u l))
  | of_succ k lt ih =>
    rw [a.rest_step k d lt]
    exact (a.iteration k d fit h lt ok).yields (fun _ => ih)

theorem passed (fit : a.trees.len < 2^64) (ok : a.Loaded d) :
    code.normal a.start = some (.flag true,()) ↔
      a.ordered ∧ ∀ i < a.size, a.matchesAt i d := by
  have h := (a.lengths fit).yields (fun len =>
    (a.entered fit len).agree (a.scan 0 d fit len ok (Nat.zero_le _)))
  rw [Code.normal_iff,h]
  simp [rest]

end Args

end Raw.Group

end Caller

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
