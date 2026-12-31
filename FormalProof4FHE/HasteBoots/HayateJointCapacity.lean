module
public import FormalProof4FHE.HasteBoots.HayateJointBytePQ

@[expose] public section
/-! Concrete joint width limits for the shared and single PBS paths.
These are physical row counts per opening. Key switching and rotation
use separate buffers. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace ByteOracle
open Circuit.Replay (Spec)
variable (b : HayateNative.Batch) (g : ℕ) (v : HayateLocations.Version)

theorem capacity :
    ((Spec.fused b g).r ≤ 1024 ↔ b.gates ≤ 14) ∧
    ((Spec.prefixed b g).r ≤ 1024 ↔ b.gates ≤ 15) ∧
    ((Spec.switching b g v).r ≤ 1024 ↔ b.gates ≤ 38) := by
  change (66 * b.gates + 96 ≤ 1024 ↔ _) ∧ (60 * b.gates + 96 ≤ 1024 ↔ _) ∧
    (26 * b.gates + 13 ≤ 1024 ↔ _)
  omega

theorem benchmarks :
    (Spec.single16 g).r = 162 ∧ (Spec.single17 g).r = 156 ∧
    (Spec.singleSwitch g v).r = 39 ∧
    (b.gates = 2 → (Spec.fused b g).r = 228 ∧ (Spec.prefixed b g).r = 216 ∧
      (Spec.switching b g v).r = 65) ∧
    (b.gates = 4 → (Spec.fused b g).r = 360 ∧ (Spec.prefixed b g).r = 336 ∧
      (Spec.switching b g v).r = 117) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  all_goals
    intro h
    dsimp only [Spec.fused,Spec.prefixed,Spec.switching,HayateNative.Batch.rows16,
      HayateNative.Batch.rows17,HayateNative.Batch.keyRows]
    rw [h]
    decide

end ByteOracle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
