module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeSingle

@[expose] public section
/-! Announcement formats for shared products, per-gate
residuals and the prefixed final sum in the batched PBS circuits. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateProfiles (Tape)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateGkr (Output)
open HayateHistory (Page)
open HayateBranches (announced)
open NativeBatch.Engine.Context (before circuit ReaderConfig)
open Joint.Early (Header Display)
open Circuit Circuit.Replay
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Notice
variable {i : Fin 6} {k : ℕ} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {a : Setup}

open HayateLocations (Version)
variable (b : HayateNative.Batch) (g : ℕ) (v : Version)
open HayateDelivered

def fused : Fields (Spec.fused b g) where
  Intro := _
  Final := _
  introAt p := shared p.shared
  finalAt p := each 37 (fun i => gate (p.gates i))
  early p q s l h := repeated s p.shared q.shared l h
  late p q s l x y z w h := by
    simp only [Spec.fused,last16]
    apply HayateDelivered.sequence
    intro i lo hi
    exact HayateDelivered.fused [] s (p.gates i) (q.gates i) _ (atIndex h i lo hi)

def prefixed : Fields (Spec.prefixed b g) where
  Intro := _
  Final := _
  introAt p := shared p.shared
  finalAt p := sums p.extra
  early p q s l h := repeated s p.shared q.shared l h
  late p q s l _ _ _ _ h := prefix_gate [] s p.extra q.extra l h

def switching : Fields (Spec.switching b g v) where
  Intro := _
  Final := _
  introAt p i :=
    (p.input,shared p.shared (i - (HayateCollect.calls (List.replicate 8 false) b.gates).length))
  finalAt p := each 9 (fun i => product (p.extracts i))
  early p q s l h := by
    obtain ⟨same,proof⟩ := Prod.mk.inj h
    simp only [Spec.switching,firstKey]
    apply both
    · intro _
      apply HayateDelivered.sequence
      intro i _ _
      exact Prod.mk.injEq .. |>.mpr ⟨rfl,congrFun same i⟩
    intro _
    apply repeated
    rw [List.length_drop]
    exact proof
  late p q s l x y z w h := by
    simp only [Spec.switching,lastKey]
    apply HayateDelivered.sequence
    intro i lo hi
    exact multiple [] s (p.extracts i) (q.extracts i) _ (atIndex h i lo hi)

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
