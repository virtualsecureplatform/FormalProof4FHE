module
public import FormalProof4FHE.HasteBoots.HayateJointNoticePublished

@[expose] public section
/-! Announcement formats for single PBS rotation and switching.
These use the same packed message projections as the native readers. -/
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

def one16 : Fields (Spec.single16 g) where
  Intro := _
  Final := _
  introAt p := plain p.product
  finalAt p := gate p.gate
  early p q s l h := simple [] s p.product q.product l h
  late p q s l _ _ _ _ h := HayateDelivered.fused [] s p.gate q.gate l h

def one17 : Fields (Spec.single17 g) where
  Intro := _
  Final := _
  introAt p := plain p.product
  finalAt p := sums p.gate
  early p q s l h := simple [] s p.product q.product l h
  late p q s l _ _ _ _ h := prefix_gate [] s p.gate q.gate l h

def oneKey : Fields (Spec.singleSwitch g v) where
  Intro := _
  Final := _
  introAt p i := (p.input,plain p.product (i-8))
  finalAt p := product p.extract
  early p q s l h := by
    obtain ⟨same,proof⟩ := Prod.mk.inj h
    simp only [Spec.singleSwitch,startKey]
    apply both
    · intro _
      exact Prod.mk.injEq .. |>.mpr ⟨rfl,same⟩
    intro _
    apply simple []
    rw [List.length_drop]
    exact proof
  late p q s l _ _ _ _ h := multiple [] s p.extract q.extract l h

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
