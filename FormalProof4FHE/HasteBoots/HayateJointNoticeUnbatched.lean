module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeLayout

@[expose] public section
/-! The single-gate layouts derive all static product and final
source maps from the same statement and handoff. -/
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

open HayatePayload (Stream parent child)
open HayateReadPhases (Registry mid middle)
open HayateMultiplicity (Provided)
open HayateGkrMessages (Sent)
variable {f : Fields task}
open HayatePayload (atSlot)
open HayateRepresentable (serial mapped taken)
open HayateReadProducts (start afterMain one common readGate readPrefix readProduct readKeys readGates)
open HayatePackedMessages (Offset Posted)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateMessageRead (both pair_eq)
open HayateLocations (Version)

variable (b : HayateNative.Batch) (g : ℕ) (v : Version)

namespace Layout

def single16 : Layout (one16 g) where
  slot := 0
  registry := ⟨_,rotationPlan .fused 1 0⟩
  introAt _ xs := one xs start (HayatePackedRotation.product .fused (k := 0) (by decide))
  finalAt c xs := readGate xs (start.shift 17 1) (HayatePackedReader.gate c 0)
  introSent p xs i := Posted xs start p.product.proof i
  finalSent p xs i := Posted xs (start.shift 17 1) p.gate.mono.messages (i-18)
  first {body z c xs} reg ys j := by
    erw [HayateReadProducts.plain _ _ _ body.product]
    exact and_iff_right reg.prod
  last {body z c xs} reg ys j := by
    erw [HayateReadProducts.gate _ _ _ body.gate]
    exact ⟨fun h => h.2.2, fun h => ⟨reg.tests,reg.mono,h⟩⟩
  middle reg := reg.read

def single17 : Layout (one17 g) where
  slot := 0
  registry := ⟨_,rotationPlan .prefixed 1 0⟩
  introAt _ xs := one xs start (HayatePackedRotation.product .prefixed (k := 0) (by decide))
  finalAt c xs := readPrefix xs (start.shift 17 1) (HayatePackedReader.sums 0 c)
  introSent p xs i := Posted xs start p.product.proof i
  finalSent p xs i := Posted xs (start.shift 17 1) p.gate.mono.messages i
  first {body z c xs} reg ys j := by
    erw [HayateReadProducts.plain _ _ _ body.product]
    exact and_iff_right reg.prod
  last {body z c xs} reg ys j := by
    erw [HayateReadProducts.sums _ _ _ body.gate]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨reg.mono,h⟩,reg.finalSum⟩⟩
  middle reg := reg.read

def singleKey (pre : Bool) : Layout (oneKey g v) where
  slot := 1
  registry := ⟨_,switchingPlan v 1 0⟩
  introAt c xs i := both Prod.mk (some (HayatePackedSwitching.input (0 : Fin 1) (c.handoff 0)))
    (one xs (afterMain pre 1 0) (HayatePackedSwitching.product v (k := 0) (by decide)) (i-8))
  finalAt c xs := readProduct xs ((afterMain pre 1 0).shift 7 1) (HayatePackedReader.extract c 0)
  introSent p xs i := Posted xs (afterMain pre 1 0) p.product.proof (i-8)
  finalSent p xs i := Posted xs ((afterMain pre 1 0).shift 7 1) p.extract.messages i
  first {body z c xs} reg ys j := by
    erw [pair_eq,Option.some.injEq,HayateReadProducts.plain _ _ _ body.product]
    exact ⟨fun h => h.2.2, fun h => ⟨reg.input,reg.prod,h⟩⟩
  last {body z c xs} reg ys j := by
    erw [HayateReadProducts.product _ _ _ body.extract]
    exact and_iff_right reg.late
  middle reg := reg.read

end Layout

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
