module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeUnbatched

@[expose] public section
/-! Batched layouts identify the active repetition and gate by
the challenge index. Inactive gates require no future messages. -/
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

def trials {r d n t m : ℕ} (xs : Stream) (o : Offset) (u : HayateProducts.Proof r d n t m) (i : ℕ) :=
  ∀ j : Fin 6, j.val*(n+2) ≤ i-1 → i-1 < (j.val+1)*(n+2) →
    Posted xs (o.shift n j.val) (u.proofs j) (i-1-j.val*(n+2))

def many16 : Layout (fused b g) where
  slot := 0
  registry := ⟨_,rotationPlan .fused b.gates b.bits⟩
  introAt _ xs := common xs start (HayatePackedRotation.product .fused b.size)
  finalAt c xs := readGates xs (start.shift 17 6) (HayatePackedReader.gate c)
  introSent p xs := trials xs start p.shared
  finalSent p xs i := ∀ j : Fin b.gates, j.val*37 ≤ i → i < (j.val+1)*37 →
    Posted xs ((start.shift 17 6).shift 17 j.val) (p.gates j).mono.messages (i-j.val*37-18)
  first {body z c xs} reg ys j := by
    erw [HayateReadProducts.shared _ _ _ body.shared]
    exact and_iff_right reg.prod
  last {body z c xs} reg ys j := by
    erw [HayateReadProducts.fused _ _ _ body.gates]
    exact ⟨fun h j lo hi => (h j lo hi).2.2,
      fun h j lo hi => ⟨(reg.late j).1,(reg.late j).2,h j lo hi⟩⟩
  middle reg := reg.read

def many17 : Layout (prefixed b g) where
  slot := 0
  registry := ⟨_,rotationPlan .prefixed b.gates b.bits⟩
  introAt _ xs := common xs start (HayatePackedRotation.product .prefixed b.size)
  finalAt c xs := readPrefix xs (start.shift 17 6) (HayatePackedReader.sums b.bits c)
  introSent p xs := trials xs start p.shared
  finalSent p xs i := Posted xs (start.shift 17 6) p.extra.mono.messages i
  first {body z c xs} reg ys j := by
    erw [HayateReadProducts.shared _ _ _ body.shared]
    exact and_iff_right reg.prod
  last {body z c xs} reg ys j := by
    erw [HayateReadProducts.sums _ _ _ body.extra]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨reg.mono,h⟩,reg.finalSum⟩⟩
  middle reg := reg.read

def manyKey (pre : Bool) : Layout (switching b g v) where
  slot := 1
  registry := ⟨_,switchingPlan v b.gates b.bits⟩
  introAt c xs i := both Prod.mk (some (fun j => HayatePackedSwitching.input j (c.handoff j)))
    (common xs (afterMain pre b.gates b.bits) (HayatePackedSwitching.product v b.size)
      (i-(HayateCollect.calls (List.replicate 8 false) b.gates).length))
  finalAt c xs := readKeys xs ((afterMain pre b.gates b.bits).shift 7 6) (HayatePackedReader.extract c)
  introSent p xs i := trials xs (afterMain pre b.gates b.bits) p.shared
    (i-(HayateCollect.calls (List.replicate 8 false) b.gates).length)
  finalSent p xs i := ∀ j : Fin b.gates, j.val*9 ≤ i → i < (j.val+1)*9 →
    Posted xs (((afterMain pre b.gates b.bits).shift 7 6).shift 7 j.val)
      (p.extracts j).messages (i-j.val*9)
  first {body z c xs} reg ys j := by
    erw [pair_eq,Option.some.injEq,HayateReadProducts.shared _ _ _ body.shared]
    exact ⟨fun h => h.2.2, fun h => ⟨reg.input,reg.prod,h⟩⟩
  last {body z c xs} reg ys j := by
    erw [HayateReadProducts.keys _ _ _ body.extracts]
    exact ⟨fun h j lo hi => (h j lo hi).2, fun h j lo hi => ⟨reg.late j,h j lo hi⟩⟩
  middle reg := reg.read

end Layout

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
