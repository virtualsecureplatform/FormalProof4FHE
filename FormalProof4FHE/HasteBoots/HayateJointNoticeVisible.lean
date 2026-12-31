module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeBatched

@[expose] public section
/-! Reconstruct each front panel from a visible header and the
published byte frames. Only the past part of the challenge tape is used. -/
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

open NativeBatch.Engine (Context)
open Joint.ByteOracle (Outer outer Hash enc)
open Joint.ByteOracle.Xof (receipt response)
open InputIndexedOracle (World)
open Joint.ByteOracle.Xof.Deferred (Request load messages)
open WhirTableSlots (Tables)
variable {L : ℕ} {off : ℕ} {cfg : NativeBatch.Manifest.Config}
    {source : Parser.Source k} {previous : Fin task.schedule.length →
      (Outer L → HayateProfiles.Tape) → Outer L → K}
    {body : task.P} {draw : Fin task.schedule.length → Outer L}
    {claim : Statement k} {xs : Stream}

namespace Layout
variable (p : Layout f)

theorem shown (ind : task.independent) {raw : List HayateProfiles.Tape} {z : Page} {h : Header}
    (j : Fin task.schedule.length) (size : j.val ≤ raw.length)
    (reg : task.register body (execute task a body raw) claim xs)
    (info : source z (raw.take j.val) = some (h,claim))
    (sent : p.transmitted a body raw xs z j.val) :
    (f.build a cfg off (p.reader source) previous).pre j z (raw.take j.val) =
      some ⟨h,circuit task a body (raw.take j.val)⟩ :=
  f.built ind a body _ j z ((p.supplied ..).mpr ⟨claim,info,p.published size reg sent⟩)

end Layout

namespace Native
variable {main : Bool} {s : Spec (Vectors.index main) k goal} {fmt : Fields s}
    {p : Layout fmt} {req : Request s.r} {pf : Vectors.Proof} {keys : List (Hash L)}
    {w : World} {doc : s.P} {addr : Fin s.schedule.length → Outer L}
    {prior : Fin s.schedule.length → (Outer L → HayateProfiles.Tape) → Outer L → K}

def broadcasts (p : Layout fmt) (off : ℕ) (source : Parser.Source k)
    (addr : Fin s.schedule.length → Outer L) (a : Setup) (w : World)
    (keys : List (Hash L)) (req : Request s.r) (pf : Vectors.Proof)
    (doc : s.P) (claim : Statement k) (xs : Stream) :=
  let raw := List.ofFn (response L w ∘ addr)
  ∀ j : Fin s.schedule.length, j.val < before s →
    ∀ z : Page, Journal.Written (enc L) (receipt w keys) (outer L (addr j)) z →
      (z.keys.filterMap (Screen.index (outer L))).drop off =
        (List.ofFn addr).take (j.val+1) →
      ∃ h, source z (raw.take j.val) = some (h,claim) ∧
        Display h (Vectors.tables (load req w a pf).original pf) ∧
        p.transmitted a doc raw xs z j.val

theorem visible (ind : s.independent)
    (reg : s.register doc (execute s a doc (List.ofFn (response L w ∘ addr))) claim xs)
    (h : broadcasts p off source addr a w keys req pf doc claim xs) :
    messages main (fmt.build a cfg off (p.reader source) prior) addr w keys req doc pf := by
  intro j lt z read order
  obtain ⟨hdr,info,showing,sent⟩ := h j lt z read order
  have size : j.val ≤ (List.ofFn (response L w ∘ addr)).length := by
    rw [List.length_ofFn]
    exact j.isLt.le
  simp only [List.map_ofFn,Function.comp_def] at *
  exact ⟨_,p.shown ind j size reg info sent,showing,rfl⟩

end Native

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
