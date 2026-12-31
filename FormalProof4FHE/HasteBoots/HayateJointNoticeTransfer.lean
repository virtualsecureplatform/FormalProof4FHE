module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeSession

@[expose] public section
/-! Reduce the pre-opening condition to actual message positions
and the public table order, including normalization of external claims. -/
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

open HayateParentBytes (Primary Secondary direct readMain readKey main_exact key_exact)
open HayateParentRoots (mainRoots keyRoots)
open HayatePublicClaim (recorded)
open HayateSetupBytes (Roots)
open HayateStatementWords (Key)
open Joint.Early (Preview)
open HayateJointOrder (Witness)
open WhirMultiProof (Descriptor)
variable {n t late : ℕ} {e : HayateDelayed.Plan} {u : Tables t} {v : Version}

namespace Headers
open HayatePublicClaim (normal)
open HayateParentBytes (name secondary)
variable {small : k ≤ 1024} {pk : HayateStatementWords.Key}
    {r : ℕ} {req : Request r} {pf : Vectors.Proof} {w : World}

variable (h : Session v k)

namespace Session
variable {rotate : Bool} {s : Spec (Vectors.index rotate) k goal} {fmt : Fields s}
    {p : Layout fmt} {request : Request s.r} {keys : List (Hash L)}
    {doc : s.P} {addr : Fin s.schedule.length → Outer L}
    {prior : Fin s.schedule.length → (Outer L → HayateProfiles.Tape) → Outer L → K}

def posted (small : k ≤ 1024) (p : Layout fmt) (off : ℕ)
    (addr : Fin s.schedule.length → Outer L) (a : Setup) (w : World)
    (keys : List (Hash L)) (doc : s.P) (xs : Stream) :=
  ∀ j : Fin s.schedule.length, j.val < before s →
    ∀ z : Page, Journal.Written (enc L) (receipt w keys) (outer L (addr j)) z →
      (z.keys.filterMap (Screen.index (outer L))).drop off =
        (List.ofFn addr).take (j.val+1) →
      h.frame small rotate z ∧
        p.transmitted a doc (List.ofFn (response L w ∘ addr)) xs z j.val

theorem prefix_read (ind : s.independent)
    (ok : (load request w a pf).Dimensions)
    (order : h.ordered rotate request pf)
    (correct : h.represents pk claim)
    (reg : s.register doc (execute s a doc (List.ofFn (response L w ∘ addr))) (normal v claim) xs)
    (sent : h.posted small p off addr a w keys doc xs) :
    messages rotate (fmt.build a cfg off (p.reader (sourceFor v small pk rotate)) prior)
      addr w keys request doc pf := by
  apply Native.visible ind reg
  intro j lt z page orderAt
  obtain ⟨frame,proof⟩ := sent j lt z page orderAt
  exact ⟨_,h.read _ frame correct,h.displays ok order,proof⟩

end Session
end Headers

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
