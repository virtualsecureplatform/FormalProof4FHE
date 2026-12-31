module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeHeader

@[expose] public section
/-! Read the common claim and role header from the original
parent messages. Version 17 uses its encoded input sum. -/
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

structure Session (v : Version) (k : ℕ) where
  x : Primary v k
  y : Secondary v k
  rotationTail : Roots 2
  switchingTail : Roots 12

variable (h : Session v k)

def sourceFor (v : Version) (small : k ≤ 1024) (pk : HayateStatementWords.Key)
    (rotate : Bool) : Parser.Source k := fun z _ => do
  let x ← readMain v k small (parent z)
  let header ← if rotate then some (main x) else
    (readKey v k small (parent z)).map key
  return (header,recorded pk x)

namespace Session

def frame (small : k ≤ 1024) (rotate : Bool) (z : Page) :=
  atSlot (parent z) (name v k) 0 = some ((HayateParentBytes.rotation v k small).encode h.x) ∧
    (rotate = false → atSlot (parent z) (secondary v k) 0 =
      some ((HayateParentBytes.key v k small).encode h.y))

def represents (pk : HayateStatementWords.Key) (claim : Statement k) :=
  HayateStatementWords.Matches v pk h.x.2.2.1 h.x.2.2.2.2.2.2 claim

def header (rotate : Bool) := if rotate then main h.x else key h.y

theorem read {rotate : Bool} {z : Page} (l : List HayateProfiles.Tape)
    (posted : h.frame small rotate z) (correct : h.represents pk claim) :
    sourceFor v small pk rotate z l = some (h.header rotate,normal v claim) := by
  have a := (main_exact v k small _ _).mpr posted.1
  have b := HayatePublicClaim.sent pk _ _ correct
  cases rotate
  · have c := (key_exact v k small _ _).mpr (posted.2 rfl)
    simp [sourceFor,a,b,c,header]
  simp [sourceFor,a,b,header]

def ordered (rotate : Bool) (req : Request r) (pf : Vectors.Proof) :=
  if rotate then
    HayateParentRoots.rotation h.x h.rotationTail = List.ofFn req.plan.layout.commit ∧
      (direct v k → Borrow.loop pf.directory HayateDelayed.rotation 2)
  else
    HayateParentRoots.switching h.y h.switchingTail = List.ofFn req.plan.layout.commit ∧
      (direct v k → Borrow.loop pf.directory HayateDelayed.switching 12)

theorem displays {rotate : Bool} (ok : (load req w a pf).Dimensions)
    (order : h.ordered rotate req pf) :
    Display (h.header rotate) (Vectors.tables (load req w a pf).original pf) := by
  cases rotate
  · exact switching_header (d := h.switchingTail) (y := h.y)
      ⟨order.1,fun single => Borrow.grouped ok (order.2 single)⟩
  exact rotation_header (d := h.rotationTail) (x := h.x)
    ⟨order.1,fun single => Borrow.grouped ok (order.2 single)⟩

end Session
end Headers

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
