module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeRoles
public import FormalProof4FHE.HasteBoots.HayateStageLimits

@[expose] public section
/-! An accepted verifier checks the stage dimensions. Its public
rotation or switching schedule then implies the analytical row bound. -/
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

open Joint.ByteOracle.Xof.Deferred (CircuitSide slot suffixNames transition frontRun resume reported)
open Joint.ByteOracle.Xof.Submitted (hits)
open HayateLocations (Version)
open HayateStatementWords (Key)
open HayatePublicClaim (normal)
open Headers (Session sourceFor)
open Headers.Session (labeling geometry)
open CircuitFlow (Ready)
open NativeBatch
open HayateRustTokens (Trace Token)
open Wire (Bytes)
open NativeTranscript (Transcript)
variable {v : Version} {rotate : Bool} {s : Spec (Vectors.index rotate) k goal}
    {pk : HayateStatementWords.Key} {small : k ≤ 1024}
    {h : Session v k} {request : Request s.r} {w : World}
    {doc : s.P} {pf : Vectors.Proof} {keys : List (Hash L)}
    {x y dest : HayateFlow.Cursor} {ts : List Token} {calls : List Bytes}
    {addr : Fin s.schedule.length → Outer L}

variable (p : RoleReader v rotate s)
    {cursor : Wire.Replay.Cursor} {parentOut childOut : Transcript}
    {names : Wire.Replay.Names} {bs : Bytes}

namespace RoleReader
open HayateStageView (view total raw projected equal)
open HayateOpeningCosts (rotation_bound switching_bound rate single)

def scheduled {r : ℕ} (v : Version) (k : ℕ) (rotate : Bool)
    (request : Request r) (pf : Vectors.Proof) :=
  raw (request.stages.source pf) =
    if rotate then HayateStageOrder.rotation v k (equal request.plan)
    else HayateStageOrder.switching v k (equal request.plan)

theorem stage_bound {r : ℕ} {req : Request r}
    (geom : geometry v k rotate req)
    (order : scheduled v k rotate req pf)
    (ok : (load req w a pf).admissible) :
    (load req w a pf).stages.total ≤ if rotate then rate v*k+96 else 53*k+13 := by
  rw [Context.stages,dite_eq_left ok]
  unfold scheduled at order
  cases rotate
  · change HayateGeometry.Switching k req.plan at geom
    erw [HayateStageView.total _ HayateOpeningCosts.single (req.plan.layout.single geom.mode),HayateStageView.projected]
    change HayateStageCost.bill HayateOpeningCosts.single (raw (req.stages.source pf)) ≤ _
    rw [order]
    exact switching_bound _ _ _
  change HayateGeometry.Rotation v k req.plan at geom
  erw [HayateStageView.total _ _ geom.rows,HayateStageView.projected]
  change HayateStageCost.bill (HayateGeometry.height v k) (raw (req.stages.source pf)) ≤ _
  rw [order]
  exact rotation_bound _ _ _

theorem bounded {r : ℕ} {req : Request r} (limit : k ≤ 1024)
    (geom : geometry v k rotate req)
    (order : scheduled v k rotate req pf)
    (ok : (load req w a pf).admissible) :
    (load req w a pf).stages.total ≤ 320*1024+96 := by
  apply (stage_bound geom order ok).trans
  cases v <;> cases rotate <;> simp only [rate,Bool.false_eq_true,ite_false,ite_true] <;> omega

end RoleReader

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
