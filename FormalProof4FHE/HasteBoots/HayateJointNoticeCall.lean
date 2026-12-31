module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeChecked

@[expose] public section
/-! A checked execution on the recorded calls implies the chained
transition. Derive the static parser, observers and key conditions internally. -/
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

open Wire.Replay (Cursor)
open Joint.ByteOracle.Xof.Deferred (early)
open NativeBatch.Engine.Context (depth_of_mode)
open HayateRustFrames (misses)
open HayatePublicClaim (normal)

namespace Execution
variable (e : Execution s a w)

variable {p e}
namespace Checked
variable (pass : e.Checked p small h claim xs bs x addr)
    (setup : h.Authentic a w keys pk claim)
    (read : hits L keys e.inputs)
    (init : Ready L (enc L) (receipt w keys) x off (slot rotate))

include pass read in
theorem trace : frontRun rotate addr w keys x e.stop :=
  ⟨pass.resumed,pass.room,e.tokens,e.calls,pass.circuit,pass.clean,
    (e.reported_all read).beforeCall,pass.partition.1⟩

include pass setup read init

theorem side : CircuitSide rotate (p.reader L a small pk off) addr w keys
    (normal v claim) xs e.request e.body e.proof := by
  obtain ⟨mode,shape⟩ := RoleReader.shape small pass.shape pass.cap
  have publicPart := pass.part pass.dimensions pass.valid
  have logged := e.reported_all read
  refine ⟨mode,shape,pass.context,pass.layouts,pass.limit,logged.fork,?_,?_⟩
  · intro _ _ _
    exact h.prefix_seen p.independent pass.dimensions pass.order setup.statement publicPart.2
      pass.circuit init (e.prefix_logged read) pass.partition.1 pass.messages
  intro d valid
  refine ⟨logged.tables d,?_,pass.part d valid⟩
  exact fun {_} record free => h.public_rows p.publicKey pass.shape setup pass.order d
    (e.passed pass.opening).1.1.2 (logged.tables d) record free

theorem transition :
    Joint.ByteOracle.Xof.Deferred.transition rotate (p.reader L a small pk off)
      addr w e.result.names keys (normal v claim) xs bs x e.finish := by
  have logged := e.reported_all read
  exact ⟨e.request,e.stop,e.body,e.proof,e.result,e.parent,e.child,pass.trace read,
    pass.start,pass.opening.1,pass.opening.2,rfl,rfl,logged.opening,pass.side setup read init,
    e.path,pass.partition.2,logged.finish⟩

end Checked
end Execution

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
