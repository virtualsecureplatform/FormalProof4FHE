module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeGrouped

@[expose] public section
/-! Separate the source call, checked registry and packed-circuit
predicates from the scanner and the quantum experiment. -/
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

structure Checked (p : RoleReader v rotate s) (small : k ≤ 1024) (h : Session v k)
    (claim : Statement k) (xs : Stream) (bs : Bytes)
    (x : HayateFlow.Cursor) (addr : Fin s.schedule.length → Outer L) : Prop where
  run : e.nested bs
  circuit : Trace w x e.tokens e.stop e.calls
  resumed : e.stop.parent = none
  room : e.stop.children < 4
  clean : ∀ t ∈ e.tokens, misses parentLabel t
  start : e.stop.current = e.request.parent
  shape : geometry v k rotate e.request
  cap : e.request.plan.layout.cap = if rotate then 8 else 1
  context : e.request.stages.ctx = e.request.plan.layout.ctx
  layouts : e.request.plan.layout.lift = true → e.request.stages.explicit = true
  groups : e.grouped h
  stages : RoleReader.scheduled v k rotate e.request e.proof
  draws : e.challenges = (List.ofFn addr).map (outer L)
  messages : h.informed small p.parser addr a w x e.tokens e.body xs
  publicPart : ∀ (d : e.ctx.Dimensions) (u : NativeBatch.Valid e.request.stages e.proof),
    e.ctx.publicChecks u d e.body (List.ofFn (response L w ∘ addr)) (normal v claim) xs

variable {p e}

namespace Checked
variable (pass : e.Checked p small h claim xs bs x addr)
include pass

theorem order : h.ordered rotate e.request e.proof := (e.grouped_iff h).mp pass.groups

theorem opening : e.accepts bs :=
  e.nested_accepts bs pass.shape pass.cap pass.run

theorem dimensions : e.ctx.Dimensions := (e.passed pass.opening).1.1.2.choose

theorem limit : e.ctx.stages.total ≤ 320*1024+96 :=
  RoleReader.bounded small pass.shape pass.stages (e.passed pass.opening).1.2.1

theorem valid : NativeBatch.Valid e.request.stages e.proof :=
  e.ctx.validated (e.passed pass.opening).1 pass.limit

theorem part (d : e.ctx.Dimensions) (u : NativeBatch.Valid e.request.stages e.proof) :
    e.ctx.publicChecks u d e.body (List.ofFn (response L w ∘ addr)) (normal v claim) xs :=
  pass.publicPart d u

theorem partition : HayateCallList.effective e.calls = (early addr).map (outer L) ∧
    suffixNames addr e.path :=
  e.split (RoleReader.shape small pass.shape pass.cap).1 pass.valid pass.draws

end Checked
end Execution

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
