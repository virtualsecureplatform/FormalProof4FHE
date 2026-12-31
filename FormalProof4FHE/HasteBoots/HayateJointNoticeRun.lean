module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeCost

@[expose] public section
/-! One invocation contains the public circuit trace, arbitrary
serialized opening, and its successful return data. The path records actual calls. -/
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

structure Execution (s : Spec (Vectors.index rotate) k goal) (a : Setup) (w : World) where
  request : Request s.r
  body : s.P
  tokens : List Token
  calls : List Bytes
  stop : HayateFlow.Cursor
  proof : Vectors.Proof
  path : (load request w a proof).Process
  result : Cursor
  parent : Transcript
  child : Transcript

namespace Execution
variable (e : Execution s a w)

abbrev ctx := load e.request w a e.proof
def finish := resume e.request e.stop e.parent

def challenges := HayateCallList.effective e.calls ++ e.path.requests.map Prod.fst

def accepts (bs : Bytes) := Vectors.parse bs = some e.proof ∧ e.ctx.accepts e.result e.parent e.child

theorem passed (ok : e.accepts bs) : e.ctx.verifies e.path e.result := by
  obtain ⟨b,valid,_⟩ := (Context.deferred_iff ..).mp ok.2
  cases Context.unique b e.path
  exact valid

theorem split (mode : e.request.plan.layout.lift = rotate)
    (valid : NativeBatch.Valid e.request.stages e.proof)
    (order : e.challenges = (List.ofFn addr).map (outer L)) :
    HayateCallList.effective e.calls = (early addr).map (outer L) ∧
      suffixNames addr e.path := by
  have depth := depth_of_mode mode
  have len : s.schedule.length = before s + (dim e.request.plan+2) := by
    rw [Spec.schedule,Circuit.Replay.bill,List.length_append,List.length_replicate,depth]
    rfl
  have total := congrArg List.length order
  simp only [challenges,List.length_append,List.length_map,e.path.length valid,List.length_ofFn,
    len] at total
  have head := Nat.add_right_cancel total
  unfold challenges at order
  constructor
  · rw [early,List.map_take,←order,←head,List.take_left]
  rw [suffixNames,List.map_drop,←order,←head,List.drop_left]

end Execution

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
