module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeRun

@[expose] public section
/-! The verifier reports non-challenge inputs from the circuit,
the opening fork, the directory, the recursive verifier and the final child digest. -/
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

def directory (d : e.ctx.Dimensions) :=
  Directory.queries (Vectors.tables e.ctx.original e.proof) d.valid e.request.fit
    (Wire.Replay.Single.Xof.hash w)

def sideCalls := e.calls.filter (fun key => decide (¬ HayateDomains.challenge key))
def forkKey := (Path.forkKey e.request.stages e.request.parent).input
def finishKey := e.path.finishKey e.result.state

def inputs : List Bytes :=
  e.sideCalls ++ [e.forkKey] ++ (if d : e.ctx.Dimensions then e.directory d else [])
    ++ e.result.queries ++ [e.finishKey]

structure Reported (L : ℕ) (keys : List (Hash L)) : Prop where
  beforeCall : ∀ key ∈ e.calls, ¬HayateDomains.challenge key → reported L keys key
  fork : reported L keys e.forkKey
  tables : ∀ d, hits L keys (e.directory d)
  opening : hits L keys e.result.queries
  finish : reported L keys e.finishKey

theorem reported_all (read : hits L keys e.inputs) : e.Reported L keys := by
  have contains : ∀ key ∈ e.inputs, reported L keys key := read
  simp only [inputs,List.mem_append,List.mem_singleton] at contains
  refine ⟨?_,contains _ (.inl (.inl (.inl (.inr rfl)))),?_,?_,contains _ (.inr rfl)⟩
  · intro key mem other
    exact contains _ (.inl (.inl (.inl (.inl
      (List.mem_filter.mpr ⟨mem,decide_eq_true other⟩)))))
  · intro d key mem
    exact contains _ (.inl (.inl (.inr (by rw [dite_eq_left d];exact mem))))
  intro key mem
  exact contains _ (.inl (.inr mem))

theorem prefix_logged (read : hits L keys e.inputs) :
    CircuitFlow.Logged (enc L) (receipt w keys) w e.calls :=
  fun key mem other => ((e.reported_all read).beforeCall key mem other).stored w

end Execution

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
