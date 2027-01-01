module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceSinglePort

@[expose] public section
/-! Compile pure, ordinary and projected imports to byte readers from pre-call arguments and local replies. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open HayateRustRun (Run Effects)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface submitted)
open HayateRustRoles (singleGate keySlot mainSlot)
open HayateRustVerifiers (packet setup comparisons gates)
open HayateDesign (Setup)
open HayateLocations (Version)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open Values (item elements)
open Notice.Headers (Session)
open HayateParentBytes (initialCount carryCount)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {α S : Type} {v : Version} {k : ℕ} {i : Entry} {s : Surface} {b : Bool}
    {m : Model α} {fx : Effects α S} {c : Call α} {e : Trace α S} {u z : S}
    {h : Session v k} {a : Setup} {w : World} {pk : HayateStatementWords.Key}
open Wire (Bytes)
open HayatePayload (Stream)
open HayateRustTokens (Token)
open TranscriptFrame (lengthLimit)
open ByteOracle.Xof.Deferred.Packed (Suite Pair)
open ByteOracle.Xof.Deferred.Packed.Adaptive
variable {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k} {cfg : Suite l r}
    {L : ℕ} {D E : Type} {ctx : Contexts} {claim : Circuit.Statement k}
    {obj : Setup → Bool → Value α} {out : Emission α S} {view : S → HayateFlow.Cursor}
    {rot : Opening l.r} {sw : Opening r.r} {ts us : List Token} {xs ys : List Bytes}
    {header : Session cfg.version k} {doc : l.P} {doc' : r.P} {page : Stream}
variable {p : Drivers L α D E} {app : Bytes} {profile : Digest}
open HayateRustCausal (Language Causal)
open Observations (Action Answer Captured closing)
open HayateFlow (Cursor)
variable {q : Application α k} {vm : Machine α S} {y : Cursor} {log : Observations.Record α}
open Submission (full full_limit)
open Notice (RoleReader)
variable {n : ℕ} {f : Span α S} {o : Opening n}
    {goal : Circuit.Statement k → Prop} {task : Circuit.Replay.Spec (Vectors.index b) k goal}
variable {env : Interface α S} {vms : World → Machine α S}
open MachineCode.Erasure (Base State project watch after)
open HayateRustFrames (misses)
open NativeBatch (parentLabel)
namespace Logged

variable {T : Type} {x y' : State α T} {target : Base T} {ops : Emission α (Base T)}
    {name : String} {start stop : Cursor}
open Notice (Execution)
variable {e' : Execution task a w} {op : Opening task.r} {payload : task.P}
    {bs : Bytes}
open MachineCode (Imports)
open MachineCode.Erasure (Note Backend Realizes Annotation decorate)
open HayateRustUllbcHeap (Heap)
open HayateRustUllbcCall (Request)
open HayateRustUllbcCall renaming Reply → RawReply
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcResult (Payload)
variable {entry exit : Base T} {ans : RawReply} {tag : Note α}

/-- Operands are fixed when the import is entered. Its response may use
the new cursor, but no future state or oracle world. -/
inductive Method (α T : Type)
  | reject
  | script (code : Script (RawReply × T))
  | pcs (mode : Bool) (version : Version) (gates roots : ℕ)
      (call : Call α) (reply : Cursor → RawReply × T)

namespace Method

def pack (result : Script.Result (RawReply × T)) : MachineCode.Erasure.Answer α T :=
  (result.1.1,(result.2.1,result.1.2),.ordinary result.2.2.2 result.2.2.1)

def restore (c : Call α) (reply : Cursor → RawReply × T) (last : Cursor) :
    MachineCode.Erasure.Answer α T :=
  ((reply last).1,(last,(reply last).2),.opening c)

def read (obj : Setup → Bool → Value α) (a : Setup) (s : Base T) :
    Method α T → MachineCode.Erasure.Action full α T
  | .reject => Program.done none
  | .script code => (code.read s.1).map (Option.map pack)
  | .pcs mode v k n args reply =>
    (port obj a mode v k n (argumentsAt args s.1)).map (Option.map (restore args reply))

/-- Semantics of a successful import. The opening rule permits a
different output cell in the pre-call record. Only the operands and
the transcript receiver have to agree. -/
inductive Responds (obj : Setup → Bool → Value α) (a : Setup) (w : World) (s : Base T) :
    Method α T → RawReply → Base T → Note α → Prop
  | script {code : Script (RawReply × T)} {ans : RawReply} {state : T}
      {stop : Cursor} {ts : List Token} {xs : List Bytes}
      (run : code.Returns w s.1 (ans,state) stop ts xs) :
      Responds obj a w s (.script code) ans (stop,state) (.ordinary xs ts)
  | pcs {b : Bool} {v : Version} {k : ℕ} {goal : Circuit.Statement k → Prop}
      {task : Circuit.Replay.Spec (Vectors.index b) k goal} {op : Opening task.r}
      {f : Span α (Base T)} {args : Call α} {reply : Cursor → RawReply × T}
      (doc : task.P) (small : k ≤ 1024)
      (before : f.beforePCS = s) (same : argumentsAt args s.1 = argumentsAt f.pcs s.1)
      (pass : op.Verified obj a w Prod.fst b v k f) (room : op.Sized a w)
      (requests : ∀ q ∈ pass.process.choose.requests, Slice q.1)
      (state : (reply f.stop.1).2 = f.stop.2) :
      Responds obj a w s (.pcs b v k task.r args reply) (reply f.stop.1).1 f.stop (.opening args)

variable {method : Method α T}

theorem Responds.gives (h : method.Responds obj a w entry ans exit tag) :
    (read obj a entry method).Gives w (some (ans,exit,tag)) tag.cost := by
  cases h with
  | script run => exact run.gives.map (Option.map pack)
  | @pcs b v k goal task op f args reply doc small before same pass room requests state =>
    have ok := port_ok pass doc small room requests
    rw [read,same,←before]
    have rebuilt : restore args reply f.stop.1 = ((reply f.stop.1).1,f.stop,Note.opening args) := by
      rw [restore,state]
    have got := ok.map (Option.map (restore args reply))
    rw [Option.map_some,rebuilt] at got
    exact got

theorem pure {state : T} :
    Responds (T := T) obj a w entry (.script (.done (ans,state)))
      ans (entry.1,state) (.ordinary [] []) :=
  .script (.done _ _)

end Method
end Logged

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
