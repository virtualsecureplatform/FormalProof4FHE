module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalTerminal

@[expose] public section
/-! Use the observed lookup segment in the actual circuit execution. -/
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
open ByteOracle.Xof.Deferred (resume)
open NativeBatch.Engine.Context (before)
open HayateCallList (effective)
variable {g : Span α S} {o' : Opening n} {op : Opening task.r}
    {small : k ≤ 1024} {rdr : RoleReader v b task} {d : task.P}
    {regs regs' : ArgumentsAt α} {start stop : Cursor} {recpt : CallLog α}
open HayateHistory (frames isChild Page)
open NativeTranscript (Transcript utf8 absorb challengeBytes)
open HayateRustFrames renaming outer → archive
open HayateRustTokens (Event)
open TranscriptFrame (Frame littleEndian)
open HayateParent (decoded)
open CircuitFlow (Visit Park snapshot)
open HayateConsistency (Log)
variable {tok tok' : Token} {x x' dest : Cursor} {owner : Transcript}
    {key label body : Bytes} {park : Park} {j : ℕ} {here : List Bytes}
    {X : Type} {enc : X ↪ Bytes} {db : Log X}

namespace Documents
open Circuit Circuit.Replay

open HayateRepresentable (serial mapped)

theorem lookup_outcome (task : Circuit.Replay.Spec (Vectors.index b) k goal)
    (a : Setup) (body : task.P) (raw : List HayateProfiles.Tape) :
    let z := Notice.execute task a body raw
    z.out = ((((task.role body).registry z.x).data.play
      (pool a (Vectors.index b) 0)).run (raw.drop task.xs.length)) := by
  erw [Notice.execute,Role.play,serial,serial,mapped]

theorem lookup_segment (task : Circuit.Replay.Spec (Vectors.index b) k goal)
    (body : task.P) (op : Opening task.r) (front middle tail : List Bytes)
    (cut : effective xs = front ++ middle ++ tail)
    (size : front.length = task.xs.length)
    (pass : let x := (Notice.execute task a body (Draws.tapes w xs)).x
      ∀ pool suffix,
      Physical.Verified ((task.role body).registry x)
        ((((task.role body).registry x).data.play pool).run
          (middle.map (HayateRustAccess.page w) ++ suffix)) op a w) :
    let z := Notice.execute task a body (Draws.tapes w xs)
    Physical.Verified ((task.role body).registry z.x) z.out op a w := by
  dsimp only
  rw [lookup_outcome task]
  have eq : (Draws.tapes w xs).drop task.xs.length =
      middle.map (HayateRustAccess.page w) ++ tail.map (HayateRustAccess.page w) := by
    change ((effective xs).map (HayateRustAccess.page w)).drop _ = _
    rw [cut,List.append_assoc,List.map_append,←size,←List.length_map (f := HayateRustAccess.page w),
      List.drop_left,List.map_append]
  rw [eq]
  exact pass _ _

end Documents

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
