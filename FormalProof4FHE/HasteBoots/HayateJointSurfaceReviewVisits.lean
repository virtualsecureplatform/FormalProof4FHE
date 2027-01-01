module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceComputed

@[expose] public section
/-! Use the pages visited on the two ordered histories. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
noncomputable section
namespace Caller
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
open Notice (Execution)
open ByteOracle.Xof.Deferred.Packed
open ByteOracle.Xof (table receipt)
open ByteOracle.Xof.Submitted (hits)
open HayateSide (Memory)
open HayateConsistency (seen)
open Circuit.Replay.Sheet (address)
variable {ex : Execution task a w} {bs cs : Bytes} {call : Pair cfg a w}
    {inputs : List (ByteOracle.Hash full)} {mem : Memory (ByteOracle.Hash full)}

open Range (current idBytes entry entire)
open Feedback (Replay)
open HayateRustPairs (Safe)
namespace Documents


variable {p : Pair cfg (HayatePublicClaim.recorded pk header.x)}
    (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (completed : recpt = CallLog.capture view e xs ys)
    (main : Logged.Sent w (view u) ts (view e.left.beforePCS) xs)
    (keySent : Logged.Sent w (view e.left.stop) us (view e.right.beforePCS) ys)
    (cursor : Began (view u) app profile)
    (root : header.x.1 = ctx.data a w pk)
    (bound : recpt.within) (clear : Audit.Clear w recpt.checkedDraws)
include ok completed main keySent cursor root bound clear

/-- Check publication only at the actual challenge visits of the two
returned histories. Alias conflicts are handled before using either
circuit or its transcript. -/
theorem Pair.on_visits
    (checks : Delivered obj true header a w rot (view u)
        (argumentsAt e.left.pcs (view e.left.beforePCS)) xs →
      Delivered obj false header a w sw (view e.left.stop)
        (argumentsAt e.right.pcs (view e.right.beforePCS)) ys →
      (∀ n, Safe w n (effective xs ++ effective ys)) →
      (Computed true l a w rot xs p.front ∧ Computed false r a w sw ys p.back) ∧
      Draws.posts cfg.small cfg.left header a w (view u) ts xs p.front p.page ∧
      Draws.posts cfg.small cfg.right header a w (view e.left.stop) us ys p.back p.page)
    (methods : Methods obj a w view m fx out)
    (port : SizedPort obj a w view m fx)
    (init : Initial cfg pk ctx a w m s c)
    (repeated : header.y.1 = header.x.1.2.2)
    (packet : Roster.Submitted header s (c.arg 3))
    (statement : header.represents pk claim) (bad : wrong claim) :
    recpt.Reviewed cfg obj ctx a pk w := by
  have fields := KeyFields.from_setup ok.run init.key root repeated
  have order := ok.roots methods.roots init.publicData methods.adaptation init.registered fields packet
  have sz := ok.sized init methods.columns methods.adaptation port claim
  rcases returned ok completed main keySent cursor root bound clear p.front p.back sz order with
    ⟨one,two,safe⟩ | conflict
  · obtain ⟨⟨front,back⟩,posted,posted'⟩ := checks one two safe
    have left := front.leg one main posted p.rotation
    have right := back.leg two keySent posted' p.switching
    rw [ok.first.stop] at right
    have pub : recpt.Publication cfg obj a pk w header (view u) :=
      ⟨bound,_,_,_,_,_,_,_,_,_,_,_,completed,left,right⟩
    exact pub.reviewed ok completed methods port init cursor root repeated packet statement bad clear
  exact conflict

end Documents
end Caller

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
