module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReportResume

@[expose] public section
/-! Derive a common-payload replay from the final log using actual machine histories. -/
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

namespace CallLog
open Range (current idBytes entry entire)

/-- Only inspect completed PCS arguments and ordinary query bytes.
The two circuits share a payload and the switching start is recovered
from the verified rotation result. -/
def Displayed (recpt : CallLog α) (cfg : Suite l r) (obj : Setup → Bool → Value α)
    (a : Setup) (pk : HayateStatementWords.Key) (w : World)
    (h : Session cfg.version k) (start : Cursor) :=
  recpt.within ∧ ∀ first second xs ys, recpt = pair first second xs ys →
  ∀ rot sw, first.Opens obj a w true cfg.version k (rot : Opening l.r) →
    second.Opens obj a w false cfg.version k (sw : Opening r.r) →
  ∃ page doc doc',
    Pages.Shown cfg.small cfg.left h a pk w rot start first.receiver xs doc page ∧
    Pages.Shown cfg.small cfg.right h a pk w sw
      (resume rot.request first.receiver rot.parent) second.receiver ys doc' page

theorem Displayed.publication
    (display : recpt.Displayed cfg obj a pk w header (view u))
    (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (completed : recpt = capture view e xs ys)
    (main : Logged.Sent w (view u) ts (view e.left.beforePCS) xs)
    (key : Logged.Sent w (view e.left.stop) us (view e.right.beforePCS) ys)
    (cursor : Began (view u) app profile) (sz : rot.Sized a w) :
    recpt.Publication cfg obj a pk w header (view u) := by
  let first := argumentsAt e.left.pcs (view e.left.beforePCS)
  let second := argumentsAt e.right.pcs (view e.right.beforePCS)
  obtain ⟨page,doc,doc',one,two⟩ := display.2 first second xs ys completed
    rot sw ok.first.opens ok.second.opens
  let left := ok.first.execution (b := true) (task := l) doc ts xs
  let all := xs ++ left.forkKey :: left.finishKey :: ys
  let log := entire w all
  have origin : current idBytes log (view u) := by
    rw [cursor.start]
    exact ⟨rfl,[],CircuitFlow.Regular.start _ _ cursor.fit cursor.main⟩
  have seen : CircuitFlow.Logged idBytes log w xs :=
    fun _ mem _ => entry (List.mem_append_left _ mem)
  have later : CircuitFlow.Logged idBytes log w ys :=
    fun _ mem _ => entry (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))
  have mid : current idBytes log (view e.left.stop) :=
    ok.first.regular (b := true) (task := l) (d := doc) sz main origin seen
      (entry (List.mem_append_right _ List.mem_cons_self))
      (entry (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine ⟨display.1,first,second,xs,ys,ts,us,page,doc,doc',rot,sw,completed,
    one.displayed ok.first.opens main origin seen ok.first.done,?_⟩
  rw [ok.first.stop] at key mid
  exact two.displayed ok.second.opens key mid later ok.second.done

end CallLog

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
