module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceDocumentChecks

@[expose] public section
/-! Prove the final log criterion for the two constructed circuit descriptions. -/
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

/-- Each role is tested on the lists of queries and arguments in the log.
The product tables, lookup registry and multiplicity page are already fixed. -/
def Pair.Check (p : Pair cfg (HayatePublicClaim.recorded pk header.x))
    (recpt : CallLog α) (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (start : Cursor) :=
  recpt.within ∧ ∀ first second xs ys, recpt = CallLog.pair first second xs ys →
  ∀ rot sw, first.Opens obj a w true cfg.version k (rot : Opening l.r) →
    second.Opens obj a w false cfg.version k (sw : Opening r.r) →
    Checked cfg.small cfg.left header a w rot start first.receiver xs p.front p.page ∧
    Checked cfg.small cfg.right header a w sw
      (resume rot.request first.receiver rot.parent) second.receiver ys p.back p.page

theorem Pair.displayed {p : Pair cfg (HayatePublicClaim.recorded pk header.x)}
    (checks : p.Check (header := header) recpt obj a w start) :
    recpt.Displayed cfg obj a pk w header start := by
  refine ⟨checks.1,?_⟩
  intro first second xs ys eq rot sw main key
  obtain ⟨front,back⟩ := checks.2 first second xs ys eq rot sw main key
  exact ⟨p.page,p.front,p.back,front.shown p.rotation,back.shown p.switching⟩

end Documents

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
