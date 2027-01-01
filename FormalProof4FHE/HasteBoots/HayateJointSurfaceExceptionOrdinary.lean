module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceExceptionCovered

@[expose] public section
/-! Check the two decoded circuits only on the complement of the screened exceptions. -/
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


open ByteOracle (on_outer)
open ByteOracle renaming outer → outerKey


namespace Documents
open HayateRustPairs (Safe)

/-- Restrict the circuit tests to executions on which every ordinary
challenge has enough samples and the reciprocal checks are regular. -/
def Pair.Ordinary (p : Pair cfg (HayatePublicClaim.recorded pk header.x))
    (recpt : CallLog α) (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (start : Cursor) :=
  ∀ first second xs ys, recpt = CallLog.pair first second xs ys →
    (∀ n, Safe w n (effective xs ++ effective ys)) →
    ∀ rot sw, first.Opens obj a w true cfg.version k (rot : Opening l.r) →
      second.Opens obj a w false cfg.version k (sw : Opening r.r) →
      Checked cfg.small cfg.left header a w rot start first.receiver xs p.front p.page ∧
      Checked cfg.small cfg.right header a w sw
        (resume rot.request first.receiver rot.parent) second.receiver ys p.back p.page

theorem Pair.checked {p : Pair cfg (HayatePublicClaim.recorded pk header.x)}
    (checks : p.Ordinary (header := header) recpt obj a w start)
    (bound : recpt.within) (completed : recpt = CallLog.pair regs regs' xs ys)
    (safe : ∀ n, Safe w n (effective xs ++ effective ys)) :
    p.Check (header := header) recpt obj a w start := by
  refine ⟨bound,?_⟩
  intro left right us vs eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := CallLog.pair_injective (completed.symm.trans eq)
  exact checks _ _ _ _ completed safe

theorem Pair.publication {p : Pair cfg (HayatePublicClaim.recorded pk header.x)}
    (checks : p.Ordinary (header := header) recpt obj a w (view u))
    (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (completed : recpt = CallLog.capture view e xs ys)
    (main : Logged.Sent w (view u) ts (view e.left.beforePCS) xs)
    (key : Logged.Sent w (view e.left.stop) us (view e.right.beforePCS) ys)
    (cursor : Began (view u) app profile) (sz : rot.Sized a w)
    (bound : recpt.within) (clear : Audit.Clear w recpt.checkedDraws) :
    recpt.Publication cfg obj a pk w header (view u) := by
  have safe := CallLog.all_draws ok completed main key cursor sz p.front clear
  have normal := Pair.checked checks bound completed safe
  exact (Pair.displayed normal).publication ok completed main key cursor sz

end Documents

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
