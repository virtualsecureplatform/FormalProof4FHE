module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReportPages

@[expose] public section
/-! Replace circuit operation witnesses with publication checks on the recorded pages. -/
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

namespace Pages

/-- A finite check on the challenge addresses and the recorded transcript
at the PCS boundary. No operation stream is an input to this check. -/
structure Shown (small : k ≤ 1024) (rdr : RoleReader v b task) (h : Session v k)
    (a : Setup) (pk : HayateStatementWords.Key) (w : World) (op : Opening task.r)
    (start stop : Cursor) (xs : List Bytes) (d : task.P) (page : Stream) : Prop where
  count : (effective xs).length = before task
  messages : ∀ j key, (effective xs)[j]? = some key → ∀ z ∈ candidates start stop key,
    h.frame small b z ∧ rdr.parser.transmitted a d (Draws.tapes w xs) page z j
  check : ∀ valid dims, (op.ctx a w).publicChecks valid dims d (Draws.tapes w xs)
    (HayatePublicClaim.recorded pk h.x) page

theorem Shown.displayed
    (shown : Shown small rdr h a pk w op start regs.receiver xs d page)
    (opening : regs.Opens obj a w b v k op)
    (run : Logged.Sent w start ts regs.receiver xs)
    (init : Range.current enc db start) (seen : CircuitFlow.Logged enc db w xs)
    (endp : regs.receiver.parent = none) :
    CallLog.Leg obj a w small rdr h pk d page start regs ts xs op := by
  obtain ⟨_,_,prior⟩ := initial init
  have count := (Draws.trace run.trace prior seen run.ordinary).1
  refine ⟨opening,run,?_,?_,shown.check⟩
  · rw [←shown.count]
    exact Nat.add_left_cancel ((Draws.counted run.trace).symm.trans count)
  intro j _ key park idx visit
  exact shown.messages j key idx _ (located run init seen endp idx visit)

end Pages

theorem History.sent (ops : History m fx out u z ts xs)
    (sem : Interprets m fx out view w) (labels : Draws.Released m fx out)
    (sizes : Slices m fx out) :
    Logged.Sent w (view u) ts (view z) xs := by
  have seg := Draws.segment ops sem labels
  refine ⟨seg.trace,seg.clear,seg.ordinary,?_⟩
  clear seg
  induction ops with
  | nil => simp
  | cons other res call sent _ ih =>
    exact fun x mem => (List.mem_append.mp mem).elim
      (sizes _ _ _ _ _ _ other res call sent x) (ih x)

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
