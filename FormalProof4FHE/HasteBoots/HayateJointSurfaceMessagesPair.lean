module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesTransfer

@[expose] public section
/-! Replay both ordinary operation lists across the actual accepted first opening. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
noncomputable section
namespace Caller.Messages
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



/-- Evidence consumed by the parser for a role. No choice of an address
for a repeated challenge is needed. -/
def CapturedAt (w : World) (x : Cursor) (ts : List Token) (ls : List Buffer) :=
  ∀ j key park, Visit w x ts j key park →
    ∃ s, ls[j]? = some s ∧ s.Matches (snapshot park key [])

theorem collected {state : Buffer} (run : Logged.Sent w start ts stop xs)
    (init : current enc db start) (seen : CircuitFlow.Logged enc db w xs)
    (prior : Mirrors start state) :
    CapturedAt w start ts (state.samples ts) ∧ Mirrors stop (state.final ts) := by
  obtain ⟨_,here,good⟩ := Pages.initial init
  exact ⟨fun _ _ _ v => prior.sample run.trace good seen run.ordinary v,
    prior.trace run.trace good seen⟩

def beginKey (op : Opening n) (ts : List Token) : Buffer :=
  .top (transfer ((Buffer.top []).final ts).outer op.request.stages)

theorem continued (pass : op.Verified obj a w view b v k f)
    (sz : op.Sized a w) (d : task.P)
    (run : Logged.Sent w start ts (view f.beforePCS) xs)
    (init : current enc db start) (seen : CircuitFlow.Logged enc db w xs)
    (prior : Mirrors (view f.beforePCS) ((Buffer.top []).final ts)) :
    Mirrors (view f.stop) (beginKey op ts) := by
  let e := pass.execution d ts xs
  have room : Side.Bounds e full := sz.bounds (b := b) (task := task) pass
  have shape := Growth.metadata e.path full_limit room.fork room.close
  obtain ⟨_,_,parent⟩ := Range.next run.trace init seen pass.done
  rw [pass.start] at parent
  have same : ∀ name, HayateRustFrames.values name op.request.parent =
      HayatePayload.fields name ((Buffer.top []).final ts).outer := by
    rw [←pass.start]
    generalize (Buffer.top []).final ts = state at prior ⊢
    cases prior with
    | top _ same => exact same
    | nested active => rw [pass.done] at active; contradiction
  have eq := transfer_fields e.path shape parent.hist.dec e.result.state same
  erw [Side.resumed e (pass.entered (doc := d) (ts := ts) (xs := xs))] at eq
  rw [pass.stop]
  exact .top rfl eq

theorem both
    (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (main : Logged.Sent w (view u) ts (view e.left.beforePCS) xs)
    (key : Logged.Sent w (view e.left.stop) us (view e.right.beforePCS) ys)
    (cursor : Began (view u) app profile) (sz : rot.Sized a w) (front : l.P) :
    CapturedAt w (view u) ts ((Buffer.top []).samples ts) ∧
    CapturedAt w (view e.left.stop) us ((beginKey rot ts).samples us) := by
  let left := ok.first.execution (b := true) (task := l) front ts xs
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
    ok.first.regular (b := true) (task := l) (d := front) sz main origin seen
      (entry (List.mem_append_right _ List.mem_cons_self))
      (entry (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨first,passed⟩ := collected main origin seen (.start cursor)
  have next := continued (b := true) (task := l) ok.first sz front main origin seen passed
  exact ⟨first,(collected key mid later next).1⟩

end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
