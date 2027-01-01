module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceExceptionPQ

@[expose] public section
/-! Every ordinary query of both actual segments is covered by the scan, including across the rotation opening. -/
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


theorem Logged.Sent.covered
    (sent : Logged.Sent w start ts stop xs)
    (init : Range.current enc db start) (seen : CircuitFlow.Logged enc db w xs) :
    ∀ x ∈ effective xs, ∃ i ∈ Audit.indices xs, outerKey full i = x := by
  obtain ⟨_,_,prior⟩ := Pages.initial init
  have framed := (Draws.trace sent.trace prior seen sent.ordinary).2
  intro x mem
  obtain ⟨i,rfl⟩ := (on_outer x (L := full)).mpr
    ⟨(sent.sized x (List.mem_filter.mp mem).1).fits,framed x mem⟩
  exact ⟨i,Audit.member.mpr mem,rfl⟩

namespace CallLog
open Range (current idBytes entry entire)

theorem all_draws (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (completed : recpt = capture view e xs ys)
    (main : Logged.Sent w (view u) ts (view e.left.beforePCS) xs)
    (key : Logged.Sent w (view e.left.stop) us (view e.right.beforePCS) ys)
    (cursor : Began (view u) app profile) (sz : rot.Sized a w) (doc : l.P)
    (safe : Audit.Clear w recpt.checkedDraws) :
    ∀ n, HayateRustPairs.Safe w n (effective xs ++ effective ys) := by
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
  intro n
  apply safe.safe
  rw [completed,capture,pair_draws]
  intro x mem
  rcases List.mem_append.mp mem with front | back
  · obtain ⟨i,h,e⟩ := main.covered origin seen x front
    exact ⟨i,List.mem_append_left _ h,e⟩
  obtain ⟨i,h,e⟩ := key.covered mid later x back
  exact ⟨i,List.mem_append_right _ h,e⟩

open ByteOracle.Xof.Deferred.Packed (wrong)

theorem Publication.reviewed
    (pub : recpt.Publication cfg obj a pk w header (view u))
    (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (completed : recpt = capture view e xs ys)
    (methods : Methods obj a w view m fx out)
    (port : SizedPort obj a w view m fx)
    (init : Initial cfg pk ctx a w m s c)
    (cursor : Began (view u) app profile)
    (root : header.x.1 = ctx.data a w pk)
    (repeated : header.y.1 = header.x.1.2.2)
    (packet : Roster.Submitted header s (c.arg 3))
    (statement : header.represents pk claim) (bad : wrong claim)
    (safe : Audit.Clear w recpt.checkedDraws) :
    recpt.Reviewed cfg obj ctx a pk w := by
  obtain ⟨p,call,page,rfl,idx,checked,ran⟩ :=
    pub.indexed ok completed methods port init cursor root repeated packet statement
  exact idx.reviewed checked ran bad pub.1 safe

end CallLog

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
