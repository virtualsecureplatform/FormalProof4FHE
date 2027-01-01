module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReportParents

@[expose] public section
/-! Determine the finite list of possible challenge pages without internal operation tokens. -/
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
open CircuitFlow (Seen Logged)
open HayateRustFrames (held)

def candidates (start stop : Cursor) (key : Bytes) : List Page :=
  if isChild key then (parents start stop).map (fun x => ⟨x,[],some key⟩)
  else [⟨key,[],none⟩]

theorem initial (init : Range.current enc db start) :
    held start ∧ ∃ here, Seen enc db start here := by
  obtain ⟨top,es,root⟩ := init
  refine ⟨?_,es.flatMap HayateHistory.emit,?_⟩
  · rw [held,archive,top]
    exact ⟨root.hist.dec,by simp⟩
  unfold Seen
  rw [top]
  exact .root root

/-- A challenge is read either on the parent itself or on one of the child
pages located by the new closing frames. Repeated query bytes cause no
ambiguity in the position along the operation sequence. -/
theorem located (run : Caller.Logged.Sent w start ts stop xs)
    (init : Range.current enc db start) (seen : CircuitFlow.Logged enc db w xs)
    (endp : stop.parent = none)
    (idx : (effective xs)[j]? = some key) (visit : Visit w start ts j key park) :
    snapshot park key [] ∈ candidates start stop key := by
  obtain ⟨good,here,prior⟩ := initial init
  obtain ⟨p,found,es,written,_⟩ := CircuitFlow.visit run.trace prior seen idx
  cases visit_eq visit found
  have branch := written.branch
  cases park with
  | none =>
    rcases branch with ⟨main,_⟩|⟨_,bad,_⟩
    · rw [candidates,ite_eq_right main]
      exact List.mem_cons_self
    cases bad
  | some p =>
    obtain ⟨owner,label⟩ := p
    rcases branch with ⟨_,_,bad⟩|⟨child,_⟩
    · cases bad
    rw [candidates,ite_eq_left child]
    obtain ⟨prior,done⟩ := at_visit run.trace good run.clear endp visit
    exact List.mem_map.mpr ⟨_,recorded prior done,rfl⟩

end Pages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
