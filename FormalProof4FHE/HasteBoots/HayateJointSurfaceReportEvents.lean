module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReportResult

@[expose] public section
/-! Identify the visited child of each issued circuit challenge. -/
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
open HayateRustFrames (outer)
open HayateRustTokens (Event)
open TranscriptFrame (Frame littleEndian)
open HayateParent (decoded)
open CircuitFlow (Visit Park snapshot)
open HayateConsistency (Log)
variable {tok tok' : Token} {x x' dest : Cursor} {owner : Transcript}
    {key label body : Bytes} {park : Park} {j : ℕ} {here : List Bytes}
    {X : Type} {enc : X ↪ Bytes} {db : Log X}

namespace Pages

/-- Fixing the operation and the oracle fixes the return cursor and the
entire request list, including the extra field receipt. -/
theorem event_eq (first : Event w start tok x xs) (second : Event w start tok' x' ys)
    (same : Logged.request tok = Logged.request tok') : x = x' ∧ xs = ys := by
  cases first <;> cases second <;> simp only [Logged.request,reduceCtorEq,
    Logged.Op.hash.injEq,Logged.Op.snapshot.injEq,Logged.Op.append.injEq,
    Logged.Op.bytes.injEq,Logged.Op.field.injEq,Logged.Op.fork.injEq] at same
  all_goals cases same
  all_goals first | exact ⟨rfl,rfl⟩ | grind

/-- A challenge has one position on the parent or on a particular child.
This proof uses the operation semantics only. -/
theorem visit_eq {p : Park} (one : Visit w start ts j key park)
    (two : Visit w start ts j key p) : park = p := by
  generalize same : j = i at two
  induction one generalizing i with
  | first ev here =>
    cases two with
    | first => rfl
    | later next _ =>
      have eq := (event_eq ev next rfl).2
      rw [←eq,here,List.length_singleton] at same
      omega
  | later ev _ ih =>
    cases two with
    | first next here =>
      have eq := (event_eq ev next rfl).2
      rw [eq,here,List.length_singleton] at same
      omega
    | later next later =>
      obtain ⟨rfl,rfl⟩ := event_eq ev next rfl
      exact ih _ (Nat.add_left_cancel same) later

end Pages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
