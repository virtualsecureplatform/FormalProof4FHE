module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReportClose

@[expose] public section
/-! Recover the parent page of every child challenge from recorded closing frames. -/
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
open HayateRustFrames (held misses)
open NativeBatch (parentLabel)
open CircuitFlow (unpark)

/-- Closing frames added during the circuit, excluding previous roles and
any earlier PCS. Remove the seed answer to recover each quoted parent. -/
def links (start stop : Cursor) :=
  (List.range (book stop).length).filter fun i =>
    decide ((book start).length ≤ i ∧ (book stop)[i]?.map Frame.kind = some 7)

def parents (start stop : Cursor) : List Bytes :=
  (links start stop).map fun i => TranscriptFrame.encodeMany ((book stop).take i).dropLast

theorem recorded (prior : book start <+: frames owner.input)
    (done : Sealed owner label stop) : unpark owner ∈ parents start stop := by
  obtain ⟨d,_,tail,eq⟩ := done
  rw [List.append_assoc] at eq
  let before := frames owner.input
  have startAt : (book start).length ≤ before.length := prior.length_le
  have length : before.length < (book stop).length := by
    rw [←eq,List.length_append]
    exact Nat.lt_add_of_pos_right (by simp)
  have atIndex : (book stop)[before.length]?.map Frame.kind = some 7 := by
    rw [←eq,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  refine List.mem_map.mpr ⟨before.length,List.mem_filter.mpr
    ⟨List.mem_range.mpr length,decide_eq_true ⟨startAt,atIndex⟩⟩,?_⟩
  dsimp only [before]
  rw [←eq,List.take_left]
  rfl

theorem at_visit (run : HayateRustTokens.Trace w start ts stop xs)
    (init : held start) (clear : ∀ t ∈ ts, misses parentLabel t) (endp : stop.parent = none)
    (visit : Visit w start ts j key (some (owner,label))) :
    book start <+: frames owner.input ∧ Sealed owner label stop := by
  induction run generalizing j with
  | nil => cases visit
  | @cons x mid z t tail first later ev rest ih =>
    generalize hp : some (owner,label) = p at visit
    cases visit with
    | first =>
      have active := hp.symm
      exact ⟨by rw [book,archive,active],
        closed (.cons ev rest) init clear endp active⟩
    | later passed more =>
      obtain ⟨rfl,rfl⟩ := event_eq ev passed rfl
      rw [←hp] at more
      have next := (HayateRustFrames.retained ev init (clear _ List.mem_cons_self)).1
      obtain ⟨prior,finished⟩ := ih next (fun _ mem => clear _ (List.mem_cons_of_mem t mem))
        endp more
      exact ⟨(growth ev init).trans prior,finished⟩

end Pages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
