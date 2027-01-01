module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReportGrowth

@[expose] public section
/-! Locate each active child's linked close in the final parent frames. -/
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

def Sealed (owner : Transcript) (label : Bytes) (stop : Cursor) :=
  ∃ d : Bytes, d.length = 64 ∧
    frames owner.input ++ [⟨7,label,d⟩] <+: book stop

theorem carries (active : start.parent = some (owner,label))
    (ev : Event w start tok stop xs) (init : held start) :
    stop.parent = some (owner,label) ∨ Sealed owner label stop := by
  cases ev with
  | fork _ _ _ _ no => rw [no] at active; contradiction
  | finish t a eq =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (active.symm.trans eq))
    have frame := init.1
    rw [archive,active] at frame
    let msg := (challengeBytes w start.current (utf8 "classical child finish") 64).run.1.1
    have length : msg.length = 64 := NativeTranscript.challenge_length ..
    have legal : TranscriptFrame.Valid ⟨7,label,msg⟩ :=
      ⟨init.2 _ _ active,by rw [length]; decide⟩
    refine Or.inr ⟨msg,length,?_⟩
    change frames owner.input ++ _ <+: frames (absorb owner 7 label msg).input
    rw [(HayateParent.next frame legal).2]
  | _ => exact Or.inl active

theorem grows (run : HayateRustTokens.Trace w start ts stop xs)
    (init : held start) (clear : ∀ t ∈ ts, misses parentLabel t) :
    book start <+: book stop := by
  induction run with
  | nil => exact List.prefix_refl _
  | cons ev _ ih =>
    have next := (HayateRustFrames.retained ev init (clear _ List.mem_cons_self)).1
    exact (growth ev init).trans (ih next (fun _ mem => clear _ (List.mem_cons_of_mem _ mem)))

theorem closed (run : HayateRustTokens.Trace w start ts stop xs)
    (init : held start) (clear : ∀ t ∈ ts, misses parentLabel t) (endp : stop.parent = none)
    (active : start.parent = some (owner,label)) : Sealed owner label stop := by
  induction run with
  | nil => rw [endp] at active; contradiction
  | @cons x mid z t tail first later ev rest ih =>
    have next := (HayateRustFrames.retained ev init (clear _ List.mem_cons_self)).1
    have plain := fun a mem => clear a (List.mem_cons_of_mem t (l := tail) mem)
    rcases carries active ev init with live|⟨d,len,stored⟩
    · exact ih next plain endp live
    exact ⟨d,len,stored.trans (grows rest next plain)⟩

end Pages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
