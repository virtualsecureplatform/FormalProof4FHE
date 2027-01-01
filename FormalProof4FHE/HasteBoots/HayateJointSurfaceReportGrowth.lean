module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReportEvents

@[expose] public section
/-! Show that every transcript operation preserves the existing parent frames. -/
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
open HayateRustFrames (held)
variable {s₀ s₁ s₂ : Transcript}

/-- The outer transcript is the parent while a child is active. -/
def book (x : Cursor) := frames (archive x).input

theorem paired {i j : Fin 9} {msg : Bytes} (dec : decoded s₀.input)
    (one : TranscriptFrame.Valid ⟨i,label,body⟩)
    (two : TranscriptFrame.Valid ⟨j,label,msg⟩) :
    frames s₀.input <+:
      frames (absorb (absorb s₀ i label body) j label msg).input := by
  have ask := HayateParent.next dec one
  rw [(HayateParent.next ask.1 two).2,ask.2,List.append_assoc]
  exact List.prefix_append ..

theorem challenge (s₀ : Transcript) (w : World) (dec : decoded s₀.input)
    (fit : label.length < lengthLimit) (len : n < lengthLimit) :
    frames s₀.input <+: frames (challengeBytes w s₀ label n).run.1.2.input :=
  paired (i := 2) (j := 3) (body := littleEndian 8 n)
    (msg := (challengeBytes w s₀ label n).run.1.1) dec
    ⟨fit,by rw [TranscriptFrame.littleEndian_length]; decide⟩
    ⟨fit,by rw [NativeTranscript.challenge_length]; exact len⟩

theorem moved {n : ℕ} (dec : decoded (archive start).input)
    (grow : decoded start.current.input → frames start.current.input <+: frames s₁.input) :
    book start <+: book (HayateFlow.drawn start s₁ n) := by
  unfold book archive at *
  simp only [HayateFlow.drawn]
  cases eq : start.parent
  · rw [eq] at dec
    exact grow dec
  exact List.prefix_refl _

theorem growth (ev : Event w start tok stop xs) (init : held start) :
    book start <+: book stop := by
  obtain ⟨dec,small⟩ := init
  cases ev with
  | hash | snapshot | parent => exact List.prefix_refl _
  | append a v fit len =>
    apply moved (s₁ := NativeTranscript.appendBytes start.current a v) (n := 0) dec
    intro good
    rw [NativeTranscript.appendBytes,(HayateParent.next good
      (show TranscriptFrame.Valid ⟨1,a,v⟩ from ⟨fit,len⟩)).2]
    exact List.prefix_append ..
  | bytes a n fit len _ =>
    exact moved dec fun good => challenge _ _ good fit len
  | field a n r fit _ _ read =>
    apply moved dec
    intro good
    rw [HayateRustFrames.received _ read]
    exact paired good (HayateRustFrames.field_valid fit n)
      (show TranscriptFrame.Valid ⟨5,a,(NativeTranscript.receipt w r.phase.consumed).run.1⟩
        from ⟨fit,by rw [NativeTranscript.receipt_length]; decide⟩)
  | fork a v fit len top _ =>
    rw [show book start = frames start.current.input by rw [book,archive,top]]
    rw [show archive start = start.current by rw [archive,top]] at dec
    have marked := HayateParent.next dec (show TranscriptFrame.Valid ⟨6,a,v⟩ from ⟨fit,len⟩)
    exact List.IsPrefix.trans (by rw [marked.2]; exact List.prefix_append ..)
      (challenge (absorb start.current 6 a v) w marked.1
        (label := utf8 "classical child seed") (by decide +kernel) (n := 64) (by decide))
  | finish t a active =>
    have eq : archive start = t := by rw [archive,active]
    have legal : TranscriptFrame.Valid ⟨7,a,
        (challengeBytes w start.current (utf8 "classical child finish") 64).run.1.1⟩ :=
      ⟨small _ _ active,by rw [NativeTranscript.challenge_length]; decide⟩
    rw [eq] at dec
    rw [book,eq]
    change frames t.input <+: frames (absorb t 7 a
      (challengeBytes w start.current (utf8 "classical child finish") 64).run.1.1).input
    rw [(HayateParent.next dec legal).2]
    exact List.prefix_append ..

end Pages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
