module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCommands

@[expose] public section
/-! Interpret an adaptive sequence of transcript calls and recover its exact trace and total reader cost. -/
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
open MachineCode.Erasure (Base State project watch after)
open HayateRustFrames (misses)
open NativeBatch (parentLabel)
namespace Logged

variable {T : Type} {x y' : State α T} {target : Base T} {ops : Emission α (Base T)}
    {name : String} {start stop : Cursor}
open NativeTranscript (absorb utf8 requestInput)
open HayateFlow (drawn)
open HayateRustTokens (Event snapshot)
open HayateAncestry (seedInput finishInput)
open InputIndexedOracle (bytes)
variable {t : Token}

/-- One imported Rust operation may perform several transcript actions.
The next instruction can depend on the complete reply to the last one. -/
inductive Script (D : Type)
  | done (value : D)
  | step (op : Op) (next : Reply → Script D)

namespace Script
variable {value : D} {code : Script D}

abbrev Result (D : Type) := D × Cursor × List Token × List Bytes

def prepend (t : Token) (xs : List Bytes) (out : Result D) : Result D :=
  (out.1,out.2.1,t::out.2.2.1,xs ++ out.2.2.2)

def read (c : Cursor) : Script D → Program full (Option (Result D))
  | .done d => Program.done (some (d,c,[],[]))
  | .step op next => thenSome (execute c op) fun r =>
      (read r.cursor (next r)).map (Option.map (prepend r.token r.inputs))

inductive Returns (w : World) : Cursor → Script D → D → Cursor → List Token → List Bytes → Prop
  | done (c : Cursor) (d : D) : Returns w c (.done d) d c [] []
  | step {c mid z : Cursor} {t ts xs ys} {next : Reply → Script D} {d : D}
      (ev : Event w c t mid xs) (clear : misses parentLabel t)
      (other : Draws.ordinary t) (size : ∀ x ∈ xs, Slice x)
      (rest : Returns w mid (next (received w t mid xs)) d z ts ys) :
      Returns w c (.step (request t) next) d z (t::ts) (xs ++ ys)

theorem Returns.sent (h : Returns w start code value stop ts xs) : Sent w start ts stop xs := by
  induction h with
  | done => exact Sent.nil _
  | @step c mid z t ts xs ys next d ev clear other size _ ih =>
    have one : Sent w c [t] mid xs :=
      ⟨ev.one,by simpa only [List.mem_singleton,forall_eq] using clear,
        by simpa only [List.mem_singleton,forall_eq] using other,size⟩
    exact one.append ih

theorem Returns.gives (h : Returns w start code value stop ts xs) :
    (read start code).Gives w (some (value,stop,ts,xs)) xs.length := by
  induction h with
  | done => exact Program.pure _
  | @step c mid z t ts xs ys next d ev _ _ size _ ih =>
    rw [read,List.length_append]
    exact then_ok (execute_ok ev size) (ih.map (Option.map (prepend t xs)))

end Script

end Logged

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
