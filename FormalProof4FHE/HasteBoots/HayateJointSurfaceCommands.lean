module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLogged

@[expose] public section
/-! Run each ordinary Rust transcript operation with a byte reader that sees only its current operands. -/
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

/-- Public operands of a single transcript operation. -/
inductive Op
  | hash (addr : Bytes)
  | snapshot (parent : Bool)
  | append (label body : Bytes)
  | bytes (label : Bytes) (n : ℕ)
  | field (label : Bytes) (n : ℕ)
  | fork (label context : Bytes)
  | finish

def request : Token → Op
  | .hash a _ => .hash a
  | .snapshot p => .snapshot p
  | .append a x => .append a x
  | .bytes a n _ => .bytes a n
  | .field a n _ => .field a n
  | .fork a x => .fork a x
  | .finish => .finish

/-- Checkpoint tokens omit the returned digest. A continuation can use
that digest just like the returned data of a hash or a byte draw. -/
structure Reply where
  token : Token
  cursor : Cursor
  inputs : List Bytes
  checkpoint : Option Bytes := none

def received (w : World) (t : Token) (z : Cursor) (xs : List Bytes) : Reply :=
  ⟨t,z,xs,match t with
    | .snapshot _ => xs.head?.map fun x => bytes w x 0 64
    | _ => none⟩

abbrev Response := Program full (Option Reply)

def checkpoint (c : Cursor) (p : Bool) (q : Bytes) : Response :=
  (get q 64).map fun d => some ⟨.snapshot p,c,[q],some d⟩

def execute (c : Cursor) : Op → Response
  | .hash a => (get a 64).map fun d => some ⟨.hash a d,c,[a],none⟩
  | .snapshot false => checkpoint c false (snapshot c.current)
  | .snapshot true => match c.parent with
    | some (p,_) => checkpoint c true (snapshot p)
    | none => Program.done none
  | .append a x => Program.done (some ⟨.append a x,HayateFlow.message c a x,[],none⟩)
  | .bytes a n =>
    let key := requestInput c.current a n
    (get key n).map fun d =>
      some ⟨.bytes a n d,drawn c (HayateCommands.answer c.current a n d) 1,[key],none⟩
  | .field a n =>
    (complete c.current a n).map fun r => r.map fun d =>
      ⟨.field a n d.1.values,drawn c d.2 (if a = HayateFlow.identity then 0 else 1),
        [HayateFieldRequest.address c.current a n,HayateFlow.receipt d.1],none⟩
  | .fork a x =>
    let key := seedInput c.current a x
    (get key 64).map fun d => some ⟨.fork a x,HayateCommands.openChild c a x d,[key],none⟩
  | .finish => match c.parent with
    | some (p,a) =>
      let key := finishInput c.current
      (get key 64).map fun d =>
        some ⟨.finish,HayateFlow.join c (absorb p 7 a d),[key],none⟩
    | none => Program.done none

theorem execute_ok (ev : Event w start t stop xs) (size : ∀ x ∈ xs, Slice x) :
    (execute start (request t)).Gives w (some (received w t stop xs)) xs.length := by
  cases ev with
  | hash a _ =>
    simp only [request,execute]
    exact Program.Gives.map _ (get_ok (size _ (List.mem_cons_self ..)).fits 64)
  | snapshot =>
    unfold request execute checkpoint
    exact Program.Gives.map _ (get_ok (size _ (List.mem_cons_self ..)).fits 64)
  | parent u a eq =>
    rw [request,execute,eq]
    unfold checkpoint
    exact Program.Gives.map _ (get_ok (size _ (List.mem_cons_self ..)).fits 64)
  | append => exact Program.pure _
  | bytes a n _ _ _ =>
    simp only [request,execute]
    exact Program.Gives.map _ (get_ok (size _ (List.mem_cons_self ..)).fits n)
  | field a n z _ _ _ ok =>
    simp only [request,execute]
    exact Program.Gives.map _ (complete_ok ok (size _ (List.mem_cons_self ..)).fits
      (size (HayateFlow.receipt z) (by simp)).fits)
  | fork =>
    simp only [request,execute]
    exact Program.Gives.map _ (get_ok (size _ (List.mem_cons_self ..)).fits 64)
  | finish u a eq =>
    rw [request,execute,eq]
    simp only
    exact Program.Gives.map _ (get_ok (size _ (List.mem_cons_self ..)).fits 64)

end Logged

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
