module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceDocumentPair

@[expose] public section
/-! Separate posted messages and local algebraic checks from the derived registration facts. -/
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

namespace Documents
open Circuit Circuit.Replay

/-- Checks on the actual early product, GKR tree and late product results.
The lookup witnesses use the compiled routes and physical root addresses. -/
structure Arithmetic (task : Circuit.Replay.Spec (Vectors.index b) k goal)
    (a : Setup) (d : task.P) (z : Notice.Outcome task)
    (layout : Layout task.r) (entry : HayateReadOpening.Entry task.r) : Prop where
  early : ((task.role d).early (pool a (Vectors.index b) 0)).check z.x
  bound : ((task.role d).early (pool a (Vectors.index b) 0)).linked z.x entry
  productTree : z.out.tree.ok
  late : ((task.role d).late (pool a (Vectors.index b) 0) z.x z.out).check z.y
  linked : ((task.role d).late (pool a (Vectors.index b) 0) z.x z.out).linked z.y entry
  terminal : ∃ read : Lookup ((task.role d).registry z.x) entry z.out.tree.point,
    (∀ i, Sheet.address layout (entry.2.addr (read.pull i).slot) =
      Sheet.address layout (((task.role d).registry z.x).addr i)) ∧
    ((task.role d).registry z.x).data.terminal read.values z.out

structure Checked (small : k ≤ 1024) (rdr : RoleReader v b task) (h : Session v k)
    (a : Setup) (w : World) (op : Opening task.r) (start stop : Cursor)
    (xs : List Bytes) (d : task.P) (page : Stream) : Prop where
  count : (effective xs).length = before task
  messages : ∀ j key, (effective xs)[j]? = some key → ∀ z ∈ Pages.candidates start stop key,
    h.frame small b z ∧ rdr.parser.transmitted a d (Draws.tapes w xs) page z j
  algebra : let z := Notice.execute task a d (Draws.tapes w xs)
            (task.role d).retry z ∨
              ∀ (valid : NativeBatch.Valid op.request.stages op.proof) dims,
              Arithmetic (b := b) task a d z ((op.ctx a w).arrangement dims)
                ⟨(NativeBatch.scenario valid).size,(NativeBatch.batch valid).req⟩

theorem Checked.shown (checked : Checked small rdr h a w op start stop xs d page)
    (registered : ∀ z, task.register d z (HayatePublicClaim.recorded pk h.x) page) :
    Pages.Shown small rdr h a pk w op start stop xs d page := by
  refine ⟨checked.count,checked.messages,?_⟩
  intro valid dims
  refine ⟨?_,registered _⟩
  rcases checked.algebra with special|normal
  · exact Or.inl special
  have p := normal valid dims
  exact Or.inr ⟨⟨p.early,p.bound,p.productTree,p.late,p.linked⟩,p.terminal⟩

end Documents

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
