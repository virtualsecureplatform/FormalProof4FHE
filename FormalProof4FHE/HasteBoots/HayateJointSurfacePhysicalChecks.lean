module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalOutcome

@[expose] public section
/-! Combine a verified lookup segment with the two product checks and message publication. -/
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

/-- Local obligations outside the lookup segment, with each product
linked to the same request as the terminal. -/
structure Products (task : Circuit.Replay.Spec (Vectors.index b) k goal)
    (a : Setup) (body : task.P) (z : Notice.Outcome task)
    (ent : HayateReadOpening.Entry task.r) : Prop where
  early : ((task.role body).early (pool a (Vectors.index b) 0)).check z.x
  bound : ((task.role body).early (pool a (Vectors.index b) 0)).linked z.x ent
  late : ((task.role body).late (pool a (Vectors.index b) 0) z.x z.out).check z.y
  linked : ((task.role body).late (pool a (Vectors.index b) 0) z.x z.out).linked z.y ent

theorem checked_segment (front middle tail : List Bytes)
    (cut : effective xs = front ++ middle ++ tail)
    (early : front.length = task.xs.length) (late : tail.length = task.ys.length)
    (lookup : middle.length = (HayateGkr.calls task.j task.n).length ∧
      let x := (Notice.execute task a d (Draws.tapes w xs)).x
      ∀ pool suffix, Physical.Verified ((task.role d).registry x)
        ((((task.role d).registry x).data.play pool).run
          (middle.map (HayateRustAccess.page w) ++ suffix)) op a w)
    (posted : ∀ j key, (effective xs)[j]? = some key → ∀ z ∈ Pages.candidates start stop key,
      h.frame small b z ∧ rdr.parser.transmitted a d (Draws.tapes w xs) page z j)
    (products : let z := Notice.execute task a d (Draws.tapes w xs)
                (task.role d).retry z ∨ ∀ valid, Products (b := b) task a d z
                  (Physical.registered op valid)) :
    Checked small rdr h a w op start stop xs d page := by
  refine ⟨?_,posted,?_⟩
  · rw [cut,before,Circuit.calls]
    simp only [List.length_append,early,late,lookup.1,Nat.add_assoc]
  rcases products with retry | pass
  · exact .inl retry
  have result := lookup_segment (b := b) task d op front middle tail cut early lookup.2
  refine .inr ?_
  intro valid dims
  have links := pass valid
  exact ⟨links.early,links.bound,result.tree,links.late,links.linked,result.equations valid dims⟩

end Documents

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
