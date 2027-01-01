module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReportLeg

@[expose] public section
/-! Identify the two legs of any completed execution with a replay of the log. -/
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

theorem Logged.Sent.segment (sent : Logged.Sent w start ts stop xs) :
    Draws.Segment w start ts stop xs :=
  ⟨sent.trace,sent.clear,sent.ordinary⟩

namespace CallLog

/-- Match the two recovered witnesses to a successful pair. No uniqueness
of the ordinary operation histories is needed. -/
theorem Publication.matching
    (pub : recpt.Publication cfg obj a pk w header (view u))
    (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (completed : recpt = capture view e xs ys) :
    ∃ ts us page doc doc',
      Leg obj a w cfg.small cfg.left header pk doc page (view u)
        (argumentsAt e.left.pcs (view e.left.beforePCS)) ts xs rot ∧
      Leg obj a w cfg.small cfg.right header pk doc' page (view e.left.stop)
        (argumentsAt e.right.pcs (view e.right.beforePCS)) us ys sw := by
  obtain ⟨_,first,second,as,bs,ts,us,page,doc,doc',left,right,eq,one,two⟩ := pub
  obtain ⟨rfl,rfl,rfl,rfl⟩ := pair_injective (eq.symm.trans completed)
  have leftEq := one.opening.unique ok.first.opens
  have rightEq := two.opening.unique ok.second.opens
  subst left right
  refine ⟨ts,us,page,doc,doc',one,?_⟩
  rw [ok.first.stop]
  exact two

end CallLog

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
