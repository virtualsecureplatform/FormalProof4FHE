module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLocal

@[expose] public section
/-! Recover both accepted openings and the query budget from a completed log. -/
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

/-- An opening reconstructed from one recorded call. The Rust state and call
stack are absent. Only the pre-call arguments and the oracle are used. -/
structure ArgumentsAt.Opens (regs : ArgumentsAt α) (obj : Setup → Bool → Value α)
    (a : Setup) (w : World) (b : Bool) (v : Version) (k : ℕ) (o : Opening n) : Prop where
  operands : encoding obj a b v k regs o.request o.proof
  accepted : (o.ctx a w).accepts o.result o.parent o.child

theorem Opening.Verified.opens (pass : o.Verified obj a w view b v k f) :
    (argumentsAt f.pcs (view f.beforePCS)).Opens obj a w b v k o :=
  ⟨⟨f.pcs,rfl,pass.operand⟩,pass.passed⟩

theorem ArgumentsAt.Opens.unique (first : regs.Opens obj a w b v k o)
    (second : regs.Opens obj a w b v k o') : o = o' := by
  obtain ⟨c,eq,one⟩ := first.operands
  obtain ⟨c',eq',two⟩ := second.operands
  obtain ⟨req,pf⟩ := (one.congr (eq.trans eq'.symm)).unique two
  exact Opening.eq_of_inputs req pf first.accepted second.accepted

theorem CallLog.pair_injective {left right : ArgumentsAt α} {as bs : List Bytes}
    (eq : pair regs regs' xs ys = pair left right as bs) :
    regs = left ∧ xs = as ∧ regs' = right ∧ ys = bs := by
  simp only [pair,CallLog.mk.injEq,List.cons.injEq,Prod.mk.injEq] at eq
  exact ⟨eq.1.1.1,eq.1.1.2,eq.1.2.1⟩

/-- The verification bill can be read directly from a completed log.
Include both openings and the seven setup queries in the total. -/
def CallLog.within (recpt : CallLog α) :=
  7 + 2^31 + (3 * (recpt.charge - 2^31) + 19304748) ≤ 2^40

theorem CallLog.bill (bound : (pair regs regs' xs ys).within) :
    7 + 2^31 + (3*(xs.length + ys.length) + 19304748) ≤ 2^40 := by
  rw [within,pair_charge,Nat.add_sub_cancel] at bound
  exact bound

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
