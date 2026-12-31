module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceStrategy
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePQ

@[expose] public section
/-! Define the interaction histories directly from the successful Rust callers, before choosing either verifier program. The switching circuit sees the restored parent cursor in addition to the public roots. -/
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

structure Interface (α S : Type) where
  ctx : Contexts
  view : S → Cursor
  emit : World → Emission α S

namespace Interface

variable (env : Interface α S) (pk : HayateStatementWords.Key) (a : Setup)
    (vms : World → Machine α S) (q : Application α k)

/-- A prefix and the actual argument frame at the next foreign opening call. -/
def segment (w : World) (u : S) (f : Span α S) (log : Observations.Record α) :=
  ∃ ts xs past, History (vms w).model (vms w).effects (env.emit w) u f.beforePCS ts xs ∧
    Captured w (env.view u) ts (env.view f.beforePCS) xs past ∧
    log = past ++ closing (argumentsAt f.pcs (env.view f.beforePCS))

def runs (keys : Roots) (prior : Option Cursor) : Language (Action α) Answer := fun log =>
  ∃ w c z, ∃ e : Trace α S, q.Arguments (vms w) c ∧
    e.Accepted (vms w).model (vms w).effects q.api c (vms w).start z ∧
    env.ctx.roots a w pk = keys ∧
    match prior with
    | none => env.segment vms w (vms w).start e.left log
    | some cursor => env.view e.left.stop = cursor ∧ env.segment vms w e.left.stop e.right log

def deterministic := ∀ keys prior, Causal (env.runs pk a vms q keys prior)

def drivers (L : ℕ) : Drivers L α (Observations.Record α) (Observations.Record α) where
  ctx := env.ctx
  first := fun keys => Observations.reader L
    (HayateRustCausal.program (env.runs pk a vms q keys none))
  second := fun keys res => Observations.reader L
    (HayateRustCausal.program (env.runs pk a vms q keys (some res.finish)))

variable {env pk a vms q}

theorem recorded {f : Span α S}
    (sem : Interprets (vms w).model (vms w).effects (env.emit w) env.view w)
    (history : History (vms w).model (vms w).effects (env.emit w) u f.beforePCS ts xs) :
    ∃ past : Observations.Record α, List.Forall₂ (Observations.Read w) past xs ∧
      env.segment vms w u f (past ++ closing (argumentsAt f.pcs (env.view f.beforePCS))) := by
  obtain ⟨log,cap⟩ := Observations.exists_log (α := α) (history.trace sem).1
  exact ⟨_,cap.read,ts,xs,log,history,cap,rfl⟩

theorem deterministic.started (ordered : env.deterministic pk a vms q)
    (ok : Both cfg obj a w env.view (vms w).model (vms w).effects q.api c (vms w).start z e rot sw)
    (args : q.Arguments (vms w) c)
    (sem : Interprets (vms w).model (vms w).effects (env.emit w) env.view w)
    (one : History (vms w).model (vms w).effects (env.emit w) (vms w).start e.left.beforePCS ts xs)
    (two : History (vms w).model (vms w).effects (env.emit w) e.left.stop e.right.beforePCS us ys)
    (sizes : ∀ x ∈ xs ++ ys, fits L x) :
    ok.Started (env.drivers pk a vms q L) pk doc ts xs ys := by
  obtain ⟨left,read,first⟩ := recorded (f := e.left) sem one
  obtain ⟨right,more,second⟩ := recorded (f := e.right) sem two
  constructor
  · exact Observations.arrives read (fun _ mem => sizes _ (List.mem_append_left ys mem))
      ((ordered _ none).admits ⟨w,c,z,e,args,ok.run,rfl,first⟩)
  exact Observations.arrives more (fun _ mem => sizes _ (List.mem_append_right xs mem))
    ((ordered _ (some _)).admits
      ⟨w,c,z,e,args,ok.run,rfl,(ok.first.closed (b := true) (task := l)).symm,second⟩)

end Interface

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
