module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePortMemory

@[expose] public section
/-! Construct a common verifier for just the selected executions of a measured Rust submission. Replay one accepted pair without any assumptions about unrelated graph paths. -/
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

namespace Interface

abbrev Selection (α S : Type) := World → Trace α S → Prop

variable (env : Interface α S) (pk : HayateStatementWords.Key) (a : Setup)
    (vms : World → Machine α S) (allowed : Selection α S)

/-- Compare two segments only when both have been selected for replay.
Neither the argument frame nor the underlying graph model is an oracle. -/
def issued (keys : Roots) (prior : Option Cursor) : Language (Action α) Answer := fun log =>
  ∃ w e, allowed w e ∧ env.ctx.roots a w pk = keys ∧
    match prior with
    | none => env.segment vms w (vms w).start e.left log
    | some cursor => env.view e.left.stop = cursor ∧ env.segment vms w e.left.stop e.right log

def ordered := ∀ keys prior, Causal (env.issued pk a vms allowed keys prior)

def replay : Game.ReaderPair α where
  ctx := env.ctx
  first := fun keys => Observations.reader full
    (HayateRustCausal.program (env.issued pk a vms allowed keys none))
  second := fun keys res => Observations.reader full
    (HayateRustCausal.program (env.issued pk a vms allowed keys (some res.finish)))

variable {env pk a vms allowed}

theorem ordered.restrict {smaller : Selection α S} (h : env.ordered pk a vms allowed)
    (sub : ∀ w e, smaller w e → allowed w e) : env.ordered pk a vms smaller := by
  intro keys prior
  apply HayateRustCausal.restrict (h keys prior)
  rintro log ⟨w,e,ok,rest⟩
  exact ⟨w,e,sub w e ok,rest⟩

variable (order : env.ordered pk a vms allowed) (chosen : allowed w e)
    (ok : Both cfg obj a w env.view (vms w).model (vms w).effects s c (vms w).start z e rot sw)
    (calls : env.Local obj a w (vms w))
    (one : History (vms w).model (vms w).effects (env.emit w) (vms w).start e.left.beforePCS ts xs)
    (two : History (vms w).model (vms w).effects (env.emit w) e.left.stop e.right.beforePCS us ys)
include order chosen ok calls one two

theorem ordered.start : ok.Started (env.replay pk a vms allowed) pk doc ts xs ys := by
  obtain ⟨left,read,first⟩ := recorded (f := e.left) calls.events one
  obtain ⟨right,more,second⟩ := recorded (f := e.right) calls.events two
  constructor
  · exact Observations.arrives read (one.slices calls.sizes)
      ((order _ none).admits ⟨w,e,chosen,rfl,first⟩)
  exact Observations.arrives more (two.slices calls.sizes)
    ((order _ (some _)).admits
      ⟨w,e,chosen,rfl,(ok.first.closed (b := true) (task := l)).symm,second⟩)

theorem ordered.accepts (init : Initial cfg pk env.ctx a w (vms w).model s c)
    (cursor : Began (env.view (vms w).start) app profile)
    (read : ok.RegisteredCalls claim pk header page doc doc' ts xs us ys)
    (tally : Accounting.tally ts + Accounting.tally us ≤ 2^38) :
    ((env.replay pk a vms allowed).submit cfg obj a).accepts cfg pk a w claim := by
  have starts := order.start (doc := doc) chosen ok calls one two
  obtain ⟨left,right⟩ := ok.sized init calls.columns calls.adaptation calls.verifier claim
  exact ok.accepts calls.methods init cursor full_limit one two starts
    (Accounting.budget ok calls.events one two read
      (left.bounds (b := true) (task := l) (d := doc) ok.first)
      (right.bounds (b := false) (task := r) (d := doc') ok.second) tally) read

end Interface

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
