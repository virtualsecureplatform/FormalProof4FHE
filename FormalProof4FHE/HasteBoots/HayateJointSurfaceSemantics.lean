module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceSlices

@[expose] public section
/-! Sufficient local assumptions for the full u64 domain. Both reader programs, the two-opening certificate and all address choices are derived from successful Rust call histories. -/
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
variable (env : Interface α S)

structure Local (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (vm : Machine α S) : Prop where
  columns : Settings vm.model
  adaptation : Adaptation vm.model
  roots : Roster.Methods vm.model
  verifier : SizedPort obj a w env.view vm.model vm.effects
  events : Interprets vm.model vm.effects (env.emit w) env.view w
  labels : Draws.Released vm.model vm.effects (env.emit w)
  sizes : Slices vm.model vm.effects (env.emit w)

def Circuits (cfg : Suite l r) (pk : HayateStatementWords.Key)
    (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (q : Application α k) (vm : Machine α S) :=
  ∀ c z, q.Arguments vm c → ∀ e rot sw,
    ∀ ok : Both cfg obj a w env.view vm.model vm.effects q.api c vm.start z e rot sw,
    ∀ ts xs us ys,
      History vm.model vm.effects (env.emit w) vm.start e.left.beforePCS ts xs →
      History vm.model vm.effects (env.emit w) e.left.stop e.right.beforePCS us ys →
    ∃ h page doc doc', ok.RegisteredCalls q.claim pk h page doc doc' ts xs us ys ∧
      Accounting.tally ts + Accounting.tally us ≤ 2^38

structure Laws (cfg : Suite l r) (pk : HayateStatementWords.Key)
    (obj : Setup → Bool → Value α) (a : Setup) (q : Application α k)
    (vms : World → Machine α S) : Prop where
  order : env.deterministic pk a vms q
  localCalls : ∀ w, q.success (vms w) → env.Local obj a w (vms w)
  initial : ∀ w, q.success (vms w) → Application.Ready cfg pk env.ctx a w q (vms w)
  transcript : ∀ w, q.success (vms w) → ∃ app profile, Began (env.view (vms w).start) app profile
  circuits : ∀ w, q.success (vms w) → env.Circuits cfg pk obj a w q (vms w)

variable {env}

theorem Local.methods (h : env.Local obj a w vm) :
    Methods obj a w env.view vm.model vm.effects (env.emit w) :=
  ⟨h.columns,h.adaptation,h.roots,h.verifier.port,h.events,h.labels⟩

namespace Laws
variable (laws : env.Laws cfg pk obj a q vms) (run : q.success (vms w))
include laws run

theorem compiled :
    CircuitLaws cfg pk obj a w (env.drivers pk a vms q full) q (vms w) (env.emit w) env.view := by
  intro c z args e rot sw ok ts xs us ys one two
  have methods := laws.localCalls w run
  obtain ⟨h,page,doc,doc',read,bill⟩ := laws.circuits w run c z args _ _ _ ok _ _ _ _ one two
  have starts := laws.order.started (L := full) (doc := doc) ok args methods.events one two
    (fun key mem => (List.mem_append.mp mem).elim (one.slices methods.sizes key)
      (two.slices methods.sizes key))
  obtain ⟨left,right⟩ := ok.sized ((laws.initial w run).initial args)
    methods.columns methods.adaptation methods.verifier q.claim
  exact ⟨h,page,doc,doc',read,starts,Accounting.budget ok methods.events one two read
    (left.bounds (b := true) (task := l) (d := doc) ok.first)
    (right.bounds (b := false) (task := r) (d := doc') ok.second) bill⟩

theorem interpreted :
    Interpreted cfg pk obj a w (env.drivers pk a vms q full) q (vms w) := by
  obtain ⟨app,profile,origin⟩ := laws.transcript w run
  exact ⟨laws.initial w run,_,_,app,profile,(laws.localCalls w run).methods,origin,laws.compiled run⟩

theorem accepts :
    ((env.drivers pk a vms q full).submit cfg obj a).accepts cfg pk a w q.claim :=
  (laws.interpreted run).accepts full_limit run

end Laws
end Interface

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
