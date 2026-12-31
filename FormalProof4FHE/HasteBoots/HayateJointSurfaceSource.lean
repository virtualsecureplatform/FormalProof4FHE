module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePair

@[expose] public section
/-! Success at a public projected PBS entry point. Only the four supplied arguments and a successful run occur in this predicate. The interpretation of operations and the circuit invariants are separate proof obligations. -/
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

structure Application (α : Type) (k : ℕ) where
  api : Surface
  bundle : Value α
  input : Value α
  proof : Value α
  claim : Circuit.Statement k

structure Machine (α S : Type) where
  model : Model α
  effects : Effects α S
  setup : Value α
  start : S

namespace Application
variable (q : Application α k) (vm : Machine α S)

structure Arguments (c : Call α) : Prop where
  bundle : c.arg 0 = q.bundle
  setup : c.arg 1 = vm.setup
  data : c.arg 2 = q.input
  proof : c.arg 3 = q.proof

def success := ∃ c z, q.Arguments vm c ∧
  Run library vm.model vm.effects (.body (rootId q.api)) c vm.start z

structure Ready (cfg : Suite l r) (pk : HayateStatementWords.Key) (ctx : Contexts)
    (a : Setup) (w : World) (q : Application α k) (vm : Machine α S) : Prop where
  parameters : Public vm.model q.bundle vm.setup
  count : Registered q.api cfg.version k q.input
  key : KeyFields.Trusted vm.setup ctx a w pk

variable {q vm}

theorem Ready.initial (pre : Ready cfg pk ctx a w q vm) (args : q.Arguments vm c) :
    Initial cfg pk ctx a w vm.model q.api c := by
  constructor
  · rw [args.bundle,args.setup]
    exact pre.parameters
  · rw [args.data]
    exact pre.count
  rw [args.setup]
  exact pre.key

end Application

variable {q : Application α k} {vm : Machine α S}

/-- The field, publication and local reader obligations on an execution of
the ordinary parts of both circuits. There is no input report, challenge
vector, PCS certificate, or assumption on the correctness of the claim. -/
def CircuitLaws (cfg : Suite l r) (pk : HayateStatementWords.Key)
    (obj : Setup → Bool → Value α) (a : Setup) (w : World) (p : Drivers L α D E)
    (q : Application α k) (vm : Machine α S) (out : Emission α S)
    (view : S → HayateFlow.Cursor) :=
  ∀ c z, q.Arguments vm c → ∀ e rot sw,
    ∀ ok : Both cfg obj a w view vm.model vm.effects q.api c vm.start z e rot sw,
    ∀ ts xs us ys, History vm.model vm.effects out vm.start e.left.beforePCS ts xs →
      History vm.model vm.effects out e.left.stop e.right.beforePCS us ys →
    ∃ h page doc doc', ok.RegisteredCalls q.claim pk h page doc doc' ts xs us ys ∧
      ok.Started p pk out doc ts xs ∧ ok.Fits L doc doc' ts xs us ys

theorem from_source (limit : 2^27+L < lengthLimit)
    (methods : Methods obj a w view vm.model vm.effects out)
    (pre : Application.Ready cfg pk p.ctx a w q vm)
    (cursor : Began (view vm.start) app profile)
    (circuits : CircuitLaws cfg pk obj a w p q vm out view)
    (run : q.success vm) :
    (p.submit cfg obj a).accepts cfg pk a w q.claim := by
  obtain ⟨c,z,args,success⟩ := run
  have init := pre.initial args
  obtain ⟨e,rot,sw,ok⟩ := openings cfg q.claim methods.columns methods.adaptation
    init.publicData init.registered methods.verifier success
  obtain ⟨ts,xs,us,ys,one,two⟩ := ok.run.record methods.events
  obtain ⟨_,_,_,_,read,start,room⟩ := circuits _ _ args _ _ _ ok _ _ _ _ one two
  exact ok.accepts methods init cursor limit one two start room read

def Interpreted (cfg : Suite l r) (pk : HayateStatementWords.Key)
    (obj : Setup → Bool → Value α) (a : Setup) (w : World) (p : Drivers L α D E)
    (q : Application α k) (vm : Machine α S) :=
  Application.Ready cfg pk p.ctx a w q vm ∧
  ∃ out view app profile, Methods obj a w view vm.model vm.effects out ∧
    Began (view vm.start) app profile ∧ CircuitLaws cfg pk obj a w p q vm out view

theorem Interpreted.accepts (h : Interpreted cfg pk obj a w p q vm)
    (limit : 2^27+L < lengthLimit) (run : q.success vm) :
    (p.submit cfg obj a).accepts cfg pk a w q.claim := by
  obtain ⟨pre,_,_,_,_,methods,cursor,contracts⟩ := h
  exact from_source limit methods pre cursor contracts run

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
