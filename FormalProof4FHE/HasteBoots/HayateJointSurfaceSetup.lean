module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCompiled

@[expose] public section
/-! Field representation of a preprocessed projected verifier key. The version and hash suite travel in the API wrapper. A single parameter accessor suffices for both roles. -/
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

namespace KeyFields
variable {data : HayateSetupBytes.Setup} {d : Digest}

def switching (key : HayateSetupBytes.Switching) : Value α :=
  .fields [.fields [.word 1024,.word 728,.word 5,.word 1],
    Values.digest key.1,Values.roots (List.ofFn key.2)]

def inner (key : HayateSetupBytes.Setup) : Value α :=
  .fields [.fields [.word 1024,.word 728,.word 8,.word 5,.word 1,.word 1],
    .fields [Values.roots (List.ofFn key.1),Values.digest key.2.1,.word 1024,.word 728,.word 8],
    switching key.2.2,.variant 0 []]

def verifier (d : Digest) (key : HayateSetupBytes.Setup) : Value α :=
  .fields [.fields [Values.digest d],.bytes (HayateSetupBytes.suite.map Fin.val),inner key]

theorem represented (data : HayateSetupBytes.Setup) :
    Inner (inner (α := α) data) data := ⟨rfl,rfl,rfl,rfl⟩

theorem rotation (data : HayateSetupBytes.Setup) :
    Columns.Public true (inner (α := α) data) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change ((Values.roots (α := α) (List.ofFn data.1)).len = 16)
  simp [Values.roots,Value.len]

theorem keySwitch (data : HayateSetupBytes.Switching) :
    Columns.Public false (switching (α := α) data) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change ((Values.roots (α := α) (List.ofFn data.2)).len = 13)
  simp [Values.roots,Value.len]

theorem trusted (ctx : Contexts) (a : Setup) (w : World) (pk : HayateStatementWords.Key) (d : Digest) :
    Trusted (verifier (α := α) d (ctx.data a w pk)) ctx a w pk :=
  represented _

theorem publicKey {bundle : Value α}
    (read : ∀ ps, HayateRustEntry.Applied m HayateRustEntry.param bundle ps →
      Parameters true (ps.get 0) ∧ Parameters false ((ps.get 8).get 0)) :
    Public m bundle (verifier d data) :=
  ⟨read,rotation data,keySwitch data.2.2⟩

theorem prepared (setup : vm.setup = verifier d (ctx.data a w pk))
    (read : ∀ ps, HayateRustEntry.Applied vm.model HayateRustEntry.param q.bundle ps →
      Parameters true (ps.get 0) ∧ Parameters false ((ps.get 8).get 0))
    (registered : Registered q.api cfg.version k q.input) :
    Application.Ready cfg pk ctx a w q vm := by
  refine ⟨?_,registered,?_⟩
  · rw [setup]
    exact publicKey read
  rw [setup]
  exact trusted _ _ _ _ _

end KeyFields

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
