module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMethods

@[expose] public section
/-! Determinacy and byte-reader implementation for the Rust verifier's imported operations. -/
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
open Notice (Execution)
variable {e' : Execution task a w} {op : Opening task.r} {payload : task.P}
    {bs : Bytes}
open MachineCode (Imports)
open MachineCode.Erasure (Note Backend Realizes Annotation decorate)
open HayateRustUllbcHeap (Heap)
open HayateRustUllbcCall (Request)
open HayateRustUllbcCall renaming Reply → RawReply
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcResult (Payload)
variable {entry exit : Base T} {ans : RawReply} {tag : Note α}

/-- A deterministic method table over evaluated Rust operands. -/
structure Router (α T : Type) where
  select : Nat → Nat → Base T → Heap → Request → Method α T
  payload : Payload
  cleanup : Dispose

namespace Method

theorem Responds.unique {method : Method α T} {ans' : RawReply} {exit' : Base T}
    {tag' : Note α} (x : method.Responds obj a w entry ans exit tag)
    (y : method.Responds obj a w entry ans' exit' tag') :
    ans = ans' ∧ exit = exit' ∧ tag = tag' := by
  obtain ⟨_,h,k⟩ := (x.gives.and y.gives).exists
  simpa only [Option.some.injEq,Prod.mk.injEq] using h.1.symm.trans k.1

def run (method : Method α T) (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (s : Base T) : Option (MachineCode.Erasure.Answer α T) :=
  if h : ∃ r : MachineCode.Erasure.Answer α T, method.Responds obj a w s r.1 r.2.1 r.2.2
  then some h.choose else none

theorem run_iff {method : Method α T} :
    method.run obj a w entry = some (ans,exit,tag) ↔ method.Responds obj a w entry ans exit tag := by
  rw [run]
  split
  next h =>
    constructor
    · intro eq
      have yes := h.choose_spec
      rw [Option.some.inj eq] at yes
      exact yes
    intro pass
    obtain ⟨x,y,z⟩ := h.choose_spec.unique pass
    rw [← x,← y,← z]
  next no =>
    exact ⟨fun h => by contradiction,fun h => False.elim (no ⟨(ans,exit,tag),h⟩)⟩

end Method

namespace Router

variable (router : Router α T)

def backend (obj : Setup → Bool → Value α) (a : Setup) : Backend full α T where
  handle i j s mem req := (router.select i j s mem req).read obj a s
  payload := router.payload
  cleanup := router.cleanup

def note (obj : Setup → Bool → Value α) (a : Setup) (w : World) : Annotation α T :=
  fun i j s mem req _ _ =>
    match (router.select i j s mem req).run obj a w s with
    | some (_,_,tag) => tag
    | none => .ordinary [] []

def imports (obj : Setup → Bool → Value α) (a : Setup) (w : World) : Imports (Base T) where
  foreign i j s mem req := ((router.select i j s mem req).run obj a w s).map fun r => (r.1,r.2.1)
  payload := router.payload
  cleanup := router.cleanup

/-- Every successful native import has a matching entry in the method
table. A rejected request needs no successful reply. -/
structure Handles (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (lib : Imports (Base T)) : Prop where
  payload : lib.payload = router.payload
  cleanup : lib.cleanup = router.cleanup
  response : ∀ i j s mem req ans y, lib.foreign i j s mem req = some (ans,y) →
    ∃ tag, (router.select i j s mem req).Responds obj a w s ans y tag

theorem handles : router.Handles obj a w (router.imports obj a w) := by
  refine ⟨rfl,rfl,?_⟩
  intro i j s mem req ans y ok
  obtain ⟨⟨answer,next,tag⟩,run,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  exact ⟨tag,Method.run_iff.mp run⟩

variable {router} {lib : Imports (Base T)}

theorem Handles.realizes (ok : router.Handles obj a w lib) :
    Realizes (router.backend obj a) w lib (router.note obj a w) := by
  refine ⟨ok.payload,ok.cleanup,?_⟩
  intro i j s mem req ans y ret
  obtain ⟨tag,run⟩ := ok.response i j s mem req ans y ret
  simp only [note,Method.run_iff.mpr run]
  exact run.gives

theorem Handles.exact {i j : ℕ} {mem : Heap} {req : Request}
    (ok : router.Handles obj a w lib)
    (result : lib.foreign i j entry mem req = some (ans,exit)) :
    (router.imports obj a w).foreign i j entry mem req = some (ans,exit) := by
  obtain ⟨tag,run⟩ := ok.response i j entry mem req ans exit result
  simp only [imports,Method.run_iff.mpr run,Option.map_some]

end Router

end Logged

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
