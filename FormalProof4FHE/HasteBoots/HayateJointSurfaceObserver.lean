module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceInstrument

@[expose] public section
/-! Obtain the instrumented adaptive evaluator from a single byte program for each ordinary or opening import. Derive the full execution cost from the note type. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1024
open Filter HayateRustUllbc
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcResult (Payload)
open InputIndexedOracle (World)
open ByteOracle.Xof (table)
open ByteOracle.Xof.Deferred.Packed.Adaptive (Program thenSome)
open HayateWide (Reads)

namespace MachineCode
namespace Erasure

variable {S T X : Type} {f : T → S} {h : Handler S} {g : Handler T}
    {lib : Imports S} {aux : Imports T} {depth fuel i j : ℕ} {x : T} {y : S}
    {mem : Heap} {xs : List Datum} {ans : Reply} {exit : End} {inv : Invocation}
    {req : Request} {pc : Option Nat} {raw : BasicBlock} {dispose : Dispose}
open HayateFlow (Cursor)
open HayateRustCalls (Call)
open Wire (Bytes)
open ByteOracle.Xof.Deferred.Packed.Adaptive (Program)
open MachineCode.Queries (Implements Delivers delivers)
open InputIndexedOracle (World)
variable {α : Type} {L : ℕ} {w : World}

abbrev Answer (α S : Type) := Reply × Base S × Note α
abbrev Action (L : ℕ) (α S : Type) := Program L (Option (Answer α S))

structure Backend (L : ℕ) (α S : Type) where
  handle : Nat → Nat → Base S → Heap → Request → Action L α S
  payload : Payload
  cleanup : Dispose

def attach (s : State α S) (r : Answer α S) := (r.1,after s r.2.1 r.2.2)

def Backend.observed (api : Backend L α S) : Queries.Library L (State α S) where
  payload := api.payload
  cleanup := api.cleanup
  foreign i j s mem req :=
    (api.handle i j (project s) mem req).map (Option.map (attach s))

/-- A local call needs only a byte program producing its own result
and note. It gets neither the previous log nor the caller's future trace. -/
structure Realizes (api : Backend L α S) (w : World) (lib : Imports (Base S))
    (note : Annotation α S) : Prop where
  payload : lib.payload = api.payload
  cleanup : lib.cleanup = api.cleanup
  response : ∀ i j s mem req ans y, lib.foreign i j s mem req = some (ans,y) →
    let tag := note i j s mem req ans y
    (api.handle i j s mem req).Gives w (some (ans,y,tag)) tag.cost

theorem lift_response {op : Action L α S} {tag : Note α} {y : Base S}
    (result : op.Gives w (some (ans,y,tag)) tag.cost) (s : State α S) :
    Delivers counter w (op.map (Option.map (attach s))) s ans (after s y tag) :=
  delivers (result.map (Option.map (attach s))) (counted s y tag).symm.le

theorem Realizes.implements {api : Backend L α S} {lib : Imports (Base S)}
    {note : Annotation α S} (h : Realizes api w lib note) :
    Implements counter w api.observed (instrument lib note) := by
  refine ⟨h.payload,h.cleanup,?_⟩
  intro i j s mem req ans y issued
  obtain ⟨⟨answer,next⟩,raw,eq⟩ := Option.map_eq_some_iff.mp issued
  cases eq
  exact lift_response (h.response i j _ _ _ _ _ raw) s

theorem Realizes.run {api : Backend L α S} {lib : Imports (Base S)}
    {note : Annotation α S} (h : Realizes api w lib note)
    {s y : Base S} (ok : children lib fuel depth i s mem xs = some (ans,y)) :
    ∃ out, (Queries.search api.observed i (decorate s Book.empty) mem xs).Gives w
      (some (ans,decorate y out)) out.queries.charge := by
  obtain ⟨log,raw⟩ := (preserves lib note s y Book.empty).mp ok
  exact ⟨log,(h.implements.return_ok raw).weaken (Nat.sub_le _ _)⟩

end Erasure

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
