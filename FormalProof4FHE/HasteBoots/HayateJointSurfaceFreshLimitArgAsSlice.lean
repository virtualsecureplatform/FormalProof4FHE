module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgInterval

@[expose] public section
/-! Read the actual Vec::as_slice at the canonical request block and retain the vector owner. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)

open HayateRustMir (events)
open HayateRustSimulation (events_append)
open HayateRustUllbcHeap (Root)
open Loop (outgoing outgoing_step)
open Erasure (State)
variable {T : Type} {l limit remaining : Nat} {D : Type} {mark : D} {pc : Option Nat}
    {ps₀ : List (Passage S)} {rule : Nat → Heap → Nat → Prop}
    {origin : Heap} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
variable {start stop : State α T} {path : List (Passage (State α T))}
    {dst src : Nat}
variable {g : DigestLoop} {part part' : LoopPart}
variable {v₀ : LoopBound} {s₀ : Nat}
open Parents (mutableAt)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop.Wiring (Wired)
open Loop (quiet_frame producer)
open HayateRustUllbcEffects (Change effects)
open HayateRustUllbcStore (away replace root_eq)
variable {r : Nat} {cs : List Change} {w : Datum}

open Loop.Wiring.Prelude (Walk)
open Parents (readPart)
variable {ℓ tx size : Nat}
open HayateRustUllbcEffects (base)
variable {f : PureFn}
open Parents (Nested)
open HayateRustUllbc (BasicBlock Invocation)
open HayateRustVerifiers (role)
variable {inv : Invocation} {bb : BasicBlock} {it : DigestIter}
    {b : Bool} {v : Entry} {api : Surface} {a₀ a₁ : Addr}
variable {rows slots : List Datum} {cell cfg : Datum} {root : Root} {pcs : List Nat}

def PreparedRequests (m : Heap) :=
  ∃ n, RequestCell (.localSlot 8) n m ∧
    m (.localSlot 27) = .pointer (.root (.localSlot 8)) (some n)

def RequestVector (d : Nat) (m : Heap) :=
  ∃ rows, m (.localSlot d) = .vector rows ∧ RequestShape rows

theorem prepared_requests (reader : ReadOnlyAt lib 24 22 derefVec)
    (run : Transition lib 24 22 mem after) (valid : RequestVector 8 mem) :
    PreparedRequests after := by
  obtain ⟨rows,stored,shape⟩ := valid
  obtain ⟨mid,ev,step⟩ := pure_step (d := 27) (fn := 1331) run reader (by decide +kernel)
  have ref : mid (.localSlot 28) = Parents.localPointer 8 := by
    have ops := step.ops
    exact ops.extract (lo := 6) (len := 1) stored (by decide +kernel) (fun _ _ => rfl)
  have value₀ := ((step.saved [8] (by decide +kernel)).slot_eq List.mem_cons_self).trans stored
  obtain ⟨ys,load,ans⟩ := vector_argument step.answer
    ((step.moved 0 28 (by decide +kernel)).trans (congrArg some ref))
  change (Addr.root (.localSlot 8)).load _ = _ at load
  rw [Addr.load,value₀] at load
  cases load
  refine ⟨rows.length,⟨rows,?_,rfl,shape⟩,step.stored.trans ans⟩
  rw [step.post]
  exact (away (by decide)).trans value₀

theorem PreparedRequests.held (data : PreparedRequests mem)
    (saved : RowKept [6,8,27] ℓ mem after) : PreparedRequests after := by
  obtain ⟨n,stored,ptr⟩ := data
  exact ⟨n,stored.preserved (saved.slot_eq (by decide)),(saved.slot_eq (by decide)).trans ptr⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
