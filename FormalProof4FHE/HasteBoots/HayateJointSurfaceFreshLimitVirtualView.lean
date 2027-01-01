module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitVirtualResult

@[expose] public section
/-! Check both dereferences and the slice reborrow before verify_stacked_virtual. -/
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
variable {a₂ : Addr} {mid : Heap} {out : Datum} {srcTag dstTag fn : Nat}
    {cols : List Datum} {payload : Datum} {sourceRows : List Datum}
variable {site : Bool} {response : Datum} {names : List Nat}
    {width : Nat} {spec : Fin n → HayateLookupRequests.Spec width}

def StackView (b : Bool) (d : Nat) (m : Heap) :=
  ∃ n, RequestCell (.localSlot (stackReg b 161)) n m ∧
    m (.localSlot (stackReg b d)) =
      .pointer (.root (.localSlot (stackReg b 161))) (some n)

set_option maxRecDepth 96000 in
theorem VirtualMethods.borrow (methods : VirtualMethods lib)
    (tr : Transition lib (stackFrame b) (stackPC b 110) mem after)
    (built : RequestVector (stackReg b 161) mem) : StackView b 182 after := by
  obtain ⟨rows,stored,shape⟩ := built
  obtain ⟨mid,ev,step⟩ := pure_step (d := stackReg b 182) (fn := 372)
    tr (methods.requests b) (by cases b <;> decide +kernel)
  have ref : mid (.localSlot (stackReg b 183)) = Parents.localPointer (stackReg b 161) :=
    step.ops.extract (lo := 19) (len := 2) stored (by cases b <;> decide +kernel)
      (fun _ _ => by cases b <;> rfl)
  obtain ⟨cols,held,ptr⟩ := step.columns ref (by cases b <;> decide +kernel)
    (by cases b <;> decide +kernel) (by cases b <;> decide)
  rw [held] at stored
  cases stored
  refine ⟨_,⟨rows,?_,rfl,shape⟩,ptr⟩
  rw [step.post,away (by cases b <;> decide)]
  exact ((step.saved [stackReg b 161] (by cases b <;> decide +kernel)).slot_eq
    List.mem_cons_self).trans held

theorem VirtualMethods.reborrow (methods : VirtualMethods lib)
    (tr : Transition lib (stackFrame b) (stackPC b 116) mem after)
    (view : StackView b 182 mem) : StackView b 181 after := by
  obtain ⟨n,cell,ptr⟩ := view
  obtain ⟨_,_,step⟩ := pure_step (d := stackReg b 186) (fn := 373)
    tr (methods.forms b) (by cases b <;> decide +kernel)
  have slice := step.ops.slice (lo := 0) (dst := stackReg b 181)
    (a := if b then 22402 else 22400) (b := 19642) (c := 533)
    (e := if b then 22401 else 55185) ptr (by cases b <;> decide +kernel)
    (by cases b <;> rfl)
  have preserved := step.saved_locals (keep := [stackReg b 181])
    (by cases b <;> decide +kernel) (by cases b <;> decide)
  refine ⟨n,cell.preserved ?_,(preserved.slot_eq List.mem_cons_self).trans slice⟩
  rw [step.post,away (by cases b <;> decide)]
  exact (step.saved [stackReg b 161] (by cases b <;> decide +kernel)).slot_eq List.mem_cons_self


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
