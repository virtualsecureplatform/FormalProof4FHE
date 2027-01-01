module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectDirect
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectSingleKey
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectFused
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectPrefixed
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectBatchKey

@[expose] public section
/-! Connect each observed collector request to full views of the proof vectors and the local key columns. -/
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
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcStore (replace root_eq)
variable {src dst tmp off ty ty' : Nat} {place : Place}
open Loop.Wiring.Prelude (Radix GateSlice)
open Loop (indexAt countWith)
open Parents (Main rotation switching Front)
variable {solo : Bool} {packet : Datum} {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
def ScheduleSite.protectedSlots (s : ScheduleSite) := [s.payloadSlot,s.columnsSlot]

theorem VectorLoans.inputs (loans : VectorLoans lib)
    (walk : Walk lib s.path.method s.inputs mem after)
    (send : PreparedAt s.path.method s.collectPC after middle ev)
    (ref : mem (.localSlot s.payloadSlot) = .pointer ptr none) (out : Loop.Wiring.Outer ptr) :
    CollectorInputs s ptr ev.taken ev.request.values ∧
      Loop.Wiring.Kept s.protectedSlots mem ev.taken := by
  cases s with
  | direct => exact direct_inputs loans walk send ref out
  | singleKey => exact singleKey_inputs loans walk send ref out
  | fused => exact fused_inputs loans walk send ref out
  | prefixed => exact prefixed_inputs loans walk send ref out
  | batchKey => exact batchKey_inputs loans walk send ref out

theorem VectorLoans.request (loans : VectorLoans lib)
    (seen : Occurs ps s.collectPC p)
    (run : Execution (handler lib fuel depth) lib.cleanup s.path.method post y
      (some 0) origin x ps) (event : p.event = some ev) :
    ∃ m, Before lib s.path.method s.startPC origin m ∧
      ∀ a, m (.localSlot s.payloadSlot) = .pointer a none → Loop.Wiring.Outer a →
        CollectorInputs s a ev.taken ev.request.values ∧ Loop.Wiring.Kept s.protectedSlots m ev.taken := by
  obtain ⟨m,prior,walk⟩ := collect_walk (seen.prefix_run run)
  obtain ⟨mid,send⟩ := prepared_at (seen.valid run) seen.pc event
  exact ⟨m,prior,fun _ ref out => loans.inputs walk send ref out⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
