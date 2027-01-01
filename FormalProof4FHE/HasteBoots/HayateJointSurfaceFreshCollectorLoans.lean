module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectorInputs

@[expose] public section
/-! Account for slice lengths, argument moves and the writes that return borrowed slices. -/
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
theorem PureStep.saved_locals
    (step : PureStep i j d f mem after middle ev)
    (ok : keepsArgs keep i j = true) (diff : d ∉ keep) :
    Loop.Wiring.Kept keep middle after := by
  rw [step.post]
  exact (step.arguments _ ok).write _ diff

theorem PureStep.borrowed
    (step : PureStep i j d derefVec mem after middle ev)
    (ref : middle (.localSlot src) = .pointer ptr none)
    (arg : carries i j 0 src = true) (safe : keeps [] i j = true)
    (outer : Loop.Wiring.Outer ptr) :
    ∃ rows, ptr.load mem = some (.vector rows) ∧
      after (.localSlot d) = .pointer ptr (some rows.length) := by
  obtain ⟨rs,got,val⟩ := vector_argument step.answer
    ((step.moved 0 src arg).trans (congrArg some ref))
  exact ⟨rs,((step.saved _ safe).load outer).symm.trans got,step.stored.trans val⟩

theorem PureStep.columns
    (step : PureStep i j d derefVec mem after middle ev)
    (ref : middle (.localSlot src) = .pointer (.root (.localSlot idx)) none)
    (arg : carries i j 0 src = true) (safe : keeps [idx] i j = true) (diff : d ≠ idx) :
    ∃ rows, mem (.localSlot idx) = .vector rows ∧
      after (.localSlot d) = .pointer (.root (.localSlot idx)) (some rows.length) := by
  obtain ⟨rows,got,_,val⟩ :=
    stage_borrow step ((step.moved 0 src arg).trans (congrArg some ref)) safe diff
  exact ⟨rows,got,val⟩

theorem full_outer (hold : Loop.Wiring.Kept keep mem after) (out : Loop.Wiring.Outer ptr)
    (load : ptr.load mem = some (.vector rows))
    (eq : xs[n]? = some (.pointer ptr (some rows.length))) : FullView after ptr xs[n]? :=
  ⟨_,(hold.load out).trans load,eq⟩

theorem full_local (hold : Loop.Wiring.Kept keep mem after) (live : idx ∈ keep)
    (load : mem (.localSlot idx) = .vector rows)
    (eq : xs[n]? = some (.pointer (.root (.localSlot idx)) (some rows.length))) :
    FullView after (.root (.localSlot idx)) xs[n]? := by
  refine ⟨rows,?_,eq⟩
  rw [Addr.load,hold.slot_eq live,load]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
