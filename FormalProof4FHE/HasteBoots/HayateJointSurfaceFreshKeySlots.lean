module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKeyCopy

@[expose] public section
/-! Locate all four public switching dimensions in each generated checker block. -/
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
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {src dst ty off : Nat} {place : Place}
variable {solo : Bool}
def keySite (solo : Bool) : ScheduleSite := if solo then .singleKey else .batchKey
def keyPointer (solo : Bool) := if solo then 8 else 46
def keyDigitSlot (solo : Bool) := if solo then 54 else 47
def keyWord (solo : Bool) := if solo then 348 else 530
def keyCopies (solo : Bool) := if solo then [348,349,350] else [530,531,532,533]

structure KeyReady (solo : Bool) (k : Nat) (mem : Heap) : Prop where
  setup : ∃ a, mem (.localSlot (keyPointer solo)) = .pointer a none ∧
    Loop.Wiring.Outer a ∧ a.load mem = some keyConfig
  digits : mem (.localSlot (keyDigitSlot solo)) = .bits 13
  direct : solo = true → k = 1
  batch : solo = false → mem (.localSlot 8) = .bits k

structure KeyWords (solo : Bool) (k : Nat) (mem : Heap) : Prop where
  ring : mem (.localSlot (keyWord solo)) = .bits 1024
  lwe : mem (.localSlot (keyWord solo + 1)) = .bits 728
  digits : mem (.localSlot (keyWord solo + 2)) = .bits 13
  direct : solo = true → k = 1
  batch : solo = false → mem (.localSlot 533) = .bits k

theorem KeyWords.kept (live : KeyWords solo k mem)
    (held : Loop.Wiring.Kept (keyCopies solo) mem after) : KeyWords solo k after := by
  refine ⟨(held.slot_eq (by cases solo <;> decide)).trans live.ring,
    (held.slot_eq (by cases solo <;> decide)).trans live.lwe,
    (held.slot_eq (by cases solo <;> decide)).trans live.digits,live.direct,?_⟩
  rintro rfl
  exact (held.slot_eq (by decide)).trans (live.batch rfl)

theorem KeyReady.copied (start : KeyReady solo k mem)
    (ops : Locals (keySite solo).borrow.path.method (keySite solo).borrow.path.borrow mem after) :
    KeyWords solo k after := by
  obtain ⟨ptr,ref,out,loaded⟩ := start.setup
  refine ⟨?_,?_,?_,start.direct,?_⟩
  · exact copied_size (ty := if solo then 32088 else 41396) (off := if solo then 15 else 12)
      ops ref out loaded (.inl ⟨rfl,rfl⟩) (by cases solo <;> rfl) (by cases solo <;> rfl)
  · exact copied_size (ty := if solo then 32088 else 41396) (off := if solo then 17 else 14)
      ops ref out loaded (.inr ⟨rfl,rfl⟩) (by cases solo <;> rfl) (by cases solo <;> rfl)
  · exact copied_slot (off := if solo then 19 else 16) ops start.digits
      (by cases solo <;> rfl) (by cases solo <;> rfl)
  rintro rfl
  exact copied_slot (off := 18) ops (start.batch rfl) rfl rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
