module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderKeyRead

@[expose] public section
/-! The selected 32-bit or 64-bit gate counter cannot wrap at the configured batch limit. -/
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
open Parents (mainAddress switchAddress atCell Pass)
open NativeRootMessage (Digest)
open HayateRustUllbcHeap (Root)
open HayateSetupBytes (Roots Switching)
variable {front : Bool} {pub : HayateSetupBytes.Setup} {sw : Switching}
    {ren : Root → Root} {bucket : Heap} {fields₀ : HeaderData}
open Parents (localPointer transfer Slicing)
variable {pre : Bool} {m₀ : Heap}
open Loop.Wiring.Scratch (operation locals_kept)
open Loop.Wiring.Prelude (leavesSafe safe_leave)
variable {pcs : List Nat} {m mid : Heap} {ev₀ : Receipt} {h : HeaderSite}
open HayateRustUllbcEval (unsigned)
open HayateRustUllbc (Size)
variable {sz : Size}

theorem unsigned_count (small : k ≤ 1024) :
    unsigned .u64 (unsigned .usize k) = k ∧ unsigned .u32 (unsigned .usize k) = k := by
  change k % 2^64 % 2^64 = k ∧ k % 2^64 % 2^32 = k
  rw [Nat.mod_eq_of_lt (show k < 2^64 by omega),Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show k < 2^32 by omega)]
  exact ⟨rfl,rfl⟩

theorem fused_count_word (small : k ≤ 1024) (ops : Locals 6 92 mem mid)
    (len : mem (.localSlot 11) = .bits k) : mid (.localSlot 155) = .bits k := by
  have eq : mid (.localSlot 155) = .bits (unsigned .u64 (unsigned .usize k)) := by
    refine ops.extract (lo := 20) (len := 2) len rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  rw [eq,(unsigned_count small).1]

theorem prefix_count_word (small : k ≤ 1024) (ops : Locals 7 136 mem mid)
    (len : mem (.localSlot 11) = .bits k) : mid (.localSlot 175) = .bits k := by
  have eq : mid (.localSlot 175) = .bits (unsigned .u32 (unsigned .usize k)) := by
    refine ops.extract (lo := 20) (len := 2) len rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  rw [eq,(unsigned_count small).2]

theorem switch_count_word (small : k ≤ 1024) (ops : ToHeader .batched mem bucket)
    (len : mem (.localSlot 8) = .bits k) : bucket (.localSlot 227) = .bits k := by
  have eq : bucket (.localSlot 227) = .bits (unsigned .u64 (unsigned .usize k)) := by
    refine ops.extract (lo := 22) (len := 2) len rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  rw [eq,(unsigned_count small).1]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
