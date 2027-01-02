module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderCountCast

@[expose] public section
/-! Use the gate count already checked by each role at the header's physical slot. -/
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

def CountField (bucket : Heap) (k : Nat) : HeaderSite → Prop
  | .direct | .single => True
  | .fused => bucket (.localSlot 155) = .bits k
  | .prefixed => bucket (.localSlot 175) = .bits k
  | .batched => bucket (.localSlot 227) = .bits k

theorem RotationNumbers.header (nums : RotationNumbers lib pick entry k)
    (small : k ≤ 1024) (std : PreludeMethods lib radix other)
    (reached : ReachedTuple lib pick entry (headerSite true v) mem bucket taken) :
    CountField bucket k (headerSite true v) := by
  obtain ⟨_,_,_,_,_,_,reach,prior,at₀,_⟩ := reached
  have site : (headerSite true v).site = (role true v,headerPC true v) := by cases v <;> rfl
  rw [site] at reach prior
  obtain ⟨_,_,before,ops,held⟩ := context_held (v := v) std prior at₀
  have counts := nums _ _ _ _ _ _ _ _ _ reach before (by cases v <;> decide +kernel)
  cases v
  · trivial
  · exact (held.slot_eq (d := 155) (by decide)).trans
      (fused_count_word small ops (counts.gates nofun))
  exact (held.slot_eq (d := 175) (by decide)).trans
    (prefix_count_word small ops (counts.gates nofun))

theorem KeyOrigin.batched_count (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (small : k ≤ 1024) (reached : ReachedTuple lib pick entry .batched mem bucket taken) :
    CountField bucket k .batched := by
  obtain ⟨_,_,_,_,_,_,reach,prior,at₀,_⟩ := reached
  have start := (init.frame (solo := false) reach nofun).1
  have live := init.storage.key_live (j := 107) start std read prior (by decide +kernel)
  exact switch_count_word small at₀ (live.gates rfl)

theorem KeyOrigin.header_count (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (nums : RotationNumbers lib pick entry k) (small : k ≤ 1024)
    (reached : ReachedTuple lib pick entry (headerSite b v) mem bucket taken) :
    CountField bucket k (headerSite b v) := by
  cases b
  · cases v
    · trivial
    · exact init.batched_count std read small reached
    exact init.batched_count std read small reached
  exact nums.header small std reached

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
