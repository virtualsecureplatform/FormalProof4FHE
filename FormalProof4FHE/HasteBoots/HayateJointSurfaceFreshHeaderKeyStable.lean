module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderMoveAll

@[expose] public section
/-! Both verified keys contain only data and are unchanged by heap relocation. -/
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

theorem stamp_fixed (ren : Root → Root) (d : Digest) : value ren (stampCell d) = stampCell d := by
  have bytes (bs : List Nat) : value ren (.array (bs.map Datum.bits)) = .array (bs.map Datum.bits) := by
    simp only [value,map_eq,List.map_map]
    rfl
  rw [stampCell,value,map_eq,List.map_cons,bytes]
  rfl

theorem header_roots_fixed (ren : Root → Root) (ds : Roots n) :
    value ren (headerArray rootWord ds) = headerArray rootWord ds := by
  rw [headerArray,headerList,value,map_eq,List.map_map]
  simp only [Function.comp_def,root_fixed]

theorem switch_fixed (ren : Root → Root) (sw : Switching) :
    value ren (switchCell sw) = switchCell sw := by
  rw [switchCell,value,map_eq,List.map_cons,List.map_cons,List.map_cons,stamp_fixed,
    header_roots_fixed]
  rfl

theorem setup_fixed (ren : Root → Root) (pub : HayateSetupBytes.Setup) :
    value ren (keyCell pub) = keyCell pub := by
  rw [keyCell,value,map_eq,List.map_cons,List.map_cons,List.map_cons,switch_fixed]
  have fields (ds : Roots 16) (id₀ : Digest) :
      value ren (.data 67 none [headerArray rootWord ds,stampCell id₀,.bits 1024,.bits 728,.bits 8]) =
        .data 67 none [headerArray rootWord ds,stampCell id₀,.bits 1024,.bits 728,.bits 8] := by
    rw [value,map_eq,List.map_cons,List.map_cons,header_roots_fixed,stamp_fixed]
    rfl
  rw [fields]
  rfl

theorem switch_loaded (atKey : ptr.load mem = some (keyCell pub)) :
    (switchAddress ptr).load mem = some (switchCell pub.2.2) := by
  rw [switchAddress,Addr.load,atKey]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
