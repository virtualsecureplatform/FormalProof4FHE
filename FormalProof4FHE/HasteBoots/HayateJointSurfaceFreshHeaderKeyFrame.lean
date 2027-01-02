module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderKeyStable

@[expose] public section
/-! Carry the entire setup, including the configuration and context digests, between method frames. -/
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

structure FullSetup (mem : Heap) (p : Addr) (pub : HayateSetupBytes.Setup) : Prop where
  out : Loop.Wiring.Outer p
  load : p.load mem = some (keyCell pub)

theorem FullSetup.enter (data : FullSetup mem ptr pub) (copy : ambient i mem after) :
    FullSetup after (migrate push ptr) pub := by
  have moved := copy.load data.out data.load
  rw [setup_fixed] at moved
  exact ⟨outer_push _,moved⟩

theorem FullSetup.preserved (data : FullSetup mem ptr pub) (h : Existing mem after) :
    FullSetup after ptr pub :=
  ⟨data.out,h.load data.out data.load⟩

theorem FullSetup.kept (data : FullSetup mem ptr pub) (h : Loop.Wiring.Kept keep mem after) :
    FullSetup after ptr pub :=
  ⟨data.out,(h.load data.out).trans data.load⟩

def HoldsSetup (front : Bool) (mem : Heap) (pub : HayateSetupBytes.Setup) :=
  ∃ a, mem (.localSlot 2) = .pointer a none ∧ FullSetup mem (if front then mainAddress a else a) pub

theorem HoldsSetup.kept (data : HoldsSetup front mem pub) (h : Existing mem after) :
    HoldsSetup front after pub := by
  obtain ⟨a,ref,key⟩ := data
  exact ⟨a,h.setup.trans ref,key.preserved h⟩

theorem passed_setup (data : FullSetup mem (if front then mainAddress a₀ else a₀) pub)
    (sent : Pass i mem after a₀ a₁) : HoldsSetup front after pub := by
  refine ⟨_,sent.setup,?_⟩
  cases front <;> exact data.enter sent.storage

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
