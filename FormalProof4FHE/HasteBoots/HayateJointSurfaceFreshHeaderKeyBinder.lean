module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderKeyGuard

@[expose] public section
/-! The nested switch binder borrows the same setup subkey and retains it through preflight. -/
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

def SwitchLoan (mem : Heap) (sw : Switching) :=
  ∃ a : Addr, mem (.localSlot 3) = .pointer a none ∧ Loop.Wiring.Outer a ∧
    a.load mem = some (switchCell sw)

set_option maxHeartbeats 16000000 in
theorem Storage.binder_key (safe : Storage lib)
    (key : SwitchSetup origin sw) (step : Nested lib 19 30 58 origin after) :
    SwitchLoan after sw := by
  obtain ⟨mem,prior,sent⟩ := step
  obtain ⟨_,early,rest⟩ := (prior.walk
    (pcs := [0,2,4,5,8,12,16,20] ++ [23,26,28]) to_binder.1 (by decide) rfl).split
  obtain ⟨_,first,last⟩ := rest.uncons
  have keep := safe.walk (keep := [3]) (by decide) early (by decide +kernel)
  obtain ⟨mid,ops,held⟩ := safe.transfer (keep := [36]) (by decide) first (by decide +kernel)
  have active := held.trans (safe.walk (keep := [36]) (by decide) last (by decide +kernel))
  obtain ⟨a,ref,secure,read⟩ := key
  have loaded : mid (.localSlot 36) = .pointer a none := by
    refine ops.extract (lo := 8) (len := 1) ((keep.slot (by decide)).trans ref) rfl ?_
    intro m live
    rw [←overwrite live]
    rfl
  have pre := ops.kept (keep := []) (by decide +kernel)
  have live := (active.load secure).trans ((pre.load secure.outer).trans ((keep.load secure).trans read))
  obtain ⟨lastMem,t,ys,body,held,out,args⟩ := sent.unpack (keep := []) rfl
  have saved := body.kept (keep := [36]) (by decide +kernel)
  have ptr := (saved.slot_eq (by decide)).trans ((active.slot (by decide)).trans loaded)
  have copy : ambient 58 mem after := ⟨t,ys,held,out⟩
  have moved := copy.load secure.outer live
  rw [switch_fixed] at moved
  exact ⟨_,(args 2 36 rfl).trans (congrArg (value push) ptr),outer_push _,moved⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
