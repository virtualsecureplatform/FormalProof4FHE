module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderKeyStaged

@[expose] public section
/-! Protect the switching key through the stacked preflight loop to the message site. -/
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

def batchSetupPCs :=
  keyPrefix false ++ [69,70,71,73,77,80,82,84,88,91,93,94,95,96,97,98,99,100,101,102,
    103,104,106,107,110,114,119,124,129,133,139,144,149,153,155,157,160,163,167,170,
    174,179,182,185,189,192,195,196,198,199,202,203,205,206,209,210,212,213,216,218,222]

set_option maxHeartbeats 72000000 in
set_option maxRecDepth 85000 in
theorem batch_setup_guard :
    Parents.backwards 20 batchSetupPCs.contains = true ∧
    batchSetupPCs.all (guarded [1,3] batchLoans 20) = true := by decide +kernel

theorem Storage.batch_setup (safe : Storage lib) (start : HasTranscript origin)
    (seen : Before lib 20 107 origin mem) :
    Shielded true [1,3] origin mem := by
  obtain ⟨id,initial⟩ := start
  obtain ⟨closed,checked⟩ := batch_setup_guard
  apply seen.induct (F := Shielded true [1,3] origin) closed
    (by decide) (by decide) (Shielded.refl _ _ _)
  intro n m m' live prior held tr
  have current := (held.slot List.mem_cons_self).trans initial
  have code := List.all_eq_true.mp checked n (by simpa using live)
  exact held.trans (safe.guarded_step rfl tr code (batch_loans safe prior.prior current (by decide)))

theorem SwitchSetup.saved (input : SwitchSetup origin sw)
    (h : Shielded true [1,3] origin mem) : SwitchSetup mem sw := by
  obtain ⟨a,ref,out,load⟩ := input
  exact ⟨a,(h.slot (by decide)).trans ref,out,(h.load out).trans load⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
