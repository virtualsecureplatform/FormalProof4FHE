module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKeyBatchEntry

@[expose] public section
/-! Follow the configuration reference from entry to the single-key digit call. -/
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
open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change)
open HayateRustUllbcEffects (base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
variable {key : Bool} {cs : List Change} {c : Change} {loans : List Path}
    {loc : Root} {more : List Nat}
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt)
variable {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
variable {pc : Option Nat}
open Loop.Wiring.Prelude (Walk)
open Loop (indexAt countWith)
open Parents (segment localPointer)
variable {pcs : List Nat} {back : Incoming} {origin : Heap}
open Parents (readPart)
variable {id tag slot : Nat}
variable {P : Heap → Prop} {exceptions : List Nat}
open Loop.Wiring.Prelude (Other Radix primitive keyPrior keyEntryPCs GateSlice okValue)
variable {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Prelude (keyPath_ok keyEntry_ok)
variable {m₀ : Heap}
def singlePrior : Incoming
  | 41 => some 38
  | 43 => some 41
  | 44 => some 43
  | _ => none

set_option maxHeartbeats 60000000 in
theorem single_prior : Loop.Wiring.Prelude.certified 19 singlePrior = true := by
  decide +kernel

theorem Storage.single_initial (safe : Storage lib) (start : KeyFrame true k origin)
    (seen : Before lib 19 0 origin mem) (step : Transition lib 19 0 mem after) :
    LiveKey true origin after := by
  have eq := (seen.walk (pcs := []) single_prior (by decide) rfl).finish
  subst mem
  obtain ⟨m,ops,held⟩ := safe.transfer (keep := [1,7,8]) (by decide) step (by decide +kernel)
  obtain ⟨a,ref,secure,read⟩ := start.setup
  have loaded : m (.localSlot 8) = .pointer (switchingConfig a) none := by
    refine ops.extract (lo := 104) (len := 1) ref (by decide +kernel) ?_
    intro middle live
    rw [←overwrite live]
    rfl
  have inputs := ops.kept (keep := [1,7]) (by decide +kernel)
  have kept : Shielded true [1,7] origin after :=
    (shielded_of_kept inputs).trans (held.thin (by simp))
  exact ⟨kept,switchingConfig a,(held.slot (d := 8) (by decide)).trans loaded,secure,
    (kept.load (ptr := switchingConfig a) secure).trans read⟩

theorem Storage.single_config (safe : Storage lib) (start : KeyFrame true k origin)
    (seen : Before lib 19 38 origin after) : LiveKey true origin after :=
  safe.single_span seen digits_guard (by decide) (by decide)
    (fun _ _ => safe.single_initial start) (fun _ live => live.transcript start)
    (fun _ _ live keep => live.saved keep (by decide) (by decide) (by decide))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
