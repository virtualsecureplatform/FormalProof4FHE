module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKeySingleConfig

@[expose] public section
/-! Prove the typed digit response and track both generated Result branches for direct switching. -/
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
def keyRadix (radix : Radix) : PureFn := fun m args =>
  (Loop.Wiring.Prelude.readReceiver m args).bind (radix.apply 947)

theorem single_digits (step : Transition lib 19 38 mem after)
    (read : ReadOnlyAt lib 19 38 (keyRadix radix)) (live : LiveKey true origin mem) :
    after (.localSlot 56) = okValue 587 (.bits 13) := by
  obtain ⟨a,ref,out,load⟩ := live.setup
  change mem (.localSlot 8) = .pointer a none at ref
  have wire : Loop.Wiring.Wired 19 38 mem [.pointer a none] [] := by
    rw [←overwrite ref]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := step
  obtain ⟨e,call,_⟩ := read_only_call read valid here (d := 56) (fn := 947) (by decide +kernel)
  obtain ⟨args,held⟩ := wire.live valid here call.event
  have eq := call.value
  rw [args,keyRadix,Loop.Wiring.Prelude.readReceiver,held.load out.outer,load] at eq
  exact call.stored.trans (radix.switching _ eq)

theorem single_branch (step : Transition lib 19 41 mem after)
    (arg : mem (.localSlot 56) = okValue 587 (.bits 13)) :
    after (.localSlot 55) = okValue 586 (.bits 13) := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem single_read (step : Transition lib 19 44 mem after)
    (arg : mem (.localSlot 55) = okValue 586 (.bits 13)) :
    after (.localSlot 54) = .bits 13 := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
