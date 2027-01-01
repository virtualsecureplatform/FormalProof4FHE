module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKeySingleDigits

@[expose] public section
/-! Recover the actual direct switching dimensions at every reachable registry check. -/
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
theorem Storage.single_loaded (safe : Storage lib)
    (start : KeyFrame true k origin) (std : PreludeMethods lib radix other)
    (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (seen : Before lib 19 44 origin mem) (step : Transition lib 19 44 mem after) :
    LiveDimensions true k origin after := by
  obtain ⟨_,prior,path⟩ := seen.segment (srcPC := 38) (pcs := [38,41,43])
    (Bool.and_eq_true_iff.mp single_prior).1 (by decide) rfl
  have live := safe.single_config start prior
  have held := safe.walk (keep := [1,7,8]) (by decide)
    (path.append (rest := [44]) (.cons step (.nil _))) (by decide +kernel)
  refine ⟨live.saved held (by decide) (by decide) (by decide),?_,by intro h; cases h⟩
  obtain ⟨_,call,part⟩ := path.uncons
  obtain ⟨_,pass,last⟩ := part.uncons
  have tag := single_branch pass (single_digits call read live)
  exact single_read step (last.single.retained std.safe tag (by decide +kernel))

theorem Storage.single_dimensions (safe : Storage lib)
    (start : KeyFrame true k origin) (std : PreludeMethods lib radix other)
    (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (seen : Before lib 19 284 origin after) : LiveDimensions true k origin after :=
  safe.single_span seen single_guard (by decide) (by decide)
    (fun _ _ => safe.single_loaded start std read)
    (fun _ live => live.transcript start) (fun _ _ live => live.saved_all)

theorem Storage.dimensions (safe : Storage lib)
    (start : KeyFrame solo k origin) (std : PreludeMethods lib radix other)
    (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (seen : Before lib (keySite solo).path.method (keySite solo).borrow.path.borrow origin after) :
    LiveDimensions solo k origin after := by
  cases solo with
  | false => exact safe.batch_dimensions start std seen
  | true => exact safe.single_dimensions start std read seen

theorem Storage.key_request (safe : Storage lib)
    (start : KeyFrame solo k origin) (std : PreludeMethods lib radix other)
    (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (ad : Scheduling lib f) (cert : (keySite solo).Checked lib f ps q e z rs ev)
    (run : Execution (handler lib fuel depth) lib.cleanup (keySite solo).path.method
      post y (some 0) origin x ps) :
    KeyRequest k e.request.values ∧
    ∃ p, Occurs ps (keySite solo).borrow.path.borrow p ∧ LiveDimensions solo k origin p.mem := by
  obtain ⟨p,seen,sent⟩ := key_input cert run ad
  have live := safe.dimensions start std read (seen.prefix_run run)
  exact ⟨sent k (live.ready start),p,seen,live⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
