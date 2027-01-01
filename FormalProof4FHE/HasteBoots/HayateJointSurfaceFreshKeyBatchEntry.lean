module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKeyFrame

@[expose] public section
/-! Recover the gate slice length, configuration borrow and computed digit count in the batched verifier. -/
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
set_option maxHeartbeats 65000000 in
theorem batch_initial_slots :
    (keyEntryPCs ++ [40,44,46,47]).all (Loop.Wiring.Prelude.clear [1,7] 20) = true ∧
    (keyEntryPCs.tail ++ [40,44,46,47]).all (Loop.Wiring.Prelude.clear [8] 20) = true ∧
    [44,46,47].all (Loop.Wiring.Prelude.clear [46] 20) = true := by decide +kernel

theorem batch_gate_count (start : KeyFrame false k origin)
    (std : PreludeMethods lib radix other)
    (path : Walk lib 20 (keyEntryPCs ++ [40,44,46,47]) origin after) :
    after (.localSlot 8) = .bits k := by
  obtain ⟨a,len⟩ := start.batch rfl
  change Walk lib 20 (0 :: (keyEntryPCs.tail ++ [40,44,46,47])) origin after at path
  obtain ⟨_,first,rest⟩ := path.uncons
  exact ((rest.kept std.safe batch_initial_slots.2.1).slot_eq List.mem_cons_self).trans
    (first.keyLength std len)

theorem batch_dimensions (start : KeyFrame false k origin) (std : PreludeMethods lib radix other)
    (seen : Before lib 20 47 origin mem) (step : Transition lib 20 47 mem after) :
    LiveDimensions false k origin after := by
  have trace := seen.walk (pcs := keyEntryPCs ++ [40,44,46]) (back := keyPrior)
    keyPath_ok.1 (by decide) (by decide)
  have path : Walk lib 20 (keyEntryPCs ++ [40,44,46,47]) origin after :=
    trace.append (rest := [47]) (.cons step (.nil _))
  have inputs := path.kept std.safe batch_initial_slots.1
  have gates := batch_gate_count start std path
  obtain ⟨_,entry,tail⟩ := path.split
  obtain ⟨next,call,rest⟩ := tail.uncons
  obtain ⟨a,arg,secure,read⟩ := start.setup
  have keep := entry.kept std.safe keyEntry_ok
  have ref := (keep.slot_eq List.mem_cons_self).trans arg
  have ready := (keep.load (a₀ := switchingConfig a) secure.outer).trans read
  have ptr : next (.localSlot 46) = Datum.pointer (switchingConfig a) none := by
    apply call.initial (d := 46) (n := 3) std.safe (by decide +kernel)
    rw [←overwrite ref]
    rfl
  have held := rest.kept std.safe batch_initial_slots.2.2
  refine ⟨⟨shielded_of_kept inputs,switchingConfig a,
    (held.slot_eq List.mem_cons_self).trans ptr,secure,(inputs.load (a₀ := switchingConfig a) secure.outer).trans read⟩,?_,fun _ => gates⟩
  obtain ⟨_,pass,part⟩ := rest.uncons
  obtain ⟨_,test,last⟩ := part.uncons
  have tag := test.retained std.safe
    (pass.keyBranch (call.keyDigits std secure.outer ref ready)) rfl
  exact last.single.keyRead tag

theorem Storage.batch_dimensions (safe : Storage lib)
    (start : KeyFrame false k origin) (std : PreludeMethods lib radix other)
    (seen : Before lib 20 371 origin after) : LiveDimensions false k origin after :=
  safe.batch_span seen (fun _ _ => Fresh.batch_dimensions start std)
    (fun _ live => live.transcript start) (fun _ _ live => live.saved_all)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
