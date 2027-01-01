module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCostRoles

@[expose] public section
/-! Rank accepted executions by the number of remaining visits to a single Rust block. -/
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

open HayateRustMir (events)
open HayateRustSimulation (events_append)
open HayateRustUllbcHeap (Root)
open Loop (outgoing outgoing_step)
open Erasure (State)
variable {T : Type} {l limit remaining : Nat} {D : Type} {mark : D} {pc : Option Nat}
    {ps₀ : List (Passage S)} {rule : Nat → Heap → Nat → Prop}
    {origin : Heap} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
variable {start stop : State α T} {path : List (Passage (State α T))}

theorem event_count_at (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (top : i < count) (whereAt : Located i l j) (mark : D) :
    ((events (p.notes i mark)).map (·.letter)).count l ≤ if p.number = j then 1 else 0 := by
  rcases sparse_events (valid.sparse top mark) with none | ⟨ref,flag,hit,eq⟩
  · rw [none]; exact Nat.zero_le _
  rw [eq]
  by_cases same : ref.letter = l
  · subst l
    rw [ite_eq_left (located_note valid top whereAt hit)]
    simp
  simp [same]

def Ranked (lib : Imports S) (i j : Nat) (origin : Heap) (rule : Nat → Heap → Nat → Prop) :=
  ∀ {fuel depth} {p : Passage S} {r : Nat},
    p.Valid (handler lib fuel depth) lib.cleanup i → Before lib i p.number origin p.mem →
    rule p.number p.mem r →
    ∃ s, (if p.number = j then 1 else 0) + s ≤ r ∧ ∀ dst, p.next = some dst → rule dst p.after s

theorem Ranked.count_events (rank : Ranked lib i j origin rule)
    (top : i < count) (whereAt : Located i l j)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y pc mem x ps)
    (seen : ∀ p ∈ ps, Before lib i p.number origin p.mem)
    (live : ∀ dst, pc = some dst → rule dst mem remaining) (labelOf : Passage S → D) :
    ((events (journal i labelOf ps)).map (·.letter)).count l ≤ remaining := by
  induction run generalizing remaining with
  | done => exact Nat.zero_le _
  | @cons p ps valid _ ih =>
    obtain ⟨s,le,next⟩ := rank valid (seen _ List.mem_cons_self) (live _ rfl)
    have tail := ih (fun p h => seen p (List.mem_cons_of_mem _ h)) next
    rw [journal,List.flatMap_cons,events_append,List.map_append,List.count_append]
    exact (Nat.add_le_add (event_count_at valid top whereAt _) tail).trans le

theorem Ranked.bound (rank : Ranked machine i j (enter i mem xs) rule)
    (whereAt : Located i l j)
    (visit : VisitedFrame machine point input fuel depth i start mem xs post ans stop a path)
    (init : rule 0 (enter i mem xs) limit) :
    ((frameEvents point i a path).map (·.letter)).count l ≤ limit := by
  obtain ⟨_,frame,_,trace⟩ := visit
  refine count_events rank frame.top whereAt trace ?_ (fun _ eq => ?_) _
  · intro p h
    exact (show Occurs path p.number p from ⟨h,rfl⟩).prefix_run trace
  cases eq
  exact init

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
