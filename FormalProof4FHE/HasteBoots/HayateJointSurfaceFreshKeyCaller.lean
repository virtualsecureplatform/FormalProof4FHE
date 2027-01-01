module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKeyRelayBatch

@[expose] public section
/-! Certify all direct switching callers and recover the parent of any reachable non-entry frame. -/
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
open Parents (Nested Main Configuration switchAddress rotation switching switching_push
  ambient outer_push Counted Foreign Slicing)
variable {api : Surface} {packet : Datum} {ℓ : Nat} {a₀ a₁ : Addr}
open Parents (walk_kept transfer key_sent batch_length nand_length)
variable {pre : Bool}
open Parents (Host Seed Front PrefixSurface)
def relayAllowed (i j : Nat) : Nat → Bool
  | 17 => i == 5 && j == 290
  | 19 => i == 17 && j == 0
  | _ => true

def verifyRelay (i : Nat) (raw : BasicBlock) :=
  match raw.exit with
  | .call inv .. => (route i raw.number inv.func).all (relayAllowed i raw.number)
  | _ => true

set_option maxHeartbeats 155000000 in
set_option maxRecDepth 74000 in
theorem relay_catalog :
    (List.range count).all (fun i => (sourceBody i).blocks.all (verifyRelay i)) = true := by
  decide +kernel

theorem relay_allowed (top : i < count) (hit : source i j = some bb)
    (last : bb.exit = .call inv d n) (target : route i j inv.func = some k) :
    relayAllowed i j k = true := by
  have chosen := List.all_eq_true.mp (List.all_eq_true.mp relay_catalog i (List.mem_range.mpr top))
    bb (List.mem_of_find?_eq_some hit)
  simp only [verifyRelay,last,number hit,target] at chosen
  exact chosen

theorem parent_frame (seen : Reach lib pick entry k x mem xs ans y a)
    (initial : entry.api.id ≠ k) :
    ∃ i j m ys x₀ ans₀ y₀ a₀, Reach lib pick entry i x₀ m ys ans₀ y₀ a₀ ∧
      Parents.allowed i j k = true ∧ relayAllowed i j k = true ∧
      Nested lib i j k (enter i m ys) (enter k mem xs) := by
  cases seen with
  | first => contradiction
  | @child fuel depth i k x y mem post xs ans a ps p ref ev parent frame pass path member
      called link event =>
    have seen : Occurs ps p.number p := ⟨member,rfl⟩
    have valid := seen.valid path
    obtain ⟨ev',hit,recorded,_⟩ := valid.real frame.top link called
    cases Option.some.inj (hit.symm.trans event)
    have got := valid.called
    rw [hit] at got
    obtain ⟨⟨dest,unwind,term⟩,call⟩ := got.visible
    have coded := coherent frame.top valid.hit term
    obtain ⟨result,_,_,arity⟩ := private_call coded call.prepared (reports coded recorded) link
    have target := (resolved i p.number call.prepared).symm.trans result
    exact ⟨_,_,_,_,_,_,_,_,parent,Parents.permitted frame.top valid.hit term target,
      relay_allowed frame.top valid.hit term target,p.mem,seen.prefix_run path,
      _,_,_,_,_,_,_,valid.hit,term,valid.localRun,call.prepared,arity,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
