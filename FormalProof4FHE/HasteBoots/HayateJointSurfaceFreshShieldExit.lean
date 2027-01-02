module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshShieldCalls

@[expose] public section
/-! Prove preservation through local statements, ordinary exits, calls and discard cleanup. -/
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
def shieldExit (keep : List Nat) (i j : Nat) : End → Bool
  | .call inv .. => direct inv.func && inv.args.all (allowed keep) && writable keep inv.dest
  | .bool test .. | .check test .. => allowed keep test
  | .drop place .. => writable keep place
  | e => Loop.Wiring.Scratch.finish keep i j e

def shieldBlock (keep : List Nat) (i j : Nat) :=
  (source i j).any fun b => b.body.all (operation keep) && shieldExit keep i j b.exit

theorem shield_exit (safe : ImportAt lib i j key keep)
    (clean : lib.cleanup = Parents.discard) (valid : LoansAt i j key keep mem)
    (check : shieldExit keep i j exit = true) (hit : source i j = some bb)
    (code : bb.exit = exit) (body : localSteps bb.body mem = some middle)
    (obs : Observed (handler lib fuel depth) i j x middle exit taken y event)
    (ok : leave lib.cleanup false taken exit = some (pc,after)) :
    Shielded key keep middle after := by
  cases obs with
  | localOnly _ no =>
    apply shielded_of_kept
    cases exit with
    | call => contradiction
    | bool =>
      rcases HayateRustUllbcExit.branch ok with ⟨read,_⟩ | ⟨read,_⟩ <;>
        obtain ⟨_,_,_,got⟩ := HayateRustUllbcExit.bits read <;> exact take_kept got check
    | check =>
      obtain ⟨_,_,_,got⟩ := HayateRustUllbcExit.bits (HayateRustUllbcExit.asserted ok).2
      exact take_kept got check
    | drop =>
      rw [leave] at ok
      obtain ⟨_,run,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      rw [drop] at run
      obtain ⟨⟨v,t⟩,got,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨cs,cleanup,rest⟩ := Option.bind_eq_some_iff.mp run
      rw [clean] at cleanup
      cases cleanup
      cases rest
      exact take_kept got check
    | _ => exact Loop.Wiring.Scratch.local_leave (i := i) (j := j) no check ok
  | invoked _ _ _ call =>
    cases ok
    simp only [shieldExit,Bool.and_eq_true] at check
    have before := prepared_kept call.prepared check.1.1 check.1.2
    have change := shield_called safe valid hit code body call
    exact ((shielded_of_kept before).trans change).trans (shielded_of_kept (write_kept call.placed check.2))

theorem shield_transition (tr : Transition lib i j mem after)
    (safe : ImportAt lib i j key keep) (clean : lib.cleanup = Parents.discard)
    (valid : LoansAt i j key keep mem) (check : shieldBlock keep i j = true) :
    Shielded key keep mem after := by
  obtain ⟨p,fuel,depth,ok,rfl,rfl,rfl⟩ := tr
  simp only [shieldBlock,ok.hit,Option.any_some,Bool.and_eq_true] at check
  exact (shielded_of_kept (locals_kept ok.localRun check.1)).trans
    (shield_exit safe clean valid check.2 ok.hit rfl ok.localRun ok.called ok.leaves)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
