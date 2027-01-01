module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshShieldWrites

@[expose] public section
/-! Check mutable exports of internal calls and restrict the obligation for imports to actual requests. -/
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
def ImportAt (lib : Imports S) (i j : Nat) (key : Bool) (keep : List Nat) :=
  ∀ x m req ans y, Issued i j m req → lib.foreign i j x m req = some (ans,y) →
    ans.changes.all (allowedWrite key keep m req.values) = true

def LoansAt (i j : Nat) (key : Bool) (keep : List Nat) (mem : Heap) :=
  ∀ loans, mutableAt i j = some loans → ∀ mid m xs, Prepared i j mem mid m xs →
    ∀ loan ∈ loans, allowedLoan key keep m xs loan

theorem no_loans (ok : (mutableAt i j).all (fun ps => ps.isEmpty) = true) :
    LoansAt i j key keep mem := by
  intro loans hit mid m xs issued loan active
  rw [hit,Option.all_some] at ok
  rw [List.isEmpty_iff.mp ok] at active
  contradiction

theorem shield_called (safe : ImportAt lib i j key keep) (valid : LoansAt i j key keep mem)
    (hit : source i j = some bb)
    (code : bb.exit = .call inv d n) (body : localSteps bb.body mem = some middle)
    (call : InvocationAt (handler lib fuel depth) i j x middle inv req taken ans post after y) :
    Shielded key keep taken post := by
  apply shield_effects call.changed
  have actual := call.called
  have same := (HayateRustUllbcCall.prepared call.prepared).1
  rw [handler,MachineCode.dispatch,resolved i j call.prepared,same] at actual
  cases loc : route i j inv.func with
  | some k =>
    rw [loc] at actual
    cases depth with
    | zero => contradiction
    | succ t =>
      obtain ⟨_,frame⟩ := child_iff.mp actual
      have site : mutableAt i j = some (paths k) := by
        simp only [mutableAt,hit,Option.bind_eq_bind,Option.bind_some,code,loc,pure]
      exact shield_loans (reply_iff.mp frame.returned).2
        (valid _ site _ _ _ (Parents.prepared hit code body call.prepared))
  | none =>
    rw [loc] at actual
    cases result : Results.lookup inv.func with
    | none =>
      rw [result] at actual
      exact safe _ _ _ _ _ ⟨_,_,_,_,⟨_,_,hit,body,code⟩,call.prepared⟩ actual
    | some pair =>
      obtain ⟨id,op⟩ := pair
      rw [result] at actual
      obtain ⟨v,_,eq⟩ := Option.map_eq_some_iff.mp actual
      cases eq
      rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
