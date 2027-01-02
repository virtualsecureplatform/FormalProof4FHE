module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowWrites

@[expose] public section
/-! Cover local statements, drops, imported replies and nested mutable loans in a Rust block. -/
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

open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbc (Invocation End BasicBlock Place)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt Nested)
open Loop.Wiring.Prelude (Walk)
open HayateRustVerifiers (role)
variable {cs : List Change} {c : Change} {loans : List Path} {loc : Root}
    {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
    {pc : Option Nat} {ℓ src dst off len idx tag slot fn tmp : Nat} {origin : Heap}
    {pcs more : List Nat} {back : Incoming} {api : Surface} {b : Bool} {v : Entry}
variable {watch : Heap → Option Root}

theorem cell_called (safe : CellImport lib i j watch keep) (valid : RowLoans i j ℓ keep mem)
    (ref : watch taken = some (.allocation ℓ))
    (hit : source i j = some bb)
    (code : bb.exit = .call inv d n) (body : localSteps bb.body mem = some middle)
    (call : InvocationAt (handler lib fuel depth) i j x middle inv req taken ans post after y) :
    RowKept keep ℓ taken post := by
  apply cell_effects call.changed ref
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
      exact cell_loans (reply_iff.mp frame.returned).2 ref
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

theorem row_called (safe : RowImport lib i j slot keep) (valid : RowLoans i j ℓ keep mem)
    (ref : atRow slot ℓ taken)
    (hit : source i j = some bb)
    (code : bb.exit = .call inv d n) (body : localSteps bb.body mem = some middle)
    (call : InvocationAt (handler lib fuel depth) i j x middle inv req taken ans post after y) :
    RowKept keep ℓ taken post :=
  cell_called (watch := pointerWatch slot) safe valid ref hit code body call

theorem cell_exit (safe : CellImport lib i j watch keep) (live : StableWatch keep watch)
    (ref : watch middle = some (.allocation ℓ))
    (clean : lib.cleanup = Parents.discard) (valid : RowLoans i j ℓ keep mem)
    (check : shieldExit keep i j exit = true) (hit : source i j = some bb)
    (code : bb.exit = exit) (body : localSteps bb.body mem = some middle)
    (obs : Observed (handler lib fuel depth) i j x middle exit taken y event)
    (ok : leave lib.cleanup false taken exit = some (pc,after)) :
    RowKept keep ℓ middle after := by
  cases obs with
  | localOnly _ no =>
    apply row_kept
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
    have change := cell_called safe valid ((live before).trans ref) hit code body call
    exact ((row_kept before).trans change).trans (row_kept (write_kept call.placed check.2))

theorem row_exit (safe : RowImport lib i j slot keep) (live : slot ∈ keep)
    (ref : atRow slot ℓ middle)
    (clean : lib.cleanup = Parents.discard) (valid : RowLoans i j ℓ keep mem)
    (check : shieldExit keep i j exit = true) (hit : source i j = some bb)
    (code : bb.exit = exit) (body : localSteps bb.body mem = some middle)
    (obs : Observed (handler lib fuel depth) i j x middle exit taken y event)
    (ok : leave lib.cleanup false taken exit = some (pc,after)) :
    RowKept keep ℓ middle after :=
  cell_exit safe (pointer_stable live) ref clean valid check hit code body obs ok

theorem cell_transition (tr : Transition lib i j mem after) (live : StableWatch keep watch)
    (ref : watch mem = some (.allocation ℓ))
    (safe : CellImport lib i j watch keep) (clean : lib.cleanup = Parents.discard)
    (valid : RowLoans i j ℓ keep mem) (check : shieldBlock keep i j = true) :
    RowKept keep ℓ mem after := by
  obtain ⟨p,fuel,depth,ok,rfl,rfl,rfl⟩ := tr
  simp only [shieldBlock,ok.hit,Option.any_some,Bool.and_eq_true] at check
  exact (row_kept (locals_kept ok.localRun check.1)).trans
    (cell_exit safe live ((live (locals_kept ok.localRun check.1)).trans ref)
      clean valid check.2 ok.hit rfl ok.localRun ok.called ok.leaves)

theorem row_transition (tr : Transition lib i j mem after) (live : slot ∈ keep)
    (ref : atRow slot ℓ mem)
    (safe : RowImport lib i j slot keep) (clean : lib.cleanup = Parents.discard)
    (valid : RowLoans i j ℓ keep mem) (check : shieldBlock keep i j = true) :
    RowKept keep ℓ mem after :=
  cell_transition tr (pointer_stable live) ref safe clean valid check

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
