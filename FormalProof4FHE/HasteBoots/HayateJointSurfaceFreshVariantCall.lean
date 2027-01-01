module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVariant

@[expose] public section
/-! Identify the exact caller slots connected by Result operations. -/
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
variable {bank : Bool → List Digest} {ds : List Digest} {front : Bool}
open Parents (localPointer transfer Slicing)
variable {pre : Bool} {m₀ : Heap}
variable {pcs : List Nat} {id : Nat}
open HayateRustUllbcRelocate (pop pop_push addr_inverse value_inverse)
variable {param : Addr} {out : Datum} {r₀ : RosterMethods}
open HayateRustUllbc (Invocation)
open HayateRustUllbcCall (resolve)
open HayateRustUllbcExit (leave)
open HayateRustUllbcEval (tagOrBits)
variable {inv : Invocation} {child : Child S} {current written : Heap}
    {input : Datum} {op : ResultOp} {fromTag toTag : Nat}
def transferSignature (i j : Nat) (inv : Invocation) : Option (Nat × Nat × Nat × Nat) :=
  match inv.dest,inv.func,inv.args.head?.bind HayateRustUllbc.Operand.direct with
  | .slot target _,.direct fn _,some source =>
    match implementation i j (.direct fn),Results.lookup inv.func with
    | none,some (_,op) => (transferredTags op).map fun t => (source,target,t.1,t.2)
    | _,_ => none
  | _,_,_ => none

def transferSite (i j : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let b ← source i j
  let .call inv .. := b.exit | none
  transferSignature i j inv

theorem transferred_call (sig : transferSignature i j inv = some (src,dst,fromTag,toTag))
    (ok : InvocationAt (MachineCode.dispatch lib child) i j x mem inv req current ans written after y) :
    Transfers fromTag toTag (mem (.localSlot src)) (after (.localSlot dst)) := by
  obtain ⟨arg,_,_,resolved,_⟩ := HayateRustUllbcCall.prepared ok.prepared
  unfold transferSignature at sig
  split at sig
  · rename_i target slotTy idx name source dest func head
    rw [func,resolve] at resolved
    have eq := (Prod.mk.inj (Option.some.inj resolved)).1.symm
    split at sig
    · rename_i ident op other lookup
      obtain ⟨⟨t,h⟩,tags,same⟩ := Option.map_eq_some_iff.mp sig
      cases same
      have invoked := ok.called
      rw [MachineCode.dispatch,eq,other,arg,lookup] at invoked
      obtain ⟨out,ran,done⟩ := Option.map_eq_some_iff.mp invoked
      obtain ⟨input,rest,_,values,_,_⟩ := Results.result_tag ran
      have received := Results.receiver_value head ok.prepared func values
      rw [values,←received] at ran
      have placed := ok.placed
      rw [dest] at placed
      have store : replace written (.localSlot dst) ans.value = after := Option.some.inj placed
      rw [←store,root_eq,←(Prod.mk.inj done).1]
      exact transfer_ok tags ran
    contradiction
  contradiction

theorem transfer_step (tr : Transition lib i j mem after)
    (sig : transferSite i j = some (src,dst,fromTag,toTag))
    (safe : (source i j).any (fun b => b.body.all (Loop.Wiring.Scratch.operation [src])) = true) :
    Transfers fromTag toTag (mem (.localSlot src)) (after (.localSlot dst)) := by
  obtain ⟨p,fuel,depth,valid,rfl,rfl,rfl⟩ := tr
  simp only [transferSite,valid.hit,Option.bind_eq_bind,Option.bind_some] at sig
  have body : Locals i p.number p.mem p.middle := ⟨_,valid.hit,valid.localRun⟩
  have read := (body.kept safe).slot_eq List.mem_cons_self
  cases ev : p.event with
  | none =>
    have empty := valid.called
    rw [ev] at empty
    have no := empty.absent.1
    cases e : p.raw.exit <;> rw [e] at no sig <;> contradiction
  | some r =>
    have visible := valid.called
    rw [ev] at visible
    obtain ⟨⟨_,_,pos⟩,ok⟩ := visible.visible
    rw [pos] at sig
    have leaveEq := valid.leaves
    rw [pos,leave] at leaveEq
    rw [←(Prod.mk.inj (Option.some.inj leaveEq)).2,←read]
    exact transferred_call sig ok

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
