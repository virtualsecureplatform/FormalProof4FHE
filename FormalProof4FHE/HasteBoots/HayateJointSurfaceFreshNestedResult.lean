module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOracleSuccess

@[expose] public section
/-! Expose the nested frame and its actual return slot from a successful private call. -/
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
def childSignature (i j : Nat) (inv : Invocation) :=
  match inv.dest with
  | .slot d _ => (route i j inv.func).map fun k => (k,d)
  | _ => none

def childDest (i j : Nat) : Option (Nat × Nat) := do
  let raw ← source i j
  let .call inv .. := raw.exit | none
  childSignature i j inv

theorem child_invocation (sig : childSignature i j inv = some (k,d))
    (call : InvocationAt (handler lib fuel depth) i j x mem inv req current ans written after y) :
    (∃ stack post, Frame lib fuel stack k x current req.values post ans y) ∧
      after (.localSlot d) = ans.value := by
  unfold childSignature at sig
  split at sig
  · rename_i slot ty dest
    obtain ⟨_,target,eq⟩ := Option.map_eq_some_iff.mp sig
    cases eq
    have actual := call.called
    rw [handler,MachineCode.dispatch,resolved i j call.prepared,target] at actual
    cases depth with
    | zero => contradiction
    | succ stack =>
      obtain ⟨post,frame⟩ := child_iff.mp actual
      refine ⟨⟨stack,post,frame⟩,?_⟩
      have place := call.placed
      rw [dest] at place
      have saved : replace written (.localSlot d) ans.value = after := Option.some.inj place
      rw [←saved,root_eq]
  contradiction

theorem child_front (step : Transition lib i j mem after)
    (sig : childDest i j = some (k,d)) :
    ∃ ev m gas stack u x y, PreparedAt i j mem m ev ∧
      Loop.Wiring.front i j mem = some (ev.request.values,ev.taken) ∧
      Frame lib gas stack k x ev.taken ev.request.values u ev.answer y ∧
      after (.localSlot d) = ev.answer.value := by
  obtain ⟨p,fuel,depth,ok,rfl,rfl,rfl⟩ := step
  simp only [childDest,ok.hit,Option.bind_eq_bind,Option.bind_some] at sig
  have run := ok.called
  cases ev : p.event with
  | none =>
    rw [ev] at run
    have quiet := run.absent.1
    cases last : p.raw.exit <;> rw [last] at quiet sig <;> contradiction
  | some r =>
    rw [ev] at run
    obtain ⟨⟨_,_,last⟩,call⟩ := run.visible
    rw [last] at sig
    obtain ⟨m,ready⟩ := prepared_at ok rfl ev
    obtain ⟨⟨_,_,frame⟩,saved⟩ := child_invocation (k := k) (d := d) sig call
    have leaveEq := ok.leaves
    rw [last,leave] at leaveEq
    rw [←(Prod.mk.inj (Option.some.inj leaveEq)).2]
    refine ⟨_,_,_,_,_,_,_,ready,?_,frame,saved⟩
    simp only [Loop.Wiring.front,ok.hit,Option.bind_eq_bind,Option.bind_some,last,ok.localRun,
      call.prepared,pure]

theorem child_frame (step : Transition lib i j mem after)
    (sig : childDest i j = some (k,d)) :
    ∃ ev m gas stack u x y, PreparedAt i j mem m ev ∧
      Frame lib gas stack k x ev.taken ev.request.values u ev.answer y ∧
      after (.localSlot d) = ev.answer.value := by
  obtain ⟨_,_,_,_,_,_,_,ready,_,frame,saved⟩ := child_front step sig
  exact ⟨_,_,_,_,_,_,_,ready,frame,saved⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
