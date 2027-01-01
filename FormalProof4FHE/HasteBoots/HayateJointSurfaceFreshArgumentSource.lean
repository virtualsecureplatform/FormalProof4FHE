module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBorrowRole

@[expose] public section
/-! Read literal and global operands at their exact argument indices across local moves. -/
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
open HayateRustUllbc renaming Operand → ArgOp
open HayateRustUllbcHeap (operand)
open HayateRustUllbcMove (takeAll)
open Loop.Wiring.Scratch (allowed direct unchanged take_kept)
variable {args : List ArgOp} {op : ArgOp}
theorem taken_operand (taken : takeAll mem args = some (xs,after))
    (moves : args.all (allowed []) = true) (hit : args[n]? = some op) :
    ∃ m, Loop.Wiring.Kept [] mem m ∧ xs[n]? = operand m op := by
  induction n generalizing mem args xs with
  | zero =>
    cases args with
    | nil => contradiction
    | cons hd tl =>
      have eq : hd = op := Option.some.inj hit
      subst hd
      obtain ⟨_,_,_,first,_,rfl⟩ := HayateRustUllbcMove.cons taken
      exact ⟨_,unchanged ..,(HayateRustUllbcMove.original first).symm⟩
  | succ n ih =>
    cases args with
    | nil => contradiction
    | cons hd tl =>
      obtain ⟨_,_,_,first,rest,rfl⟩ := HayateRustUllbcMove.cons taken
      rw [List.all_cons,Bool.and_eq_true] at moves
      obtain ⟨one,more⟩ := moves
      obtain ⟨m,kept,get⟩ := ih rest more hit
      exact ⟨m,(take_kept first one).trans kept,get⟩

def argumentAt (i j n : Nat) : Option ArgOp := do
  let b ← source i j
  let .call inv .. := b.exit | none
  inv.args[n]?

theorem called_operand (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (pc : p.number = j) (event : p.event = some ev)
    (safe : keeps [] i j = true) (atPC : argumentAt i j n = some op) :
    ∃ m, Loop.Wiring.Kept [] p.mem m ∧ ev.request.values[n]? = operand m op := by
  subst j
  have call := valid.called
  rw [event] at call
  obtain ⟨⟨_,_,exit⟩,inv⟩ := call.visible
  simp only [keeps,valid.hit,Option.any_some,exit,Bool.and_eq_true] at safe
  simp only [argumentAt,valid.hit,Option.bind_eq_bind,Option.bind_some,exit] at atPC
  obtain ⟨_,_,_,resolved,moved⟩ := HayateRustUllbcCall.prepared inv.prepared
  have plain := safe.2.1
  cases eq : ev.inv.func <;> rw [eq] at resolved plain <;> try contradiction
  rw [←(Prod.mk.inj (Option.some.inj resolved)).2] at moved
  obtain ⟨m,kept,get⟩ := taken_operand moved safe.2.2 atPC
  exact ⟨m,(locals_kept valid.localRun safe.1).trans kept,get⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
