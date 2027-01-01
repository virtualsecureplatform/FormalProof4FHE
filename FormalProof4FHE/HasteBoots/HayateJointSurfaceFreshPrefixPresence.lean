module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPrefixReaders

@[expose] public section
/-! Follow the borrowed lift-parameter pointer through the early v17 option check. -/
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

theorem ParameterRows.early (data : ParameterRows mem num)
    (args : PreparedAt 7 337 mem middle e)
    (eq : liftQuery e.taken e.request.values = some e.answer.value) :
    e.answer.value = rowsReply num := by
  obtain ⟨addr,ptr,ref,out,read,rows⟩ := data
  have recv : middle (.localSlot 447) = .pointer ptr none :=
    copied_borrow (tmp := 772) (ty := 24453) (ty' := 23974) (off := 32) args.ops
      rfl rfl (read_coefficient (ty := 108936) ref out read)
  obtain ⟨x,_,inputs,_⟩ := lift_observed eq
  have send := args.moved 0 447 rfl
  rw [inputs,recv] at send
  have same : x = ptr := by simpa using send
  subst x
  rw [inputs] at eq
  have keep := args.saved [1,2,4] rfl
  exact Option.some.inj (eq.symm.trans
    (rows.existing ((Existing.refl mem).thenKept keep)).query)

theorem rowsPresent_result (args : PreparedAt 7 341 mem middle e)
    (live : mem (.localSlot 446) = rowsReply (some n))
    (eq : rowsPresent e.taken e.request.values = some e.answer.value) :
    e.answer.value = .bits 1 := by
  have ref : middle (.localSlot 445) = Parents.localPointer 446 :=
    args.ops.set (idx := 0) (len := 1) rfl (fun _ => rfl)
  have send := args.moved 0 445 rfl
  rw [ref] at send
  have input : e.request.values = [Parents.localPointer 446] := by
    unfold rowsPresent at eq
    split at eq <;> try contradiction
    rename_i _ h
    rw [h] at send
    exact h.trans (congrArg (fun d => [d]) (Option.some.inj send))
  have slot := ((args.saved [446] rfl).slot_eq (List.mem_singleton_self _)).trans live
  rw [input] at eq
  simp only [rowsPresent,Parents.localPointer,Addr.load,slot,rowsReply,Datum.present,
    Option.some.injEq] at eq
  exact eq.symm

def earlyIncoming : Incoming
  | 341 => some 337
  | 344 => some 341
  | _ => none

theorem early_unique : uniqueFrom 7 earlyIncoming = true := by decide +kernel

theorem early_enabled
    (valid : p.Valid (handler lib fuel depth) lib.cleanup 7) (pc : p.number = 344)
    (live : p.mem (.localSlot 444) = .bits 1) : p.next = some 347 := by
  have observed : observedNext lib 7 344 p.mem p.start fuel depth = some p.next := by
    rw [←pc]
    simp only [observedNext,valid.hit,Option.bind_eq_bind,Option.bind_some,
      valid.executed,pure]
  rw [←overwrite live] at observed
  exact Option.some.inj observed.symm

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
