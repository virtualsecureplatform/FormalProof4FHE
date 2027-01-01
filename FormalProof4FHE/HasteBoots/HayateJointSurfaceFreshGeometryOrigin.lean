module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCopyBorrow

@[expose] public section
/-! Identify the receiver and result of each successful Lift query with the submitted main role. -/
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
def queryArg : Entry → Nat
  | .direct16 => 347
  | .batch => 462
  | .general17 => 618

theorem query_receiver
    (ops : Locals (role true v) (rotationPath v).query mem after)
    (ref : mem (.localSlot 1) = .pointer a₀ none) (out : Loop.Wiring.Outer a₀)
    (read : (coefficients a₀).load mem = some (.pointer ptr none)) :
    after (.localSlot (queryArg v)) = .pointer ptr none := by
  cases v with
  | direct16 =>
    exact copied_borrow (tmp := 460) (ty := 8085) (ty' := 7850) (off := 13) ops
      rfl rfl (read_coefficient (ty := 108689) ref out read)
  | batch =>
    exact copied_borrow (tmp := 619) (ty := 11841) (ty' := 8073) (off := 11) ops
      rfl rfl (read_coefficient (ty := 108746) ref out read)
  | general17 =>
    exact copied_borrow (tmp := 775) (ty := 24456) (ty' := 24242) (off := 9) ops
      rfl rfl (read_coefficient (ty := 108940) ref out read)

theorem ParameterRows.response (data : ParameterRows mem num)
    (args : PreparedAt (role true v) (rotationPath v).query mem middle e)
    (eq : liftQuery e.taken e.request.values = some e.answer.value) :
    e.answer.value = rowsReply num := by
  obtain ⟨addr,ptr,ref,out,read,rows⟩ := data
  obtain ⟨x,_,inputs,_⟩ := lift_observed eq
  have send := args.moved 0 (queryArg v) (by cases v <;> rfl)
  rw [inputs,query_receiver args.ops ref out read] at send
  have same : x = ptr := by simpa using send
  subst x
  rw [inputs] at eq
  have keep := args.saved [1,2,4] (by cases v <;> rfl)
  exact Option.some.inj (eq.symm.trans
    (rows.existing ((Existing.refl mem).thenKept keep)).query)

theorem rows_reply_inj : _root_.Function.Injective rowsReply := by
  intro x y h
  cases x <;> cases y <;> simp_all [rowsReply]

theorem RotationOrigin.logical_rows {observed : Option Nat}
    (init : RotationOrigin lib entry num)
    (visit : VisitedFrame lib pick entry fuel depth (role true v) x mem xs post ans y a ps)
    (log : GeometryRead lib ps v lift q p e observed) :
    observed = num ∧ lift = num.isSome := by
  obtain ⟨m,args⟩ := prepared_at (log.seen.valid visit.2.2.2) log.seen.pc log.query.event
  have eq := (init.at_query visit log.seen).response args log.query.value
  have same := rows_reply_inj (log.result.symm.trans eq)
  exact ⟨same,log.enabled.trans (congrArg Option.isSome same)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
