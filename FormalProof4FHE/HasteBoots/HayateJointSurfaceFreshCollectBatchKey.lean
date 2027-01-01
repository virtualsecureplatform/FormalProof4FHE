module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectorLoans

@[expose] public section
/-! Verify all borrowed commitment inputs of the batched switching collector against its packet and key vector. -/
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
set_option maxHeartbeats 18000000 in
theorem batchKey_inputs (loans : VectorLoans lib)
    (walk : Walk lib ScheduleSite.batchKey.path.method ScheduleSite.batchKey.inputs mem after)
    (send : PreparedAt ScheduleSite.batchKey.path.method ScheduleSite.batchKey.collectPC after middle ev)
    (ref : mem (.localSlot 7) = .pointer ptr none) (out : Loop.Wiring.Outer ptr) :
    CollectorInputs .batchKey ptr ev.taken ev.request.values ∧
      Loop.Wiring.Kept [ScheduleSite.batchKey.payloadSlot,ScheduleSite.batchKey.columnsSlot] mem ev.taken := by
  obtain ⟨m1,at1,rest1⟩ := walk.uncons
  obtain ⟨m2,at2,rest2⟩ := rest1.uncons
  obtain ⟨u1,_,digits⟩ := pure_step at1
    (loans .batchKey 356 (by decide)) (d := 507) (fn := 194) rfl
  obtain ⟨u2,_,carries⟩ := pure_step at2
    (loans .batchKey 360 (by decide)) (d := 512) (fn := 194) rfl
  obtain ⟨u3,_,columns⟩ := pure_step rest2.single
    (loans .batchKey 363 (by decide)) (d := 516) (fn := 111) rfl
  have loan1 : u1 (.localSlot 508) = .pointer (ScheduleSite.batchKey.digitRef ptr) none := by
    apply digits.ops.extract (lo := 19) (len := 2) ref rfl
    intro m live
    rw [←overwrite live]
    rfl
  obtain ⟨rows1,load1,result1⟩ := digits.borrowed loan1 rfl rfl out
  have kept1 := digits.kept (keep := [7,67]) rfl (by decide)
  have ref1 := (kept1.slot_eq (by decide)).trans ref
  have digitsArg : u2 (.localSlot 506) =
      .pointer (ScheduleSite.batchKey.digitRef ptr) (some rows1.length) :=
    carries.ops.slice (lo := 0) (a := 41910) (b := 11569) (c := 533)
      (e := 41909) result1 rfl rfl
  have initialArg : u2 (.localSlot 510) = .data 218 (some 0) [] :=
    carries.ops.set (idx := 3) (len := 1) rfl (fun _ => rfl)
  have loan2 : u2 (.localSlot 513) = .pointer (ScheduleSite.batchKey.carryRef ptr) none := by
    apply carries.ops.extract (lo := 8) (len := 2) ref1 rfl
    intro m live
    rw [←overwrite live]
    rfl
  obtain ⟨rows2,load2,result2⟩ := carries.borrowed loan2 rfl rfl out
  have kept2 := carries.kept (keep := [7,67]) rfl (by decide)
  have carriesArg : u3 (.localSlot 511) =
      .pointer (ScheduleSite.batchKey.carryRef ptr) (some rows2.length) :=
    columns.ops.slice (lo := 0) (a := 41914) (b := 11569) (c := 533)
      (e := 41913) result2 rfl rfl
  have loan3 : u3 (.localSlot 517) = .pointer (ScheduleSite.batchKey.columnRef) none := by
    exact columns.ops.set (idx := 6) (len := 2) rfl (fun _ => rfl)
  obtain ⟨rows3,load3,result3⟩ := columns.columns loan3 rfl rfl (by decide)
  have kept3 := columns.kept (keep := [7,67]) rfl (by decide)
  have columnsArg : middle (.localSlot 515) =
      .pointer (ScheduleSite.batchKey.columnRef) (some rows3.length) :=
    send.ops.slice (lo := 0) (a := 41919) (b := 7566) (c := 533)
      (e := 41918) result3 rfl rfl
  have live2 := (carries.saved_locals (keep := [506,510]) rfl (by decide)).trans
    (columns.ops.kept rfl)
  have live3 := (columns.saved_locals (keep := [506,510,511]) rfl (by decide)).trans
    (send.ops.kept rfl)
  have saved4 := send.saved [7,67] rfl
  have saved3 := kept3.trans saved4
  have saved2 := kept2.trans saved3
  have saved1 := kept1.trans saved2
  have digitsSent := (send.moved 2 506 rfl).trans (congrArg some
      ((live3.slot_eq (by decide)).trans
        ((live2.slot_eq (by decide)).trans digitsArg)))
  have initialSent := (send.moved 3 510 rfl).trans (congrArg some
      ((live3.slot_eq (by decide)).trans
        ((live2.slot_eq (by decide)).trans initialArg)))
  have carriesSent := (send.moved 4 511 rfl).trans (congrArg some
      ((live3.slot_eq (by decide)).trans carriesArg))
  have columnsSent := (send.moved 5 515 rfl).trans (congrArg some columnsArg)
  refine ⟨?_,saved1⟩
  refine ⟨⟨rows1,(saved1.load (a₀ := ScheduleSite.batchKey.digitRef ptr) out).trans load1,digitsSent⟩,?_,?_,?_⟩
  · exact initialSent
  · exact ⟨rows2,(saved2.load (a₀ := ScheduleSite.batchKey.carryRef ptr) out).trans load2,carriesSent⟩
  exact full_local saved3 (idx := 67) (by decide) load3 columnsSent

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
