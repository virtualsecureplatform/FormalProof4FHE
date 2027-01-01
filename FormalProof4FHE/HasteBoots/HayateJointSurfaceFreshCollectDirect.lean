module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectorLoans

@[expose] public section
/-! Verify all borrowed commitment inputs of the single rotation collector against its packet and key vector. -/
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
theorem direct_inputs (loans : VectorLoans lib)
    (walk : Walk lib ScheduleSite.direct.path.method ScheduleSite.direct.inputs mem after)
    (send : PreparedAt ScheduleSite.direct.path.method ScheduleSite.direct.collectPC after middle ev)
    (ref : mem (.localSlot 4) = .pointer ptr none) (out : Loop.Wiring.Outer ptr) :
    CollectorInputs .direct ptr ev.taken ev.request.values ∧
      Loop.Wiring.Kept [ScheduleSite.direct.payloadSlot,ScheduleSite.direct.columnsSlot] mem ev.taken := by
  obtain ⟨m1,at1,rest1⟩ := walk.uncons
  obtain ⟨m2,at2,rest2⟩ := rest1.uncons
  obtain ⟨u1,_,digits⟩ := pure_step at1
    (loans .direct 245 (by decide)) (d := 332) (fn := 97) rfl
  obtain ⟨u2,_,columns⟩ := pure_step at2
    (loans .direct 249 (by decide)) (d := 339) (fn := 111) rfl
  obtain ⟨u3,_,carries⟩ := pure_step rest2.single
    (loans .direct 252 (by decide)) (d := 343) (fn := 97) rfl
  have loan1 : u1 (.localSlot 333) = .pointer (ScheduleSite.direct.digitRef ptr) none := by
    apply digits.ops.extract (lo := 7) (len := 2) ref rfl
    intro m live
    rw [←overwrite live]
    rfl
  obtain ⟨rows1,load1,result1⟩ := digits.borrowed loan1 rfl rfl out
  have kept1 := digits.kept (keep := [4,134]) rfl (by decide)
  have ref1 := (kept1.slot_eq (by decide)).trans ref
  have digitsArg : u2 (.localSlot 331) =
      .pointer (ScheduleSite.direct.digitRef ptr) (some rows1.length) :=
    columns.ops.slice (lo := 0) (a := 7833) (b := 7055) (c := 533)
      (e := 7832) result1 rfl rfl
  have initialArg : u2 (.localSlot 335) =
      .data 175 (some 1) [.pointer (ptr.field (.adt 30 none) 2) none] := by
    apply columns.ops.extract (lo := 5) (len := 3) ref1 rfl
    intro m live
    rw [←overwrite live]
    rfl
  have loan2 : u2 (.localSlot 340) = .pointer (ScheduleSite.direct.columnRef) none := by
    exact columns.ops.set (idx := 13) (len := 2) rfl (fun _ => rfl)
  obtain ⟨rows2,load2,result2⟩ := columns.columns loan2 rfl rfl (by decide)
  have kept2 := columns.kept (keep := [4,134]) rfl (by decide)
  have ref2 := (kept2.slot_eq (by decide)).trans ref1
  have columnsArg : u3 (.localSlot 338) =
      .pointer (ScheduleSite.direct.columnRef) (some rows2.length) :=
    carries.ops.slice (lo := 0) (a := 7843) (b := 7566) (c := 533)
      (e := 7842) result2 rfl rfl
  have loan3 : u3 (.localSlot 344) = .pointer (ScheduleSite.direct.carryRef ptr) none := by
    apply carries.ops.extract (lo := 6) (len := 2) ref2 rfl
    intro m live
    rw [←overwrite live]
    rfl
  obtain ⟨rows3,load3,result3⟩ := carries.borrowed loan3 rfl rfl out
  have kept3 := carries.kept (keep := [4,134]) rfl (by decide)
  have carriesArg : middle (.localSlot 342) =
      .pointer (ScheduleSite.direct.carryRef ptr) (some rows3.length) :=
    send.ops.slice (lo := 0) (a := 7847) (b := 7055) (c := 533)
      (e := 7846) result3 rfl rfl
  have live2 := (columns.saved_locals (keep := [331,335]) rfl (by decide)).trans
    (carries.ops.kept rfl)
  have live3 := (carries.saved_locals (keep := [331,335,338]) rfl (by decide)).trans
    (send.ops.kept rfl)
  have saved4 := send.saved [4,134] rfl
  have saved3 := kept3.trans saved4
  have saved2 := kept2.trans saved3
  have saved1 := kept1.trans saved2
  have digitsSent := (send.moved 0 331 rfl).trans (congrArg some
      ((live3.slot_eq (by decide)).trans
        ((live2.slot_eq (by decide)).trans digitsArg)))
  have initialSent := (send.moved 1 335 rfl).trans (congrArg some
      ((live3.slot_eq (by decide)).trans
        ((live2.slot_eq (by decide)).trans initialArg)))
  have carriesSent := (send.moved 3 342 rfl).trans (congrArg some carriesArg)
  have columnsSent := (send.moved 2 338 rfl).trans (congrArg some
      ((live3.slot_eq (by decide)).trans columnsArg))
  refine ⟨?_,saved1⟩
  refine ⟨⟨rows1,(saved1.load (a₀ := ScheduleSite.direct.digitRef ptr) out).trans load1,digitsSent⟩,?_,?_,?_⟩
  · exact initialSent
  · exact ⟨rows3,(saved3.load (a₀ := ScheduleSite.direct.carryRef ptr) out).trans load3,carriesSent⟩
  exact full_local saved2 (idx := 134) (by decide) load2 columnsSent

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
