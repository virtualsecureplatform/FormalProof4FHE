module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectorLoans

@[expose] public section
/-! Verify all borrowed commitment inputs of the batched fused rotation collector against its packet and key vector. -/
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
theorem fused_inputs (loans : VectorLoans lib)
    (walk : Walk lib ScheduleSite.fused.path.method ScheduleSite.fused.inputs mem after)
    (send : PreparedAt ScheduleSite.fused.path.method ScheduleSite.fused.collectPC after middle ev)
    (ref : mem (.localSlot 4) = .pointer ptr none) (out : Loop.Wiring.Outer ptr) :
    CollectorInputs .fused ptr ev.taken ev.request.values ∧
      Loop.Wiring.Kept [ScheduleSite.fused.payloadSlot,ScheduleSite.fused.columnsSlot] mem ev.taken := by
  obtain ⟨m1,at1,rest1⟩ := walk.uncons
  obtain ⟨m2,at2,rest2⟩ := rest1.uncons
  obtain ⟨m3,at3,rest3⟩ := rest2.uncons
  obtain ⟨u1,_,digits⟩ := pure_step at1
    (loans .fused 314 (by decide)) (d := 440) (fn := 194) rfl
  obtain ⟨u2,_,initial⟩ := pure_step at2
    (loans .fused 318 (by decide)) (d := 445) (fn := 97) rfl
  obtain ⟨u3,_,carries⟩ := pure_step at3
    (loans .fused 321 (by decide)) (d := 449) (fn := 194) rfl
  obtain ⟨u4,_,columns⟩ := pure_step rest3.single
    (loans .fused 323 (by decide)) (d := 453) (fn := 111) rfl
  have loan1 : u1 (.localSlot 441) = .pointer (ScheduleSite.fused.digitRef ptr) none := by
    apply digits.ops.extract (lo := 19) (len := 2) ref rfl
    intro m live
    rw [←overwrite live]
    rfl
  obtain ⟨rows1,load1,result1⟩ := digits.borrowed loan1 rfl rfl out
  have kept1 := digits.kept (keep := [4,171]) rfl (by decide)
  have ref1 := (kept1.slot_eq (by decide)).trans ref
  have digitsArg : u2 (.localSlot 439) =
      .pointer (ScheduleSite.fused.digitRef ptr) (some rows1.length) :=
    initial.ops.slice (lo := 0) (a := 11572) (b := 11569) (c := 533)
      (e := 11571) result1 rfl rfl
  have loan2 : u2 (.localSlot 446) = .pointer (ptr.field (.adt 45 none) 2) none := by
    apply initial.ops.extract (lo := 7) (len := 2) ref1 rfl
    intro m live
    rw [←overwrite live]
    rfl
  obtain ⟨rows2,load2,result2⟩ := initial.borrowed loan2 rfl rfl out
  have kept2 := initial.kept (keep := [4,171]) rfl (by decide)
  have ref2 := (kept2.slot_eq (by decide)).trans ref1
  have initialArg : u3 (.localSlot 443) =
      .data 218 (some 1) [.pointer (ptr.field (.adt 45 none) 2) (some rows2.length)] := by
    apply carries.ops.extract (lo := 0) (len := 3) result2 rfl
    intro m live
    let a := ptr.field (.adt 45 none) 2
    let n := rows2.length
    have called : HayateRustUllbcRvalue.borrow m (.deref (.slot 445 11588) 7055)
        (.copy (.metadata (.slot 445 11588) 533)) = some (.pointer a (some n),m) := by
      simp only [HayateRustUllbcRvalue.borrow,HayateRustUllbcHeap.address,
        Option.bind_eq_bind,Option.bind_some,Addr.load,live,Datum.present,Datum.target,take,
        operand,HayateRustUllbcHeap.read,pure,Datum.metadata,ite_eq_left (le_refl rows2.length)]
      rfl
    change (do
      let last ← localSteps [reborrow 445 444 11588 7055 533 11587,.dead 446,
        .assign (.slot 443 11585) (.aggregate (.data 218 (some 1)) [.move (.slot 444 11587)])] m
      return last (.localSlot 443)) = _
    simp only [localSteps,reborrow,MachineCode.step,MachineCode.evaluate,called,
      Option.bind_eq_bind,Option.bind_some]
    rfl
  have loan3 : u3 (.localSlot 450) = .pointer (ScheduleSite.fused.carryRef ptr) none := by
    apply carries.ops.extract (lo := 8) (len := 2) ref2 rfl
    intro m live
    rw [←overwrite live]
    rfl
  obtain ⟨rows3,load3,result3⟩ := carries.borrowed loan3 rfl rfl out
  have kept3 := carries.kept (keep := [4,171]) rfl (by decide)
  have carriesArg : u4 (.localSlot 448) =
      .pointer (ScheduleSite.fused.carryRef ptr) (some rows3.length) :=
    columns.ops.slice (lo := 0) (a := 11592) (b := 11569) (c := 533)
      (e := 11591) result3 rfl rfl
  have loan4 : u4 (.localSlot 454) = .pointer (ScheduleSite.fused.columnRef) none := by
    exact columns.ops.set (idx := 6) (len := 2) rfl (fun _ => rfl)
  obtain ⟨rows4,load4,result4⟩ := columns.columns loan4 rfl rfl (by decide)
  have kept4 := columns.kept (keep := [4,171]) rfl (by decide)
  have columnsArg : middle (.localSlot 452) =
      .pointer (ScheduleSite.fused.columnRef) (some rows4.length) :=
    send.ops.slice (lo := 0) (a := 11597) (b := 7566) (c := 533)
      (e := 11596) result4 rfl rfl
  have live2 := (initial.saved_locals (keep := [439]) rfl (by decide)).trans
    (carries.ops.kept rfl)
  have live3 := (carries.saved_locals (keep := [439,443]) rfl (by decide)).trans
    (columns.ops.kept rfl)
  have live4 := (columns.saved_locals (keep := [439,443,448]) rfl (by decide)).trans
    (send.ops.kept rfl)
  have saved5 := send.saved [4,171] rfl
  have saved4 := kept4.trans saved5
  have saved3 := kept3.trans saved4
  have saved2 := kept2.trans saved3
  have saved1 := kept1.trans saved2
  have digitsSent := (send.moved 2 439 rfl).trans (congrArg some
      ((live4.slot_eq (by decide)).trans
        ((live3.slot_eq (by decide)).trans
        ((live2.slot_eq (by decide)).trans digitsArg))))
  have initialSent := (send.moved 3 443 rfl).trans (congrArg some
      ((live4.slot_eq (by decide)).trans
        ((live3.slot_eq (by decide)).trans initialArg)))
  have carriesSent := (send.moved 4 448 rfl).trans (congrArg some
      ((live4.slot_eq (by decide)).trans carriesArg))
  have columnsSent := (send.moved 5 452 rfl).trans (congrArg some columnsArg)
  refine ⟨?_,saved1⟩
  refine ⟨⟨rows1,(saved1.load (a₀ := ScheduleSite.fused.digitRef ptr) out).trans load1,digitsSent⟩,?_,?_,?_⟩
  · exact ⟨_,initialSent,rows2,(saved2.load (a₀ := ptr.field (.adt 45 none) 2) out).trans load2,rfl⟩
  · exact ⟨rows3,(saved3.load (a₀ := ScheduleSite.fused.carryRef ptr) out).trans load3,carriesSent⟩
  exact full_local saved4 (idx := 171) (by decide) load4 columnsSent

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
