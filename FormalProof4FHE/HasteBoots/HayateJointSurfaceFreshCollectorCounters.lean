module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOracleServices

@[expose] public section
/-! Trace the batch cardinality through the three collector argument lists. -/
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
def counterSlot : ScheduleSite → Nat
  | .batchKey => 8
  | _ => 11

theorem copied_counter (loans : VectorLoans lib) (batch : s.single = false)
    (walk : Walk lib s.path.method s.inputs mem after)
    (send : PreparedAt s.path.method s.collectPC after middle ev)
    (held : mem (.localSlot (counterSlot s)) = .bits k) :
    ev.request.values[0]? = some (.bits k) := by
  cases s with
  | direct | singleKey => contradiction
  | fused =>
    obtain ⟨_,at1,rest1⟩ := walk.uncons
    obtain ⟨_,at2,rest2⟩ := rest1.uncons
    obtain ⟨_,at3,rest3⟩ := rest2.uncons
    obtain ⟨u1,_,arg1⟩ := pure_step at1
      (loans .fused 314 (by decide)) (d := 440) (fn := 194) rfl
    obtain ⟨u2,_,arg2⟩ := pure_step at2
      (loans .fused 318 (by decide)) (d := 445) (fn := 97) rfl
    obtain ⟨u3,_,arg3⟩ := pure_step at3
      (loans .fused 321 (by decide)) (d := 449) (fn := 194) rfl
    obtain ⟨u4,_,arg4⟩ := pure_step rest3.single
      (loans .fused 323 (by decide)) (d := 453) (fn := 111) rfl
    have copy : u1 (.localSlot 437) = .bits k := by
      apply arg1.ops.extract (lo := 12) (len := 1) held rfl
      intro m live
      rw [←overwrite live]
      rfl
    have saved := (arg1.saved_locals (keep := [437]) rfl (by decide)).trans
      ((arg2.kept rfl (by decide)).trans
        ((arg3.kept rfl (by decide)).trans
          ((arg4.kept rfl (by decide)).trans
            (send.ops.kept rfl))))
    rw [send.moved 0 437 rfl,saved.slot_eq List.mem_cons_self,copy]
  | prefixed =>
    obtain ⟨_,at1,rest1⟩ := walk.uncons
    obtain ⟨_,at2,rest2⟩ := rest1.uncons
    obtain ⟨u1,_,arg1⟩ := pure_step at1
      (loans .prefixed 410 (by decide)) (d := 600) (fn := 194) rfl
    obtain ⟨u2,_,arg2⟩ := pure_step at2
      (loans .prefixed 417 (by decide)) (d := 605) (fn := 194) rfl
    obtain ⟨u3,_,arg3⟩ := pure_step rest2.single
      (loans .prefixed 423 (by decide)) (d := 609) (fn := 111) rfl
    have copy : u1 (.localSlot 597) = .bits k := by
      apply arg1.ops.extract (lo := 12) (len := 1) held rfl
      intro m live
      rw [←overwrite live]
      rfl
    have saved := (arg1.saved_locals (keep := [597]) rfl (by decide)).trans
      ((arg2.kept rfl (by decide)).trans
        ((arg3.kept rfl (by decide)).trans
          (send.ops.kept rfl)))
    rw [send.moved 0 597 rfl,saved.slot_eq List.mem_cons_self,copy]
  | batchKey =>
    obtain ⟨_,at1,rest1⟩ := walk.uncons
    obtain ⟨_,at2,rest2⟩ := rest1.uncons
    obtain ⟨u1,_,arg1⟩ := pure_step at1
      (loans .batchKey 356 (by decide)) (d := 507) (fn := 194) rfl
    obtain ⟨u2,_,arg2⟩ := pure_step at2
      (loans .batchKey 360 (by decide)) (d := 512) (fn := 194) rfl
    obtain ⟨u3,_,arg3⟩ := pure_step rest2.single
      (loans .batchKey 363 (by decide)) (d := 516) (fn := 111) rfl
    have copy : u1 (.localSlot 504) = .bits k := by
      apply arg1.ops.extract (lo := 12) (len := 1) held rfl
      intro m live
      rw [←overwrite live]
      rfl
    have saved := (arg1.saved_locals (keep := [504]) rfl (by decide)).trans
      ((arg2.kept rfl (by decide)).trans
        ((arg3.kept rfl (by decide)).trans
          (send.ops.kept rfl)))
    rw [send.moved 0 504 rfl,saved.slot_eq List.mem_cons_self,copy]

theorem collector_counter (loans : VectorLoans lib) (batch : s.single = false)
    (seen : Occurs ps s.collectPC p)
    (run : Execution (handler lib fuel depth) lib.cleanup s.path.method post y
      (some 0) origin x ps) (event : p.event = some ev)
    (ready : ∀ m, Before lib s.path.method s.startPC origin m →
      m (.localSlot (counterSlot s)) = .bits k) :
    ev.request.values[0]? = some (.bits k) := by
  obtain ⟨m,prior,walk⟩ := collect_walk (seen.prefix_run run)
  obtain ⟨mid,send⟩ := prepared_at (seen.valid run) seen.pc event
  exact copied_counter loans batch walk send (ready m prior)

theorem KeyOrigin.switch_count (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (loans : VectorLoans lib)
    (visit : VisitedFrame lib pick entry fuel depth ScheduleSite.batchKey.path.method
      x mem xs post ans y a ps)
    (seen : Occurs ps ScheduleSite.batchKey.collectPC p) (event : p.event = some ev) :
    ev.request.values[0]? = some (.bits k) := by
  have frame := (init.frame (solo := false) visit.1 (by intro h; contradiction)).1
  apply collector_counter (s := .batchKey) loans rfl seen visit.2.2.2 event
  intro m prior
  exact (init.storage.key_live frame std read prior (by decide)).gates rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
