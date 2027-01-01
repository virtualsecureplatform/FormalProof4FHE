module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStageReturn

@[expose] public section
/-! Identify the stage cells in the receipt with the physical slice read by the successful schedule call. -/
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
theorem ScheduleSite.delivered
    (ad : Scheduling lib f) (safe : ReadOnly lib)
    (path : s.Steps lib m₁ m₂ m₃ m₄ m₅ m₆)
    (last : s.Last lib m₆ mem)
    (sent : PreparedAt s.path.method s.path.forward mem middle ev)
    (good : m₂ (.localSlot s.path.slot) = rs.success)
    (start : m₁ (.localSlot s.stages.vector) = .vector rows)
    (arg : rs.stages.arg = (s.stageRef rows).arg) :
    ev.request.values[3]?.bind (borrowSlice ev.taken) = some rows := by
  have kept := path.stage_kept ad safe
  have live := (kept.slot_eq (List.mem_singleton_self _)).trans start
  rcases last with ⟨skip,rfl⟩ | ⟨j,extra,step⟩
  · exact s.stage_sent sent ((path.stage_return skip good).trans arg) live
  obtain ⟨now,slot⟩ := s.stage_again ad extra step live
  exact s.stage_sent sent slot now

theorem ScheduleSite.stage_receipt
    (run : Execution (handler lib fuel depth) lib.cleanup s.path.method post y (some 0) mem x ps)
    (ad : Scheduling lib f) (safe : ReadOnly lib) (precise : ScheduleMethod f)
    (seen : Occurs ps s.path.forward p)
    (sent : PreparedAt s.path.method s.path.forward p.mem middle ev)
    (payload : CallerReads lift ev.taken ev.request.values cells) :
    ∃ q e z rs, s.Checked lib f ps q e z rs ev ∧
      (borrowSlice e.taken rs.stages.arg).map liftedSlice = some cells.stages := by
  obtain ⟨q,hit,a,b,c,d,steps,last⟩ := s.trail run seen
  obtain ⟨e,read,_⟩ := read_only_call (ad.checks s) (hit.valid run) hit.pc
    (d := s.path.slot) (fn := 142) (by cases s <;> decide +kernel)
  obtain ⟨z,send⟩ := prepared_at (hit.valid run) hit.pc read.event
  obtain ⟨rs,args,bad|good⟩ := precise _ _ _ read.value
  · exact False.elim (steps.rejected (read.stored.trans bad))
  have extracted := steps.accepted (r := rs) (read.stored.trans good)
  obtain ⟨kept,roots⟩ := s.forwarded ad last sent extracted
  have cert : s.Checked lib f ps q e z rs ev :=
    ⟨hit,read,send,args,good,(steps.kept ad safe).trans kept,roots⟩
  obtain ⟨rows,src,arg,loaded⟩ := cert.stage_input run ad
  have sentRows := s.delivered ad safe steps last sent (read.stored.trans good) src arg
  exact ⟨q,e,z,rs,cert,by rw [loaded,←sentRows]; exact payload.stages⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
