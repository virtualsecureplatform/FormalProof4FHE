module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshScheduleForward

@[expose] public section
/-! Require a successful translated checker invocation in the recorded frame before any scheduled wrapper. -/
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
structure ScheduleSite.Checked (s : ScheduleSite) (lib : Imports S) (f : PureFn)
    (ps : List (Passage S)) (q : Passage S) (e : Receipt) (z : Heap)
    (rs : ScheduleRefs) (ev : Receipt) : Prop where
  seen : Occurs ps s.path.check q
  call : ReadMethod lib q e s.path.method s.path.check s.path.slot 142 f
  send : PreparedAt s.path.method s.path.check q.mem z e
  args : rs.Sent e.request.values
  success : e.answer.value = rs.success
  kept : Loop.Wiring.Kept s.borrow.region q.mem ev.taken
  roots : ev.request.values[2]? = some rs.roots.arg

theorem ScheduleSite.checked
    (run : Execution (handler lib fuel depth) lib.cleanup s.path.method post y (some 0) mem x ps)
    (ad : Scheduling lib f) (safe : ReadOnly lib) (precise : ScheduleMethod f)
    (seen : Occurs ps s.path.forward p) (sent : PreparedAt s.path.method s.path.forward p.mem middle ev) :
    ∃ q e z rs, s.Checked lib f ps q e z rs ev := by
  obtain ⟨q,hit,a,b,c,d,steps,last⟩ := s.trail run seen
  obtain ⟨e,read,_⟩ := read_only_call (ad.checks s) (hit.valid run) hit.pc
    (d := s.path.slot) (fn := 142) (by cases s <;> decide +kernel)
  obtain ⟨z,send⟩ := prepared_at (hit.valid run) hit.pc read.event
  obtain ⟨rs,args,bad|good⟩ := precise _ _ _ read.value
  · exact False.elim (steps.rejected (read.stored.trans bad))
  have extracted := steps.accepted (r := rs) (read.stored.trans good)
  obtain ⟨kept,roots⟩ := s.forwarded ad last sent extracted
  exact ⟨q,e,z,rs,hit,read,send,args,good,(steps.kept ad safe).trans kept,roots⟩

theorem ScheduleSite.Checked.vector
    (checked : s.Checked lib f ps q e z rs ev)
    (run : Execution (handler lib fuel depth) lib.cleanup s.path.method post y (some 0) mem x ps)
    (ad : Scheduling lib f) :
    ∃ r rows, Occurs ps s.borrow.path.borrow r ∧
      Loop.Wiring.Kept s.borrow.region r.mem q.mem ∧
      r.mem (.localSlot s.borrow.path.vector) = .vector rows ∧
      rs.roots.arg = (s.borrow.rootRef rows).arg := by
  have method : s.borrow.path.method = s.path.method := by cases s <;> rfl
  have pc : s.borrow.path.consume = s.path.check := by cases s <;> rfl
  obtain ⟨r,rows,root,kept,src,arg⟩ := s.borrow.read (ps := ps) (p := q)
    (fuel := fuel) (depth := depth) (post := post) (mem := mem) (y := y) (x := x)
    (middle := z) (ev := e) (by rw [method]; exact run) ad
    (by rw [pc]; exact checked.seen) (by rw [method,pc]; exact checked.send)
  have idx : s.borrow.index = 9 := by cases s <;> rfl
  rw [idx,checked.args.roots] at arg
  exact ⟨r,rows,root,kept,src,Option.some.inj arg⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
