module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshScheduleKept

@[expose] public section
/-! Track the returned root reference through the optional stage dereference and wrapper call. -/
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
structure ReturnLoan where
  slot : Nat
  index : Nat
  sourceTy : Nat
  sliceTy : Nat
  targetTy : Nat

def ScheduleSite.loan : ScheduleSite → ReturnLoan
  | .direct => ⟨395,19,7894,108708,8009⟩
  | .fused => ⟨549,19,11697,108769,11753⟩
  | .prefixed => ⟨701,19,24323,108963,24378⟩
  | .singleKey => ⟨370,14,32426,109140,32490⟩
  | .batchKey => ⟨553,14,41936,109298,41982⟩

theorem ScheduleSite.reborrow (ops : Locals s.path.method s.next mem middle)
    {ref : SliceRef} (src : mem (.localSlot s.path.roots) = ref.arg) :
    middle (.localSlot s.loan.slot) = ref.arg :=
  ops.slice (lo := s.loan.index) (a := s.loan.sourceTy) (b := s.loan.sliceTy)
    (c := 533) (e := s.loan.targetTy) src (by cases s <;> rfl) (by cases s <;> rfl)

set_option maxHeartbeats 14000000 in
theorem ScheduleSite.forwarded (ad : Scheduling lib f)
    (last : s.Last lib mem after)
    (sent : PreparedAt s.path.method s.path.forward after middle ev)
    {ref : SliceRef} (src : mem (.localSlot s.path.roots) = ref.arg) :
    Loop.Wiring.Kept s.borrow.region mem ev.taken ∧ ev.request.values[2]? = some ref.arg := by
  rw [sent.moved 2 s.loan.slot (by cases s <;> rfl)]
  have final := sent.saved s.borrow.region (by cases s <;> rfl)
  rcases last with ⟨none,rfl⟩ | ⟨j,extra,step⟩
  · have next : s.next = s.path.forward := by rw [next,none]; rfl
    exact ⟨final,congrArg some (s.reborrow (by rw [next]; exact sent.ops) src)⟩
  have nxt : s.next = j := by rw [next,extra]; rfl
  obtain ⟨m,e,send⟩ := pure_step step (ad.extra s j extra)
    (d := s.loan.slot+2) (fn := 139) (by cases s <;> cases extra <;> decide +kernel)
  have before := send.kept (keep := s.borrow.region) (by cases s <;> cases extra <;> rfl)
    (by cases s <;> decide +kernel)
  have past := send.saves (keep := [s.loan.slot]) (by cases s <;> cases extra <;> rfl)
    (by cases s <;> decide +kernel)
  have intact := sent.ops.kept (keep := [s.loan.slot]) (by cases s <;> cases extra <;> rfl)
  have slot := s.reborrow (middle := m) (by rw [nxt]; exact send.ops) src
  exact ⟨before.trans final,congrArg some
    (((past.trans intact).slot_eq (List.mem_singleton_self _)).trans slot)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
