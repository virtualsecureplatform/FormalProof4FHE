module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBorrowWitness

@[expose] public section
/-! Recover the commitment values by reading precisely the elements of the observed root vector. -/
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
theorem BorrowSite.witness
    (run : Execution (handler lib fuel depth) lib.cleanup bs.path.method post y (some 0) mem x ps)
    (ad : Scheduling lib f) (safe : ReadOnly lib) (precise : ScheduleMethod f)
    (seen : Occurs ps bs.wrapper p) (sent : PreparedAt bs.path.method bs.wrapper p.mem middle ev) :
    ∃ r rows, bs.Witness lib f ps r rows ev := by
  cases eq : bs.schedule with
  | none => exact bs.plain run ad eq seen sent
  | some s =>
    have back : bs = s.borrow := by cases bs <;> cases eq <;> rfl
    subst bs
    have method : s.borrow.path.method = s.path.method := by cases s <;> rfl
    have pc : s.borrow.wrapper = s.path.forward := by cases s <;> rfl
    rw [method] at run
    rw [pc] at seen
    rw [method,pc] at sent
    exact s.witness run ad safe precise seen sent

theorem BorrowSite.Witness.contents (source : bs.Witness lib f ps r rows ev) :
    ev.taken (.localSlot bs.path.vector) = .vector rows :=
  (source.kept.slot_eq (by cases bs <;> decide +kernel)).trans source.source

theorem BorrowSite.Witness.slice (source : bs.Witness lib f ps r rows ev) :
    borrowSlice ev.taken (bs.rootRef rows).arg = some rows := by
  simp only [borrowSlice,rootRef,SliceRef.arg,Addr.load,source.contents,Datum.present,
    Datum.elements,Option.bind_eq_bind,Option.bind_some,ite_true,le_refl,List.take_length]

theorem BorrowSite.Witness.values (source : bs.Witness lib f ps r rows ev)
    (read : CallerReads lift ev.taken ev.request.values cells) :
    (rows.mapM (borrowOne ev.taken)).map liftedSlice = some cells.roots := by
  have root := read.roots
  rw [source.arg,Option.bind_some,borrowRoots,source.slice] at root
  exact root

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
