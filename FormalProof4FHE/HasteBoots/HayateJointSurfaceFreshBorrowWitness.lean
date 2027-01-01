module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshScheduleWitness

@[expose] public section
/-! Unify plain and scheduled reads while retaining the successful checker call on each scheduled route. -/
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
def BorrowSite.schedule : BorrowSite → Option ScheduleSite
  | .plainDirect | .plainFused | .plainPrefixed => none
  | .direct => some .direct
  | .fused => some .fused
  | .prefixed => some .prefixed
  | .singleKey => some .singleKey
  | .batchKey => some .batchKey

def BorrowSite.wrapper (bs : BorrowSite) :=
  match bs.schedule with
  | none => bs.path.consume
  | some s => s.path.forward

structure BorrowSite.Witness (bs : BorrowSite) (lib : Imports S) (f : PureFn)
    (ps : List (Passage S)) (r : Passage S) (rows : List Datum) (ev : Receipt) : Prop where
  seen : Occurs ps bs.path.borrow r
  source : r.mem (.localSlot bs.path.vector) = .vector rows
  kept : Loop.Wiring.Kept bs.region r.mem ev.taken
  arg : ev.request.values[2]? = some (bs.rootRef rows).arg
  checked : ∀ s, bs.schedule = some s → ∃ q e z rs,
    s.Checked lib f ps q e z rs ev ∧ Loop.Wiring.Kept bs.region r.mem q.mem

theorem BorrowSite.plain
    (run : Execution (handler lib fuel depth) lib.cleanup bs.path.method post y (some 0) mem x ps)
    (ad : Scheduling lib f) (plain : bs.schedule = none)
    (seen : Occurs ps bs.wrapper p) (sent : PreparedAt bs.path.method bs.wrapper p.mem middle ev) :
    ∃ r rows, bs.Witness lib f ps r rows ev := by
  rw [wrapper,plain] at seen sent
  obtain ⟨r,rows,root,kept,src,arg⟩ := bs.read run ad seen sent
  have index : bs.index = 2 := by cases bs <;> cases plain <;> rfl
  rw [index] at arg
  refine ⟨r,rows,root,src,kept.trans (sent.saved _ ?_),arg,?_⟩
  · cases bs <;> cases plain <;> rfl
  intro s eq
  rw [plain] at eq
  contradiction

theorem ScheduleSite.witness
    (run : Execution (handler lib fuel depth) lib.cleanup s.path.method post y (some 0) mem x ps)
    (ad : Scheduling lib f) (safe : ReadOnly lib) (precise : ScheduleMethod f)
    (seen : Occurs ps s.path.forward p)
    (sent : PreparedAt s.path.method s.path.forward p.mem middle ev) :
    ∃ r rows, s.borrow.Witness lib f ps r rows ev := by
  obtain ⟨q,e,z,rs,cert⟩ := s.checked run ad safe precise seen sent
  obtain ⟨r,rows,root,kept,src,arg⟩ := cert.vector run ad
  refine ⟨r,rows,root,src,kept.trans cert.kept,cert.roots.trans (congrArg some arg),?_⟩
  intro t eq
  have here : s.borrow.schedule = some s := by cases s <;> rfl
  rw [here,Option.some.injEq] at eq
  subst t
  exact ⟨q,e,z,rs,cert,kept⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
