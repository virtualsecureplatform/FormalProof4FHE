module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBorrowValues

@[expose] public section
/-! Select the actual vector borrow from the opening log index, entry API and optional layout argument. -/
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
def rootBorrow : Bool → Entry → Bool → BorrowSite
  | true, .direct16, false => .plainDirect
  | true, .batch, false => .plainFused
  | true, .general17, false => .plainPrefixed
  | true, .direct16, true => .direct
  | true, .batch, true => .fused
  | true, .general17, true => .prefixed
  | false, .direct16, _ => .singleKey
  | false, _, _ => .batchKey

theorem root_method (b : Bool) (v : Entry) (lift : Bool) :
    (rootBorrow b v lift).path.method = role b v := by
  cases b <;> cases v <;> cases lift <;> rfl

theorem parent_wrapper (site : parentPort (role b v) j lift = true) :
    j = (rootBorrow b v lift).wrapper := by
  cases b <;> cases v <;> cases lift <;>
    simp [parentPort,role,HayateRustRoles.keyId,HayateRustRoles.singleGate,
      HayateRustEntry.Entry.inner,HayateRustSource.direct.id,HayateRustSource.fused.id,
      HayateRustSource.prefixed.id,HayateRustSource.key.id,HayateRustSource.keyBatch.id] at site <;> exact site

theorem FromCaller.borrowed
    (call : FromCaller lift cells p ev (role b v) middle)
    (run : Execution (handler lib fuel depth) lib.cleanup (role b v) post y (some 0) mem x ps)
    (member : p ∈ ps) (ad : Scheduling lib f) (safe : ReadOnly lib)
    (precise : ScheduleMethod f) :
    ∃ r rows, (rootBorrow b v lift).Witness lib f ps r rows ev ∧
      (rows.mapM (borrowOne ev.taken)).map liftedSlice = some cells.roots := by
  have pc := parent_wrapper (b := b) (v := v) call.site
  have sent := call.sent
  rw [pc] at sent
  rw [←root_method b v lift] at run sent
  obtain ⟨r,rows,source⟩ := BorrowSite.witness run ad safe precise ⟨member,pc⟩ sent
  exact ⟨r,rows,source,source.values call.read⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
