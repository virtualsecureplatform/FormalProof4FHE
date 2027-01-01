module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOracleBoxes

@[expose] public section
/-! Preserve every extracted key column vector until its borrow in the collector. -/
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
open Parents (mainAddress switchAddress atCell Pass)
open NativeRootMessage (Digest)
variable {bank : Bool → List Digest} {ds : List Digest} {front : Bool}
open Parents (localPointer transfer Slicing)
variable {pre : Bool} {m₀ : Heap}
variable {pcs : List Nat} {id : Nat}
open HayateRustUllbcRelocate (pop pop_push addr_inverse value_inverse)
variable {param : Addr} {out : Datum} {r₀ : RosterMethods}
open HayateRustUllbc (Invocation)
open HayateRustUllbcCall (resolve)
open HayateRustUllbcExit (leave)
open HayateRustUllbcEval (tagOrBits)
variable {inv : Invocation} {child : Child S} {current written : Heap}
    {input : Datum} {op : ResultOp} {fromTag toTag : Nat}
theorem columns_step (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (key : ∀ solo, s = keySite solo → KeyFrame solo k origin)
    (before : Before lib s.path.method j origin mem)
    (tr : Transition lib s.path.method j mem after) (pc : j ∈ s.columnRegion) :
    after (.localSlot s.columnsSlot) = mem (.localSlot s.columnsSlot) := by
  have ok := List.all_eq_true.mp (column_clear s) j pc
  cases s with
  | direct =>
    have hold := init.storage.guarded_step (keep := [134]) (exceptions := directLoans)
      rfl tr ok (fun h => direct_loans init.storage before h (by decide))
    exact hold.slot List.mem_cons_self
  | fused =>
    have hold := guarded_parent (keep := [171]) init.host.foreign init.storage.clean tr
      ScheduleSite.fused.columnLoans ok (batch_column_loans init.host.foreign before)
    exact hold.slot_eq List.mem_cons_self
  | prefixed =>
    rcases Bool.or_eq_true_iff.mp ok with box | free
    · exact boxes_keep_columns init.host.boxes init.host.foreign (by simpa using box) before tr
    have hold := guarded_parent (keep := [191]) init.host.foreign init.storage.clean tr
      ScheduleSite.prefixed.columnLoans free (prefix_column_loans init.host.foreign before)
    exact hold.slot_eq List.mem_cons_self
  | singleKey =>
    obtain ⟨whereAt,guarded⟩ := Bool.and_eq_true_iff.mp ok
    have start := key true rfl
    obtain ⟨_,input⟩ := (init.storage.key_live start std read before whereAt).transcript start
    exact (init.storage.guarded_step (keep := [160]) (exceptions := singleLoans)
      rfl tr guarded (single_loans init.storage before input)).slot List.mem_cons_self
  | batchKey =>
    obtain ⟨whereAt,guarded⟩ := Bool.and_eq_true_iff.mp ok
    have start := key false rfl
    obtain ⟨_,input⟩ := (init.storage.key_live start std read before whereAt).transcript start
    exact (init.storage.guarded_step (keep := [67]) (exceptions := batchLoans)
      rfl tr guarded (batch_loans init.storage before input (by decide))).slot List.mem_cons_self

theorem column_lifetime (pick : Decode α S) (a : Call α)
    (init : KeyOrigin lib entry packet k) (svc : OracleMethods lib r₀)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (key : ∀ solo, s = keySite solo → KeyFrame solo k origin)
    (bank : ∀ m, Before lib s.path.method s.oraclePc origin m → BankAt s origin m ds)
    (seen : Before lib s.path.method s.startPC origin mem) :
    OriginalVector s origin mem ds := by
  apply frame_interval seen (column_intervals s).1 (by cases s <;> decide) (column_intervals s).2
    (fun _ _ => svc.extracted pick a bank)
  intro j m m' pc before step held
  obtain ⟨param,ptr,loaded,data⟩ := held
  exact ⟨param,ptr,(columns_step init std read key before step pc).trans loaded,data⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
