module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBankBorrow

@[expose] public section
/-! Read the successful return block of each public oracle and export the column references. -/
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
def nextBlock (lib : Imports S) (i j : Nat) (mem : Heap) :=
  ((source i j).bind (fun b => HayateRustUllbcExit.leave lib.cleanup false mem b.exit)).map Prod.fst

theorem next_block {pc : Option Nat} (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (site : p.number = j) (target : nextBlock lib i j p.current = some pc) : p.next = pc := by
  subst j
  simpa only [nextBlock,valid.hit,Option.bind_eq_bind,Option.bind_some,valid.leaves,
    Option.map_some,Option.some.injEq] using target

theorem oracle_return
    (run : Execution (handler lib fuel depth) lib.cleanup (columnMethod b) post y
      (some 23) mem x ps)
    (hold : mem (.localSlot (columnSlot b)) = columnVector param ptr n) :
    post (.localSlot 0) = OracleResult b param ptr n := by
  cases ps with
  | nil =>
    generalize he : some (23 : Nat) = pc at run
    cases run
    contradiction
  | cons p tail =>
    obtain ⟨ok,rest⟩ := Loop.at_tail (pre := []) (p := p) (rest := tail) run rfl
    obtain ⟨here,heap,_⟩ := Loop.begins run
    have pos := (Option.some.inj here).symm
    have exit : (source (columnMethod b) 23).map (·.exit) = some .ret := by cases b <;> rfl
    rw [←pos,ok.hit,Option.map_some,Option.some.injEq] at exit
    have leaves := ok.leaves
    rw [exit,HayateRustUllbcExit.leave] at leaves
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp leaves
    have done : p.next = none := (Prod.mk.inj (Option.some.inj eq)).1.symm
    rw [(rest.end_state done).1]
    have step : Transition lib (columnMethod b) 23 mem p.after :=
      ⟨p,_,_,ok,pos,heap.symm,rfl⟩
    apply step.observed
    intro u gas stack
    rw [←overwrite hold]
    cases b <;> rfl

theorem OracleMethods.oracle_result (pick : Decode α S) (a : Call α)
    (svc : OracleMethods lib r₀)
    (frame : Frame lib fuel depth (columnMethod b) x mem xs post ans y)
    (bank : BorrowedBank b (enter (columnMethod b) mem xs) (migrate push ptr) n)
    (passed : MachineCode.passed (columnMethod b) post) :
    ∃ param, ans.value = OracleResult b param ptr n := by
  obtain ⟨ps,run,_⟩ := frame.trace
  obtain ⟨p,seen⟩ := columns_called pick a svc.boundary frame passed run
  obtain ⟨param,columns⟩ := svc.returned_vector bank (seen.prefix_run run) (seen.move run)
  obtain ⟨_,_,eq⟩ := List.mem_iff_append.mp seen.member
  obtain ⟨ok,rest⟩ := Loop.at_tail run eq
  have target := next_block (pc := some 23) ok seen.pc (by cases b <;> rfl)
  rw [target] at rest
  have out := oracle_return rest columns
  have sent := (reply_iff.mp frame.returned).1
  rw [out] at sent
  exact ⟨_,oracle_export (Option.some.inj sent.symm)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
