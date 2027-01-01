module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBankColumns

@[expose] public section
/-! Verify both public oracle dereferences and every argument that selects the commitment slice. -/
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
def oracleHead := [0,2,4,5,6,10,13,16]
def oracleEdge : Incoming
  | 21 => some 16
  | _ => none

set_option maxHeartbeats 18000000 in
theorem oracle_guard (b : Bool) :
    Parents.backwards (columnMethod b) oracleHead.contains = true ∧
    oracleHead.all (plainBlock [2] (columnMethod b)) = true ∧
    uniqueFrom (columnMethod b) oracleEdge = true := by
  cases b <;> decide +kernel

theorem Storage.oracle_head (safe : Storage lib)
    (seen : Before lib (columnMethod b) 16 origin mem) : Loop.Wiring.Kept [2] origin mem := by
  apply seen.kept (oracle_guard b).1 (by cases b <;> decide) rfl
  intro j m m' live _ tr
  have code := List.all_eq_true.mp (oracle_guard b).2.1 _ (by simpa using live)
  have h := safe.step (by cases b <;> rfl) tr code
  cases b <;> exact h.kept

def oracleSlice (b : Bool) := if b then 22 else 21

theorem OracleMethods.full_slice (svc : OracleMethods lib r₀)
    (bank : BorrowedBank b origin ptr n)
    (seen : Before lib (columnMethod b) 21 origin mem) :
    mem (.localSlot (oracleSlice b)) = .pointer ptr (some n) := by
  obtain ⟨m,before,step⟩ := step_back (j := 16) seen (oracle_guard b).2.2
    (by cases b <;> decide) (by decide) rfl
  obtain ⟨a,ds,ref,out,rfl,load,rfl⟩ := bank.saved (svc.safe.oracle_head before)
  obtain ⟨mid,_,derefed⟩ := pure_step (d := oracleSlice b) (fn := 97) step.transition
    (svc.slice b) (by cases b <;> rfl)
  have loan : mid (.localSlot (oracleSlice b + 1)) = .pointer (bankField b a) none := by
    refine derefed.ops.extract (lo := 12) (len := 2) ref (by cases b <;> rfl) ?_
    intro m h
    rw [←overwrite h]
    cases b <;> rfl
  obtain ⟨rs,got,eq⟩ := derefed.borrowed loan (by cases b <;> rfl) (by cases b <;> rfl)
    (by cases b <;> exact out)
  cases Datum.vector.inj (Option.some.inj (got.symm.trans load))
  rwa [List.length_map] at eq

theorem OracleMethods.returned_vector (svc : OracleMethods lib r₀)
    (bank : BorrowedBank b origin ptr n)
    (seen : Before lib (columnMethod b) 21 origin mem)
    (step : Transition lib (columnMethod b) 21 mem after) :
    ∃ param, after (.localSlot (columnSlot b)) = columnVector param ptr n := by
  have ref := svc.full_slice bank seen
  obtain ⟨mid,ev,cols⟩ := pure_step (d := columnSlot b) (fn := 353) step
    (svc.columns b) (by cases b <;> rfl)
  have data : mid (.localSlot (oracleSlice b - 1)) = .pointer ptr (some n) := by
    exact cols.ops.slice (lo := 0) (a := 18854) (b := 7055) (c := 533) (e := 18853)
      ref (by cases b <;> rfl) (by cases b <;> rfl)
  have arg := (cols.moved 1 (oracleSlice b - 1) (by cases b <;> rfl)).trans (congrArg some data)
  obtain ⟨param,p,t,req,ans⟩ := svc.exactColumns _ _ _ cols.answer
  rw [req] at arg
  cases Option.some.inj arg
  exact ⟨param,cols.stored.trans ans⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
