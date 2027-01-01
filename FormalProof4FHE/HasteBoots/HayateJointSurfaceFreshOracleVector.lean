module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshNestedResult

@[expose] public section
/-! Bind each extracted vector to the original setup using the actual nested verifier invocation. -/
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
def ScheduleSite.oracleArg : ScheduleSite → Nat
  | .direct => 139
  | .fused => 176
  | .prefixed => 196
  | .singleKey => 164
  | .batchKey => 71

def ScheduleSite.oracleOff : ScheduleSite → Nat
  | .direct => 20
  | .fused | .prefixed => 16
  | .singleKey => 11
  | .batchKey => 8

def ScheduleSite.oraclePtr (s : ScheduleSite) (p : Addr) := bankField s.rotation (s.oracleKey p)

def OriginalVector (s : ScheduleSite) (origin mem : Heap) (ds : List Digest) :=
  ∃ param ptr, mem (.localSlot s.columnsSlot) = columnVector param ptr ds.length ∧
    Loop.Wiring.Outer ptr ∧ (s.rotation = false → SecureRef true ptr) ∧ Stored origin ptr ds

theorem forward_bank (live : BankAt s origin mem ds)
    (send : PreparedAt s.path.method s.oraclePc mem middle ev)
    (arity : ev.request.values.length = (sourceBody (columnMethod s.rotation)).arity) :
    ∃ ptr, Loop.Wiring.Outer ptr ∧ (s.rotation = false → SecureRef true ptr) ∧
      Stored origin ptr ds ∧ BorrowedBank s.rotation
        (enter (columnMethod s.rotation) ev.taken ev.request.values) (migrate push ptr) ds.length := by
  obtain ⟨addr,ref,out,secure,first,load⟩ := live
  have arg : middle (.localSlot s.oracleArg) = .pointer (s.oracleKey addr) none := by
    apply send.ops.extract (lo := s.oracleOff) (len := if s.rotation then 2 else 1)
      ref (by cases s <;> rfl)
    intro m h
    rw [←overwrite h]
    cases s <;> rfl
  have saved := send.saved [] (by cases s <;> rfl)
  have key := (send.argument (n := 1) (d := s.oracleArg) arity (by cases s <;> rfl)).trans
    (congrArg (value push) arg)
  have outer : Loop.Wiring.Outer (s.oraclePtr addr) := by cases s <;> exact out
  refine ⟨s.oraclePtr addr,outer,?_,first,migrate push (s.oracleKey addr),ds,key,outer_push _,
    ?_,?_,rfl⟩
  · intro h
    cases s <;> exact secure h
  · cases s <;> rfl
  exact load.enter (i := columnMethod s.rotation) (after :=
    enter (columnMethod s.rotation) ev.taken ev.request.values) outer ⟨_,_,saved,rfl⟩

set_option maxHeartbeats 55000000 in
set_option maxRecDepth 88000 in
theorem OracleMethods.extracted (pick : Decode α S) (a : Call α)
    (svc : OracleMethods lib r₀)
    (bank : ∀ m, Before lib s.path.method s.oraclePc origin m → BankAt s origin m ds)
    (seen : Before lib s.path.method s.oracleExtract origin mem)
    (step : Transition lib s.path.method s.oracleExtract mem after) :
    OriginalVector s origin after ds := by
  obtain ⟨_,_,_,prior,call,ops,test⟩ := oracle_path seen
  obtain ⟨ok,held⟩ := oracle_success ops test step
  obtain ⟨ev,mid,_,_,_,_,_,ready,frame,ret⟩ := child_frame
    (k := columnMethod s.rotation) (d := s.oracleResultSlot) call (by cases s <;> decide +kernel)
  obtain ⟨ptr,out,guard,first,loan⟩ := forward_bank (bank _ prior) ready frame.size
  rw [ret,preserved_tag frame.returned] at ok
  obtain ⟨param,eq⟩ := svc.oracle_result pick a frame loan (fun _ => ok)
  exact ⟨param,ptr,held _ _ _ (ret.trans eq),out,guard,first⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
