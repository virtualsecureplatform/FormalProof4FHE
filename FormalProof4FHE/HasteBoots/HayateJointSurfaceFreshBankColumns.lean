module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBankSite

@[expose] public section
/-! Describe the physical column vector and its return to the parent address space. -/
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
/-- A reference to the selected setup commitment at each position. -/
def columnVector (param ptr : Addr) (n : Nat) :=
  Datum.vector ((List.range n).map fun i => Datum.data 136 none
    [.pointer param none,.pointer ((ptr.slice n).element i) none])

def ColumnMethod (f : PureFn) :=
  ∀ mem xs out, f mem xs = some out →
    ∃ param ptr n, xs = [.pointer param none,.pointer ptr (some n)] ∧
      out = columnVector param ptr n

def oracleTag (rot : Bool) := if rot then 139 else 594

def OracleResult (rot : Bool) (param ptr : Addr) (n : Nat) :=
  Datum.data (oracleTag rot) (some 0) [columnVector param ptr n]

theorem oracle_export (eq : value push out = OracleResult b param (migrate push ptr) n) :
    out = OracleResult b (migrate pop param) ptr n := by
  rw [←value_inverse push pop pop_push out,eq]
  simp only [OracleResult,columnVector,value,map_eq,List.map_cons,List.map_nil,List.map_map,
    Function.comp_def,HayateRustUllbcRelocate.address]
  have back : migrate pop (migrate push ptr) = ptr := addr_inverse push pop pop_push ptr
  rw [back]

/-- Both helpers receive the public key as argument 1, in local 2. -/
def BorrowedBank (b : Bool) (mem : Heap) (ptr : Addr) (n : Nat) :=
  ∃ a ds, mem (.localSlot 2) = .pointer a none ∧ Loop.Wiring.Outer a ∧
    ptr = bankField b a ∧ Stored mem ptr ds ∧ n = ds.length

theorem BorrowedBank.saved (h : BorrowedBank b mem ptr n)
    (hold : Loop.Wiring.Kept [2] mem after) : BorrowedBank b after ptr n := by
  obtain ⟨a,ds,ref,key,rfl,load,rfl⟩ := h
  have outer : Loop.Wiring.Outer (bankField b a) := by cases b <;> exact key
  refine ⟨a,ds,(hold.slot_eq List.mem_cons_self).trans ref,key,rfl,?_,rfl⟩
  unfold Stored
  rw [hold.load outer]
  exact load

structure OracleMethods (lib : Imports S) (r₀ : RosterMethods) : Prop where
  boundary : Cells.Boundary lib
  safe : Storage lib
  slice : ∀ b, ReadOnlyAt lib (columnMethod b) 16 derefVec
  columns : ∀ b, ReadOnlyAt lib (columnMethod b) 21 r₀.columns
  exactColumns : ColumnMethod r₀.columns

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
