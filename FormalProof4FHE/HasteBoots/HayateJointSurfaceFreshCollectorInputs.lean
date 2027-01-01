module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshExtraMethods

@[expose] public section
/-! Specify the full-vector borrows of the two direct and three batched commitment collectors. -/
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
def ScheduleSite.isDirect : ScheduleSite → Bool
  | .direct | .singleKey => true
  | _ => false

def ScheduleSite.payloadSlot : ScheduleSite → Nat
  | .singleKey | .batchKey => 7
  | _ => 4

def ScheduleSite.columnsSlot : ScheduleSite → Nat
  | .direct => 134
  | .fused => 171
  | .prefixed => 191
  | .singleKey => 160
  | .batchKey => 67

def ScheduleSite.packetTag : ScheduleSite → Nat
  | .direct => 30
  | .fused => 45
  | .prefixed => 46
  | .singleKey => 82
  | .batchKey => 189

def ScheduleSite.digitRef (s : ScheduleSite) (p : Addr) :=
  p.field (.adt s.packetTag none) (match s with
    | .direct | .fused => 1
    | .prefixed => 2
    | .singleKey | .batchKey => 0)

def ScheduleSite.carryRef (s : ScheduleSite) (p : Addr) :=
  (p.field (.adt s.packetTag none) (if s.payloadSlot = 4 then 5 else 3)).field
    (.adt (if s.isDirect then 79 else 186) none) 0

def ScheduleSite.columnRef (s : ScheduleSite) := Addr.root (.localSlot s.columnsSlot)

/-- A slice at the original vector address covers every element of that vector. -/
def FullView (mem : Heap) (ptr : Addr) (arg : Option Datum) :=
  ∃ rows, ptr.load mem = some (.vector rows) ∧ arg = some (.pointer ptr (some rows.length))

def InitialView : ScheduleSite → Heap → Addr → Option Datum → Prop
  | .direct,_,p,arg =>
    arg = some (.data 175 (some 1) [.pointer (p.field (.adt 30 none) 2) none])
  | .singleKey,_,_,arg => arg = some (.data 175 (some 0) [])
  | .fused,m,p,arg => ∃ slice, arg = some (.data 218 (some 1) [slice]) ∧
    FullView m (p.field (.adt 45 none) 2) (some slice)
  | _,_,_,arg => arg = some (.data 218 (some 0) [])

structure CollectorInputs (s : ScheduleSite) (ptr : Addr) (mem : Heap) (args : List Datum) :
    Prop where
  digits : FullView mem (s.digitRef ptr) args[if s.isDirect then 0 else 2]?
  initial : InitialView s mem ptr args[if s.isDirect then 1 else 3]?
  carries : FullView mem (s.carryRef ptr) args[if s.isDirect then 3 else 4]?
  columns : FullView mem s.columnRef args[if s.isDirect then 2 else 5]?

theorem vector_argument (read : derefVec mem xs = some raw)
    (arg : xs[0]? = some (.pointer ptr none)) :
    ∃ rows, ptr.load mem = some (.vector rows) ∧ raw = .pointer ptr (some rows.length) := by
  cases xs with
  | nil => contradiction
  | cons x tail =>
    have head : x = _ := Option.some.inj arg
    subst x
    cases tail with
    | cons => contradiction
    | nil =>
      rw [derefVec,Loop.StdLib.sliceView] at read
      obtain ⟨_,call,rfl⟩ := Option.map_eq_some_iff.mp read
      obtain ⟨v,got,last⟩ := Option.bind_eq_some_iff.mp call
      cases v <;> try contradiction
      cases last
      exact ⟨_,got,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
