module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectorPacket

@[expose] public section
/-! Track the two public commitment vectors at the addresses borrowed from the setup. -/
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
def mainBank (p : Addr) := p.field (.adt 21 none) 1

def bankField (rot : Bool) (p : Addr) :=
  if rot then p.field (.adt 67 none) 0 else p.field (.adt 68 none) 2

def Stored (mem : Heap) (p : Addr) (ds : List Digest) :=
  p.load mem = some (.vector (ds.map rootWord))

theorem Stored.enter (load : Stored mem ptr ds) (out : Loop.Wiring.Outer ptr)
    (copy : ambient i mem after) : Stored after (migrate push ptr) ds := by
  have moved := copy.load out load
  simp only [value,map_eq,List.map_map,Function.comp_def,root_fixed] at moved
  exact moved

structure Bank (mem : Heap) (p : Addr) (bank : Bool → List Digest) : Prop where
  out : Loop.Wiring.Outer p
  main : Stored mem (bankField true (mainBank p)) (bank true)
  switching : Stored mem (bankField false (switchAddress p)) (bank false)

theorem Bank.enter (data : Bank mem ptr bank) (copy : ambient i mem after) :
    Bank after (migrate push ptr) bank :=
  ⟨outer_push _,data.main.enter data.out copy,data.switching.enter data.out copy⟩

theorem Bank.preserved (data : Bank mem ptr bank) (h : Existing mem after) :
    Bank after ptr bank :=
  ⟨data.out,h.load data.out data.main,h.load data.out data.switching⟩

theorem Bank.kept (data : Bank mem ptr bank) (h : Loop.Wiring.Kept keep mem after) :
    Bank after ptr bank := by
  refine ⟨data.out,?_,?_⟩
  · unfold Stored
    rw [h.load (a₀ := bankField true (mainBank ptr)) data.out]
    exact data.main
  unfold Stored
  rw [h.load (a₀ := bankField false (switchAddress ptr)) data.out]
  exact data.switching

def HoldsBank (front : Bool) (mem : Heap) (bank : Bool → List Digest) :=
  ∃ a, mem (.localSlot 2) = .pointer a none ∧ Bank mem (if front then mainAddress a else a) bank

theorem HoldsBank.kept (data : HoldsBank front mem bank) (h : Existing mem after) :
    HoldsBank front after bank := by
  obtain ⟨a,ref,key⟩ := data
  exact ⟨a,h.setup.trans ref,key.preserved h⟩

theorem passed_bank (data : Bank mem (if front then mainAddress a₀ else a₀) bank)
    (sent : Pass i mem after a₀ a₁) : HoldsBank front after bank := by
  refine ⟨_,sent.setup,?_⟩
  cases front <;> exact data.enter sent.storage

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
