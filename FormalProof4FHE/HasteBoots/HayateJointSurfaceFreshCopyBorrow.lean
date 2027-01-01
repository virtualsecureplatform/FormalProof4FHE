module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshParameterLifetime

@[expose] public section
/-! Trace a shared reborrow after copying a reference out of an immutable record. -/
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
def copyBorrow (place : Place) (tmp ty dst ty' : Nat) : List HayateRustUllbc.Step :=
  [.assign (.slot tmp ty) (.use (.copy place) false),
   .assign (.slot dst ty') (.ref .shared (.deref (.slot tmp ty) 0) (.lit .unit 603))]

theorem copied_borrow
    (ops : Locals i j mem after)
    (away : apart i j off 2 src dst = true)
    (code : (source i j).map (fun b => (b.body.drop off).take 2) =
      some (copyBorrow place tmp ty dst ty'))
    (read : ∀ m, Loop.Wiring.Kept [src] mem m →
      HayateRustUllbcHeap.read m place = some (.pointer ptr none)) :
    after (.localSlot dst) = .pointer ptr none := by
  obtain ⟨b,found,steps⟩ := ops
  simp only [apart,found,Option.any_some,Bool.and_eq_true] at away
  rw [found,Option.map_some,Option.some.injEq] at code
  obtain ⟨left,init,rest⟩ := Loop.Wiring.Scratch.splitSteps (n := off) steps
  obtain ⟨right,selected,tail⟩ := Loop.Wiring.Scratch.splitSteps (n := 2) rest
  have loaded := read left (locals_kept init away.1)
  rw [code,copyBorrow] at selected
  let m := replace left (.localSlot tmp) (.pointer ptr none)
  have head : MachineCode.step left (.assign (.slot tmp ty) (.use (.copy place) false)) =
      some m := by
    simp only [MachineCode.step,MachineCode.evaluate,take,operand,loaded,
      Option.bind_eq_bind,Option.bind_some]
    rfl
  have loan : MachineCode.step m
      (.assign (.slot dst ty') (.ref .shared (.deref (.slot tmp ty) 0) (.lit .unit 603))) =
      some (replace m (.localSlot dst) (.pointer ptr none)) := by
    have stored : m (.localSlot tmp) = .pointer ptr none := root_eq ..
    simp only [MachineCode.step,MachineCode.evaluate,HayateRustUllbcRvalue.borrow,
      HayateRustUllbcHeap.address,Addr.load,stored,Option.bind_eq_bind,Option.bind_some]
    rfl
  simp only [localSteps,head,loan,Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at selected
  subst right
  exact ((locals_kept tail away.2).slot_eq (List.mem_singleton_self _)).trans (root_eq ..)

def coefficientField (ty : Nat) : Place :=
  .field (.deref (.slot 1 6544) 2020) (.adt 43 none) 0 ty

theorem read_coefficient (ref : mem (.localSlot 1) = .pointer a₀ none)
    (out : Loop.Wiring.Outer a₀) (read : (coefficients a₀).load mem = some (.pointer ptr none))
    (m : Heap) (held : Loop.Wiring.Kept [1] mem m) :
    HayateRustUllbcHeap.read m (coefficientField ty) = some (.pointer ptr none) := by
  have arg := (held.slot_eq (List.mem_singleton_self 1)).trans ref
  have pos : HayateRustUllbcHeap.address m (coefficientField ty) =
      some (coefficients a₀) := by
    simp only [coefficientField,HayateRustUllbcHeap.address,Addr.load,arg,
      Option.bind_eq_bind,Option.bind_some]
    rfl
  rw [HayateRustUllbcHeap.read,pos,Option.bind_eq_bind,Option.bind_some]
  exact (held.load (a₀ := coefficients a₀) out).trans read

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
