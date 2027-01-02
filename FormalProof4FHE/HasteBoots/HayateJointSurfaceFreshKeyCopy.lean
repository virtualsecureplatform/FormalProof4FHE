module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStageReceipt

@[expose] public section
/-! Track the word copies that materialize the ring, LWE, digit and gate arguments. -/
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
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {src dst ty off : Nat} {place : Place}
theorem copied_word {dstTy : Nat}
    (ops : Locals i j mem after)
    (away : apart i j off 1 src dst = true)
    (code : (source i j).map (fun b => (b.body.drop off).take 1) =
      some [.assign (.slot dst dstTy) (.use (.copy place) true)])
    (read : ∀ m, Loop.Wiring.Kept [src] mem m → HayateRustUllbcHeap.read m place = some (.bits n)) :
    after (.localSlot dst) = .bits n := by
  obtain ⟨b,found,steps⟩ := ops
  simp only [apart,found,Option.any_some,Bool.and_eq_true] at away
  rw [found,Option.map_some,Option.some.injEq] at code
  obtain ⟨left,init,rest⟩ := Loop.Wiring.Scratch.splitSteps (n := off) steps
  obtain ⟨right,selected,tail⟩ := Loop.Wiring.Scratch.splitSteps (n := 1) rest
  have loaded := read left (locals_kept init away.1)
  rw [code] at selected
  have head : MachineCode.step left (.assign (.slot dst dstTy) (.use (.copy place) true)) =
      some (HayateRustUllbcStore.replace left (.localSlot dst) (.bits n)) := by
    simp only [MachineCode.step,MachineCode.evaluate,take,operand,loaded,
      Option.bind_eq_bind,Option.bind_some]
    rfl
  simp only [localSteps,head,Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at selected
  subst right
  exact ((locals_kept tail away.2).slot_eq (List.mem_singleton_self _)).trans
    (HayateRustUllbcStore.root_eq ..)

theorem copied_slot
    (ops : Locals i j mem after) (val : mem (.localSlot src) = .bits n)
    (away : apart i j off 1 src dst = true)
    (code : (source i j).map (fun b => (b.body.drop off).take 1) =
      some [.assign (.slot dst 533) (.use (.copy (.slot src 533)) true)]) :
    after (.localSlot dst) = .bits n := by
  apply copied_word ops away code
  intro m held
  change (m (.localSlot src)).present = _
  rw [held.slot_eq (List.mem_singleton_self _),val]
  rfl

def keyField (src ty k : Nat) := Place.field (.deref (.slot src ty) 14213) (.adt 243 none) k 533

theorem copied_size
    (ops : Locals i j mem after)
    (ref : mem (.localSlot src) = .pointer ptr none) (out : Loop.Wiring.Outer ptr)
    (loaded : ptr.load mem = some keyConfig)
    (size : k = 0 ∧ n = 1024 ∨ k = 1 ∧ n = 728)
    (away : apart i j off 1 src dst = true)
    (code : (source i j).map (fun b => (b.body.drop off).take 1) =
      some [.assign (.slot dst 533) (.use (.copy (keyField src ty k)) true)]) :
    after (.localSlot dst) = .bits n := by
  apply copied_word ops away code
  intro m held
  have arg := (held.slot_eq (List.mem_singleton_self src)).trans ref
  have pos : HayateRustUllbcHeap.address m (keyField src ty k) =
      some (ptr.field (.adt 243 none) k) := by
    simp only [keyField,HayateRustUllbcHeap.address,Addr.load,arg,
      Option.bind_eq_bind,Option.bind_some]
    rfl
  have live := (held.load (a₀ := ptr) out).trans loaded
  rw [HayateRustUllbcHeap.read,pos,Option.bind_eq_bind,Option.bind_some,Addr.load,live]
  rcases size with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
