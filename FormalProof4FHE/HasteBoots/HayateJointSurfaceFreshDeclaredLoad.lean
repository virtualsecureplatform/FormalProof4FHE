module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshMeasuredRows

@[expose] public section
/-! Read the num_gates field and evaluate the Rust u32 to usize conversion. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n k l dst fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S} {s : Surface}
    {x y : S} {mem post first after : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {v : Entry}
open Parents (Before)
open Loop (Incoming uniqueFrom)
open Loop.Wiring.Prelude (Transition)
variable {back : Incoming}
open Loop.Wiring.Prelude (Walk rotPrior rotPath_ok prePrior prePath_ok Methods Radix Other)
open Loop (outgoing Word signal same_value unequal)
open Parents (VectorAt finalRows)
open Loop.Wiring (Wired)
open HayateRustUllbcHeap renaming Address → Addr
variable {radix : Radix} {other : Other} {zone : Nat → Bool} {prev : Nat}
    {ty d slot : Nat} {ptr : Addr} {keep : List Nat}
open Loop.Wiring.Prelude (early primitive GateSlice)
open HayateRustUllbcEval (vectorLen)
open Loop.Wiring (taken)
variable {rows : List Datum} {before : Heap} {decl : Nat}
open HayateRustUllbc (Invocation)
open HayateRustUllbcStore (replace write)
open HayateRustUllbcCall (prepare)
open Loop.Wiring.Prelude (initialSteps)
open Loop (overwrite)
open Loop.Wiring (front)
variable {pcs : List Nat} {packet : Datum}
open HayateRustUllbcMove (take)
open HayateRustUllbc (Step Place)
open HayateRustUllbcRelocate (value push)
open HayateRustVerifiers (role)

def countField (ptr : Addr) := ptr.field (.adt 46 none) 1

def countPlace : Place :=
  .field (.deref (.slot 4 23566) 2582) (.adt 46 none) 1 3061

def warmCount (mem : Heap) :=
  replace (replace (replace (replace mem (.localSlot 14) .vacant)
    (.localSlot 15) .vacant) (.localSlot 16) .vacant) (.localSlot 17) .vacant

def countTail : List Step :=
  [.assign (.slot 16 533) (.cast (.scalar .u32 .usize) (.move (.slot 17 3061))),
   .dead 17,.live 18,.assign (.slot 18 533) (.use (.copy (.slot 11 533)) true),
   .assign (.slot 15 1848) (.binary .ne (.move (.slot 16 533)) (.move (.slot 18 533)))]

theorem read_count (ref : mem (.localSlot 4) = .pointer ptr none)
    (loaded : (countField ptr).load mem = some (.bits n)) :
    MachineCode.step mem (.assign (.slot 17 3061) (.use (.copy countPlace) true)) =
      some (replace mem (.localSlot 17) (.bits n)) := by
  have read : HayateRustUllbcHeap.read mem countPlace = some (.bits n) := by
    have pos : HayateRustUllbcHeap.address mem countPlace = some (countField ptr) := by
      simp only [countPlace,HayateRustUllbcHeap.address,Addr.load,ref,
        Option.bind_eq_bind,Option.bind_some]
      rfl
    rw [HayateRustUllbcHeap.read,pos,Option.bind_eq_bind,Option.bind_some]
    exact loaded
  simp only [MachineCode.step,MachineCode.evaluate,take,HayateRustUllbcHeap.operand,read,
    Option.bind_eq_bind,Option.bind_some]
  rfl

theorem count_signal (gate : Loop.Word mem 11 k)
    (ref : mem (.localSlot 4) = .pointer ptr none) (out : Loop.Wiring.Outer ptr)
    (loaded : (countField ptr).load mem = some (.bits n)) :
    signal prefixed.id 10 15 mem = some (unequal (n % 2^32 % 2^64) k) := by
  have saved : Loop.Wiring.Kept [4,11] mem (warmCount mem) :=
    ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  have step := read_count ((saved.slot_eq (by decide)).trans ref)
    ((saved.load (a₀ := countField ptr) out).trans loaded)
  change (do
    let final ← (do
      let m ← MachineCode.step (warmCount mem) (.assign (.slot 17 3061)
        (.use (.copy countPlace) true))
      localSteps countTail m)
    return observe final 15) = _
  rw [step,←gate.store]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
