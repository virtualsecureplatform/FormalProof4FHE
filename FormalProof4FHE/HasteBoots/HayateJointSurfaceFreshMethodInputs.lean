module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDeclaredGuard

@[expose] public section
/-! Connect each moved argument to the request received by a pure host method. -/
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
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcExit (readBits)
open HayateRustUllbcHeap renaming Address → Addr
open Loop.Wiring.Prelude (Walk)
open Parents (batchPrior walk_kept Foreign)
open Loop.Wiring (Kept Outer)
variable {slot ty yes : Nat}
open Parents (Front atCell Seed)
open HayateRustUllbcRelocate (value push)
variable {packet ident : Datum} {idx : Nat}
open Loop.Wiring (Wired)
open HayateRustUllbcCall (Request)
variable {ptr : Addr} {req : Request}
open Cells (Services Choice)
open Erasure (State Base instrument)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open Loop.Wiring.Prelude (Radix Other)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {svc : Services α T}
    {radix : Radix} {other : Other} {start stop : State α T}
variable {note : Erasure.Annotation α T} {func : PureFn}
open Parents (Locals carries keeps moved_slot)
open Loop.Wiring.Prelude (GateSlice Walk)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
open Loop (overwrite)
variable {keep : List Nat} {rows : List Datum} {wiredInput : Bool}
    {fn d : Nat} {e : Datum}

theorem Provides.arguments (installed : Provides lib i j func)
    (tr : Transition lib i j mem after) (pc : Loop.producer i j = some (d,fn))
    (free : keeps keep i j = true) :
    ∃ middle taken xs, Locals i j mem middle ∧ Loop.Wiring.Kept keep mem taken ∧
      (∀ n slot, carries i j n slot = true → xs[n]? = some (middle (.localSlot slot))) ∧
      func taken xs = some (after (.localSlot d)) := by
  obtain ⟨p,_,_,valid,rfl,rfl,rfl⟩ := tr
  obtain ⟨r,event,_,sent,_,result⟩ := Loop.produced pc valid rfl
  have call := valid.called
  rw [event] at call
  obtain ⟨⟨_,_,exit⟩,inv⟩ := call.visible
  simp only [Parents.keeps,valid.hit,Option.any_some,exit,Bool.and_eq_true] at free
  have saved := (locals_kept valid.localRun free.1).trans
    (prepared_kept inv.prepared free.2.1 free.2.2)
  refine ⟨_,_,r.request.values,⟨_,valid.hit,valid.localRun⟩,saved,?_,?_⟩
  · intro n slot came
    simp only [carries,valid.hit,Option.any_some,exit,Bool.and_eq_true] at came
    obtain ⟨_,_,_,resolved,moved⟩ := HayateRustUllbcCall.prepared inv.prepared
    have direct := came.1
    cases eq : r.inv.func <;> rw [eq] at resolved direct <;> try contradiction
    rw [←(Prod.mk.inj (Option.some.inj resolved)).2] at moved
    exact moved_slot moved came.2
  rw [result]
  exact installed _ _ _ _ _ sent

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
