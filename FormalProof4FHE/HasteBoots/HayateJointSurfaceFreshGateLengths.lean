module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowWords

@[expose] public section
/-! Read the length of the actual slice received by the prefix verifier. -/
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
theorem prefix_request (arg : mem (.localSlot 3) = .pointer ptr (some k)) :
    Wired prefixed.id 2 mem [.pointer ptr (some k)] [] := by
  let p := Datum.pointer ptr (some k)
  let m := replace mem (.localSlot 3) p
  let mid := (initialSteps 4 prefixed.id 2 m).getD m
  let last := replace (replace mid (.localSlot 12) p) (.localSlot 12) .vacant
  have bound : front prefixed.id 2 m = some ([p],last) := by
    let inv : Invocation := ⟨.slot 11 533,.direct 567 "core::slice::impl::len",
      [.move (.slot 12 23567)]⟩
    change (do
      let x ← (do localSteps [] (← (do
        let (v,w) ← (if k ≤ k then some (p,mid) else none)
        write w (.slot 12 23567) v)))
      let (req,z) ← prepare x inv
      return (req.values,z)) = _
    rw [ite_eq_left (le_refl k)]
    rfl
  have eq : taken prefixed.id 2 m = last := by rw [taken,bound];rfl
  rw [←overwrite arg]
  constructor
  · exact bound.trans (congrArg (fun w => some ([p],w)) eq.symm)
  change Loop.Wiring.Kept [] m (taken prefixed.id 2 m)
  rw [eq]
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem prefix_slice_length (step : Transition lib prefixed.id 2 mem after)
    (std : Loop.Wiring.Prelude.Methods lib radix other) (arg : mem (.localSlot 3) = .pointer ptr (some k)) :
    after (.localSlot 11) = .bits k :=
  (Option.some.inj (step.foreign (d := 11) (fn := 567) std rfl rfl (prefix_request arg))).symm

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
