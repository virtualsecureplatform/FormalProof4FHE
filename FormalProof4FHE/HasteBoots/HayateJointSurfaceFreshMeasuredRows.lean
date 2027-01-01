module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowEquality

@[expose] public section
/-! Recover the lengths of both final-accumulator vectors from successful execution. -/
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

set_option maxHeartbeats 70000000 in
theorem fused_rows (boundary : Cells.Boundary lib)
    (std : Loop.Wiring.Prelude.Methods lib radix other) (small : k < 2^64)
    (visit : VisitedFrame lib pick entry fuel depth fused.id x mem xs post ans y a ps)
    (vec : VectorAt 45 n (enter fused.id mem xs))
    (gates : GateSlice k (enter fused.id mem xs) 3) : n = k := by
  have top := visit.2.1.top
  obtain ⟨_,prior⟩ := fused_row_path boundary visit
  have cert := (Bool.and_eq_true_iff.mp rotPath_ok.1).1
  obtain ⟨mid,path,edge⟩ := step_back (j := 22) prior cert top (by decide) rfl
  obtain ⟨earlier,front,call⟩ := step_back (j := 21) path cert top (by decide) rfl
  have walk := front.walk (pcs := [0,2,5,10,14,17,19])
    rotPath_ok.1 top (by decide +kernel)
  refine checked_rows (d := 24) (dest := 23) std top vec gates small walk call.transition edge
    (by decide +kernel) rfl (by decide +kernel) ?_ rfl rfl ?_ rfl fused_test
  · intro _ _ _ step ptr
    exact step.rotLength std ptr
  intro ptr live
  rw [←overwrite live]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

set_option maxHeartbeats 70000000 in
theorem prefix_rows (boundary : Cells.Boundary lib)
    (std : Loop.Wiring.Prelude.Methods lib radix other) (small : k < 2^64)
    (visit : VisitedFrame lib pick entry fuel depth prefixed.id x mem xs post ans y a ps)
    (vec : VectorAt 46 n (enter prefixed.id mem xs))
    (gates : GateSlice k (enter prefixed.id mem xs) 3) : n = k := by
  have top := visit.2.1.top
  obtain ⟨_,prior⟩ := prefix_row_path boundary visit
  have cert := (Bool.and_eq_true_iff.mp prePath_ok.1).1
  obtain ⟨mid,path,edge⟩ := step_back (j := 82) prior cert top (by decide) rfl
  obtain ⟨earlier,front,call⟩ := step_back (j := 80) path cert top (by decide) rfl
  have walk := front.walk (pcs := [0,2,5,10,15,17,19,20,23,26,28,29,31,34,36,37,38,40,43,45,47,
      48,50,53,55,57,58,61,63,65,67,68,69,71,74,76,78])
    prePath_ok.1 top (by decide +kernel)
  refine checked_rows (d := 88) (dest := 87) std top vec gates small walk call.transition edge
    (by decide +kernel) rfl (by decide +kernel) ?_ rfl rfl ?_ rfl prefix_test
  · intro _ _ _ step ptr
    exact prefix_slice_length step std ptr
  intro ptr live
  rw [←overwrite live]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
