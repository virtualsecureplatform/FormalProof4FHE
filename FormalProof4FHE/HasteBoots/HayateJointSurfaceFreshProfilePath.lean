module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshNegative

@[expose] public section
/-! Both profile comparisons return false on the path to the required suite check. -/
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
def ProfileTests (lib : Imports S) (i : Nat) (mem : Heap) :=
  ∃ left answer right result, Loop.Wiring.Kept [2,4] mem left ∧
    Transition lib i 19 left answer ∧ answer (.localSlot 19) = .bits 0 ∧
    Loop.Wiring.Kept [2,4,15] left right ∧ Transition lib i 23 right result ∧
    result (.localSlot 22) = .bits 0

set_option maxHeartbeats 90000000 in
theorem profile_path (boundary : Cells.Boundary lib) (safe : Foreign lib)
    (visit : VisitedFrame lib pick entry fuel depth v.outer x mem xs post ans y a ps) :
    ProfileTests lib v.outer (enter v.outer mem xs) := by
  have top := visit.2.1.top
  obtain ⟨last,path⟩ := required_pc (l := 7) (j := 30) boundary visit
    (by cases v <;> rfl) (by cases v <;> decide +kernel)
  have cert : Loop.Wiring.Prelude.certified v.outer batchPrior = true := by
    cases v <;> decide +kernel
  have prior := (Bool.and_eq_true_iff.mp cert).1
  obtain ⟨result,pg26,e26⟩ := step_back (j := 26) path prior top (by decide) rfl
  obtain ⟨right,pg23,e23⟩ := step_back (j := 23) pg26 prior top (by decide) rfl
  obtain ⟨answer,pg21,e21⟩ := step_back (j := 21) pg23 prior top (by decide) rfl
  obtain ⟨left,pg19,e19⟩ := step_back (j := 19) pg21 prior top (by decide) rfl
  have front := pg19.walk (pcs := [0,2,4,6,8,9,12,16]) cert top (by decide +kernel)
  have between : Walk lib v.outer [19,21] left right :=
    .cons e19.transition (.cons e21.transition (.nil _))
  refine ⟨left,answer,right,result,walk_kept front safe ?_,e19.transition,
    e21.negative (ty := 1848) (yes := 22) ?_ (by decide),
    walk_kept between safe ?_,e23.transition,
    e26.negative (ty := 1848) (yes := 29) ?_ (by decide)⟩
  all_goals cases v <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
