module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowSwitch

@[expose] public section
/-! Invert the checked caller table while retaining the permitted API variant. -/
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

open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbc (Invocation End BasicBlock Place)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt Nested)
open Loop.Wiring.Prelude (Walk)
open HayateRustVerifiers (role)
variable {cs : List Change} {c : Change} {loans : List Path} {loc : Root}
    {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
    {pc : Option Nat} {ℓ src dst off len idx tag slot fn tmp : Nat} {origin : Heap}
    {pcs more : List Nat} {back : Incoming} {api : Surface} {b : Bool} {v : Entry}
open Parents (readPart)
variable {tx m : Nat} {F : Heap → Prop} {raw₀ : Datum}
open Parents (localPointer atCell Existing)
open WhirProofBytes (Vec Index)
variable {packet : Datum} {path₀ path₁ : Nat → Addr} {matrix : Vec (Vec Index)}
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
variable {radix : Radix} {other : Other} {solo : Bool} {ℓ₀ : Nat}
def rowOuter : List Nat := [13,14,15,16]
def rowInner : List Nat := [21,22]
def rowAlgebra : List Nat := [23,24]

theorem row_outer_arc (onPath : onRoute api i = true) (allow : rowAllowed i j k = true)
    (toWrapper : k ∈ rowOuter) :
    ∃ b, i = role b api.kind ∧ j = lookupBlock b api.kind ∧ k = lookupWrapper b api.kind := by
  simp only [rowOuter,List.mem_cons,List.not_mem_nil,or_false] at toWrapper
  rcases toWrapper with rfl | rfl | rfl | rfl <;>
    simp only [rowAllowed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at allow
  · obtain ⟨rfl,rfl⟩ := allow
    cases api <;> first | contradiction | exact ⟨true,rfl,rfl,rfl⟩
  · rcases allow with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      cases api <;> first | contradiction | exact ⟨true,rfl,rfl,rfl⟩
  all_goals
    obtain ⟨rfl,rfl⟩ := allow
    cases api <;> first | contradiction | exact ⟨false,rfl,rfl,rfl⟩

theorem row_inner_arc (allow : rowAllowed i j k = true) (toInner : k ∈ rowInner) :
    i ∈ rowOuter ∧ ∀ b v, i = lookupWrapper b v →
      j = rowEnd (lookupWrapper b v) ∧ k = innerVerifier v := by
  simp only [rowInner,List.mem_cons,List.not_mem_nil,or_false] at toInner
  rcases toInner with rfl | rfl <;>
    simp only [rowAllowed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at allow <;>
    rcases allow with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> refine ⟨by decide,?_⟩
  all_goals
    intro b v eq
    cases b <;> cases v <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem row_algebra_arc (allow : rowAllowed i j k = true) (toAlgebra : k ∈ rowAlgebra) :
    i ∈ rowInner ∧ ∀ v, i = innerVerifier v →
      j = rowEnd (innerVerifier v) ∧ k = algebraFor v := by
  simp only [rowAlgebra,List.mem_cons,List.not_mem_nil,or_false] at toAlgebra
  rcases toAlgebra with rfl | rfl <;>
    simp only [rowAllowed,Bool.and_eq_true,beq_iff_eq] at allow <;>
    obtain ⟨rfl,rfl⟩ := allow <;> refine ⟨by decide,?_⟩
  all_goals
    intro v eq
    cases v <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem row_child_arc (allow : rowAllowed i j 67 = true) : i ∈ rowAlgebra ∧ j = 88 := by
  simpa [rowAlgebra,rowAllowed] using allow

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
