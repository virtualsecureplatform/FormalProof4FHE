module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDeclaredLoad

@[expose] public section
/-! A successful v17 execution compares the decoded 32-bit count to the input slice. -/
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

def Declared (s : Surface) (packet : Datum) (n : Nat) :=
  n < 2^32 ∧ ∀ mem : Heap, ∀ idx, mem (.allocation idx) = packet →
    (countField (Parents.rotation s idx)).load mem = some (.bits n)

set_option maxHeartbeats 48000000 in
theorem prefix_declared (boundary : Cells.Boundary lib)
    (std : Loop.Wiring.Prelude.Methods lib radix other) (small : k < 2^64)
    (visit : VisitedFrame lib pick entry fuel depth prefixed.id x mem xs post ans y a ps)
    (input : Parents.Main packet s (enter prefixed.id mem xs)) (field : Declared s packet n)
    (gates : GateSlice k (enter prefixed.id mem xs) 3) : n = k := by
  obtain ⟨_,path⟩ := required_pc (j := 15) (l := 2) boundary visit rfl (by decide +kernel)
  have top := visit.2.1.top
  have cert := (Bool.and_eq_true_iff.mp prePath_ok.1).1
  obtain ⟨m,prior,edge⟩ := step_back (j := 10) path cert top (by decide) rfl
  have walk := prior.walk (pcs := [0,2,5]) prePath_ok.1 top rfl
  have kept := walk.kept (keep := [4]) std.safe rfl
  obtain ⟨idx,cell,ptr⟩ := input.proof
  have ref := (kept.slot_eq (by decide)).trans ptr
  have loaded := field.2 m idx ((kept.allocations idx).trans cell)
  obtain ⟨arg,gate⟩ := gates
  obtain ⟨_,introStep,tail⟩ := walk.uncons
  obtain ⟨_,read,rest⟩ := tail.uncons
  have count := rest.single.retained std.safe
    (prefix_slice_length read std (introStep.retained std.safe gate rfl)) rfl
  have observed := count_signal ⟨count,small⟩ ref
    (by cases s <;> intro _ <;> exact nofun) loaded
  have low := field.1
  have bound : n < 2^64 := by omega
  rw [Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt bound] at observed
  exact edge.compare top rfl bound small observed

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
