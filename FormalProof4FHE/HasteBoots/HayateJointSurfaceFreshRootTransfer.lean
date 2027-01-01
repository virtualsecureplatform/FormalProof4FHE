module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRootLoads

@[expose] public section
/-! Transport collected commitments through retained outer storage and nested frame entries. -/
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
open NativeRootMessage (Digest)
open HayateRustUllbcRelocate (value_inverse pop pop_push)
open HayateRustUllbcHeap (Root)
variable {ds : List Digest} {os : List Addr} {d₀ : Digest} {ren : Root → Root}
theorem LoadsRoots.retained (read : LoadsRoots mem os ds)
    (saved : Loop.Wiring.Kept keep mem after) (outside : ∀ p ∈ os, Loop.Wiring.Outer p) :
    LoadsRoots after os ds := by
  induction read with
  | nil => exact .nil
  | cons first _ ih =>
    exact .cons ((saved.load (outside _ List.mem_cons_self)).trans first)
      (ih (fun p h => outside p (List.mem_cons_of_mem _ h)))

theorem LoadsRoots.append {qs : List Addr} {es : List Digest}
    (a : LoadsRoots mem os ds) (b : LoadsRoots mem qs es) :
    LoadsRoots mem (os ++ qs) (ds ++ es) := by
  induction a with
  | nil => exact b
  | cons head _ ih => exact .cons head ih

theorem LoadsRoots.singleton (one : ptr.load mem = some (rootWord d₀)) :
    LoadsRoots mem [ptr] [d₀] := .cons one .nil

theorem LoadsRoots.entered (read : LoadsRoots mem os ds) (h : Mirror mem after) :
    LoadsRoots after (os.map (migrate push)) ds := by
  induction read with
  | nil => exact .nil
  | cons first _ ih =>
    rw [List.map_cons]
    refine .cons ?_ ih
    rw [h.load,first,Option.map_some,root_fixed]

/-- All addresses originating one frame up are outside the current stack. -/
theorem roots_outer (os : List Addr) : ∀ p ∈ os.map (migrate push), Loop.Wiring.Outer p := by
  intro p h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact Parents.outer_push a

theorem LoadsRoots.check (source : LoadsRoots mem os ds)
    (saved : Loop.Wiring.Kept keep mem after) (outside : ∀ p ∈ os, Loop.Wiring.Outer p)
    (read : ((os.map rootPointer).mapM (borrowOne after)).map liftedSlice = some xs) :
    xs = ds.map rootWord :=
  (loads_iff read).mpr (source.retained saved outside)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
