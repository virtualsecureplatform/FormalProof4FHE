module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGeometryRead

@[expose] public section
/-! Recognize the physical digest record before or after caller-frame relocation. -/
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
theorem root_fixed (ren : Root → Root) (d : Digest) :
    value ren (rootWord d) = rootWord d := by
  change value ren (.data 70 none [.data 3 none [.array
    (((List.ofFn d).map Fin.val).map Datum.bits)]]) = _
  have bytes (bs : List Nat) : value ren (.array (bs.map Datum.bits)) = .array (bs.map Datum.bits) := by
    simp only [value,map_eq,List.map_map]
    rfl
  rw [value,map_eq,List.map_cons,value,map_eq,List.map_cons,bytes]
  rfl

theorem root_unmoved (d : Digest) :
    value push raw = rootWord d ↔ raw = rootWord d := by
  constructor
  · intro eq
    rw [←value_inverse push pop pop_push raw,eq,root_fixed]
  rintro rfl
  exact root_fixed _ _

theorem roots_unmoved (xs : List Datum) (ds : List Digest) :
    liftedSlice xs = ds.map rootWord ↔ xs = ds.map rootWord := by
  have fixed (f : Root → Root) :
      (ds.map rootWord).map (value f) = ds.map rootWord := by
    simp only [List.map_map,Function.comp_def,root_fixed]
  constructor
  · intro hit
    have same := congrArg (List.map (value pop)) hit
    rw [fixed,liftedSlice,List.map_map] at same
    exact (HayateRustUllbcRelocate.same_list (value pop ∘ value push) xs
      (fun z _ => value_inverse push pop pop_push z)).symm.trans same
  rintro rfl
  exact fixed _

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
