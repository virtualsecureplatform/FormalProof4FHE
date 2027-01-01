module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRootStorage

@[expose] public section
/-! Express the opening root check as an ordered list of physical commitment loads. -/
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
def LoadsRoots (mem : Heap) (os : List Addr) (ds : List Digest) :=
  List.Forall₂ (fun p d => p.load mem = some (rootWord d)) os ds

def rootPointer (p : Addr) := Datum.pointer p none

theorem loads_forward (hit : LoadsRoots mem os ds) :
    (os.map rootPointer).mapM (borrowOne mem) = some (ds.map rootWord) := by
  induction hit with
  | nil => rfl
  | cons head _ ih =>
    rw [List.map_cons,List.mapM_cons,rootPointer,borrowOne,head,
      Option.bind_eq_bind,Option.bind_some,ih]
    rfl

theorem loads_backward
    (read : (os.map rootPointer).mapM (borrowOne mem) = some (ds.map rootWord)) :
    LoadsRoots mem os ds := by
  induction os generalizing ds with
  | nil =>
    cases ds
    · exact .nil
    cases read
  | cons p ps ih =>
    rw [List.map_cons,List.mapM_cons,rootPointer,borrowOne] at read
    obtain ⟨x,head,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨xs,tail,same⟩ := Option.bind_eq_some_iff.mp rest
    cases ds with
    | nil => cases same
    | cons d ds =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj (Option.some.inj same)
      exact .cons head (ih tail)

theorem loads_iff (read : ((os.map rootPointer).mapM (borrowOne mem)).map liftedSlice = some xs) :
    xs = ds.map rootWord ↔ LoadsRoots mem os ds := by
  obtain ⟨raw,got,rfl⟩ := Option.map_eq_some_iff.mp read
  rw [roots_unmoved]
  constructor
  · rintro rfl
    exact loads_backward got
  exact fun hit => Option.some.inj (got.symm.trans (loads_forward hit))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
