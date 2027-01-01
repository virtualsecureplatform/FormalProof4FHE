module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSetupProfile

@[expose] public section
/-! Evaluate the two borrows passed to PartialEq and protect the computed identifier. -/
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
def versionDecl : Entry → Nat
  | .direct16 => 6
  | .batch => 12
  | .general17 => 13

def compared (arg : Addr) : List Datum :=
  [.pointer (.root (.localSlot 15)) none,.pointer arg none]

theorem borrowed_setup (v : Entry) (key : mem (.localSlot 2) = .pointer ptr none) :
    Wired v.outer 19 mem (compared (profileField 2 ptr)) [15] := by
  rw [←Loop.overwrite key]
  cases v <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem borrowed_proof (v : Entry) (proof : mem (.localSlot 4) = .pointer ptr none) :
    Wired v.outer 23 mem (compared (profileField (versionDecl v) ptr)) [15] := by
  rw [←Loop.overwrite proof]
  cases v <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

def ProfileStored (s : Surface) (packet ident : Datum) :=
  ∀ mem : Heap, ∀ idx, mem (.allocation idx) = packet →
    (profileField (versionDecl s.kind) (Parents.versioned s idx)).load mem = some ident

theorem version_external (s : Surface) (idx : Nat) :
    Loop.Wiring.Outer (profileField (versionDecl s.kind) (Parents.versioned s idx)) := by
  cases s <;> intro d <;> exact nofun

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
