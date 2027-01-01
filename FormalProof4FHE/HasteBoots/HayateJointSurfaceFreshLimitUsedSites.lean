module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitVectorTransfer

@[expose] public section
/-! Check the full normal predecessor graph leading to unique_used_sources. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace away root_eq)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 44000
namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps Sends Nested Before)
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (Walk Transition)
variable {α S : Type} {i j k n d r size tx ℓ : Nat}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {origin mem post after taken middle : Heap} {xs rows slots : List Datum}
    {a₀ : Addr} {cell : Datum}
variable {src dst fn u v h t off : Nat}
open Parents (apart reborrow)
open HayateRustUllbcEffects (follow base)
open Parents (mutableAt)
variable {keep pcs : List Nat} {b : Bool} {back : Incoming} {F : Heap → Prop}

def usedSites : List Nat :=
  [0,2,4,6,7,11,13,15,18,22,24,26,27,28,29,30,31,32,33,35,36,39,40,44,45,48,49,50,52,53,
   56,57,58,60,61,62,64,65,66,69,71,73,75,76,78,80,81,82,84,85,86,88,90,92,94,95,96,97,98,
   100,104,107,109,110,113,114,116,117,120,121,123,124,126,127,130,131,135,136,139,141,143,
   146,147,150,153,155,156,157,158,159,160,161,162,164,165,167,168,170,171,173,174,176,177,
   180,182,186,190,192,195,197,198,199,200,201,202,203,204,206,207,211,213,217,219,220,221,
   223,225]

def usedReads := [86,90,92,100,110,139,225,227]
def usedLoans := [29,88,94,104,114,143,223]
def usedKeep := [1,3,6]

def usedBack : Incoming
  | 88 => some 86
  | 92 => some 90
  | 94 => some 92
  | 104 => some 100
  | 114 => some 110
  | 143 => some 139
  | 227 => some 225
  | 228 => some 227
  | _ => none

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 96000 in
theorem used_sites :
    Parents.backwards 24 usedSites.contains = true ∧
    usedSites.all (guarded usedKeep usedLoans 24) = true ∧ uniqueFrom 24 usedBack = true := by
  decide +kernel

structure UsedMethods (lib : Imports S) : Prop where
  clean : lib.cleanup = Parents.discard
  guard : ∀ j ∈ usedSites, RowImport lib 24 j 6 usedKeep
  read : ∀ j ∈ usedReads, ReadOnlyAt lib 24 j derefVec


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
