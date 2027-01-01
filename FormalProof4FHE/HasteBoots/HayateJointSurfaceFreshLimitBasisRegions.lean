module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitUsedSend

@[expose] public section
/-! Track release decomposition configs from the successful extraction through the relevant role call. -/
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
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
open Loop.Wiring.Prelude (Radix Other mainConfig keyConfig okValue decomp readReceiver)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring (Wired)
variable {packet : Datum} {api : Surface} {radix : Radix} {other : Other} {pay : Datum}
    {a : Call α} {x y : S} {ans : Reply}

def rotationBasisPath : List Nat :=
  [56,59,61,63,64,66,69,71,73,74,77,79,81,83,84,85,86,87,88,89,90,92,93,96,98,101,103,
   104,107,109,114,116,119,120,122,123,126,127,130,131,132,133,135,136,139,141,143,146,
   148,151,152,156,159,162,164,166,167,169,170,172,173,174,175,177,178,179,180,181,182,
   183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,200,201,202,204,205,
   206,207,208,209,210,212,213,214,217,219,221,224,225,229,233,237,239,242,247]

def prefixBasisPath : List Nat :=
  [40,43,45,47,48,50,53,55,57,58,61,63,65,67,68,69,71,74,76,78,80,82,85,87,89,90,91,92,
   94,95,96,97,99,100,101,102,103,104,106,108,110,111,112,113,114,115,117,118,120,121,123,
   124,125,127,129,132,136,142,146,149,152,156,158,160,162,164,166,168,172,176,179,181,
   183,186,188,190,191,193,194,196,197,198,199,201,202,203,204,205,206,207,208,209,210,
   211,212,213,214,215,216,217,218,219,220,221,222,224,225,226,228,229,230,231,232,233,
   234,236,237,238,241,243,245,248,249,253,257,261,263,266,271]

def switchBasisPath : List Nat :=
  [59,63,66,69,70,71,73,77,80,82,84,88,91,93,94,95,96,97,98,99,100,101,102,103,104,106,
   107,110,112,114,117,119,122,124,128,129,131,133,135,139,141,144,146,149,151,153,154,
   155,156,157,158,160,161,163,164,167,168,170,172,174,176,179,181,182,184,185,188,189,
   191,192,194,195,196,197,198,199,201,202,203,204,205,206,208,209,210,211,212,213,215,
   216,218,221,222,227,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,
   245,246,247,248,249,251,252,253,255,256,257,258,259,260,261,263,264,265,268,270,272,
   275,276,280,284,288,290,293,298]

set_option maxHeartbeats 210000000 in
set_option maxRecDepth 136000 in
theorem rotation_basis_region :
    tracedInterval 6 54 227 rotationBasisPath = true ∧
    rotationBasisPath.all (fun j => guarded [60] ScheduleSite.fused.columnLoans 6 j) = true := by decide +kernel

set_option maxHeartbeats 210000000 in
set_option maxRecDepth 136000 in
theorem prefix_basis_region :
    tracedInterval 7 38 251 prefixBasisPath = true ∧
    prefixBasisPath.all (fun j => Parents.boxSites.contains j ||
      guarded [40] ScheduleSite.prefixed.columnLoans 7 j) = true := by decide +kernel

set_option maxHeartbeats 210000000 in
set_option maxRecDepth 136000 in
theorem switch_basis_region :
    tracedInterval 20 57 278 switchBasisPath = true ∧
    switchBasisPath.all (guarded [1,55] batchLoans 20) = true := by decide +kernel


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
