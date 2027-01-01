module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRotationCounts

@[expose] public section
/-! Certify every path from extraction of the rotation dimensions to the layout query. -/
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
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcStore (replace root_eq)
variable {src dst tmp off ty ty' : Nat} {place : Place}
open Loop.Wiring.Prelude (Radix GateSlice)
open Loop (indexAt countWith)
open Parents (Main rotation switching Front)
variable {solo : Bool} {packet : Datum} {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Prelude (mainConfig rotationConfig rotPath prePath rotPrior prePrior
  rotPath_ok prePath_ok rotEntryPCs preEntryPCs rotCfgPCs preCfgPCs rotEntry_ok preEntry_ok
  rotCfg_ok preCfg_ok)
def rotationStart : Entry → Nat
  | .direct16 => 50
  | .batch => 77
  | .general17 => 87

def rotationSpan : Entry → List Nat
  | .direct16 =>
    [52,55,57,59,60,63,65,67,70,72,75,76,78,80,81,82,84,88,
     93,97,99,102,106,108,110,112,115,118,119,120,121,123,127,131,134,137,
     138,139,141,143,145,147,148,149,151,154,157,160,164,168,170,171,172,173,
     175,179,182,185,187,191,194,196,198,200,202,203,204,206,209,212,214,216,
     217,218,219,221,225,228,231,233,234,235,237,240,241,244,245,248,249,250,
     252,254]
  | .batch =>
    [79,81,83,84,85,86,87,88,89,90,92,93,96,98,101,103,104,107,
     109,114,116,119,120,122,123,126,127,130,131,132,133,135,136,139,141,143,
     146,148,151,152,156,159,162,164,166,167,169,170,172,173,174,175,177,178,
     179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,
     197,198,200,201,202,204,205,206,207,208,209,210,212,213,214,217,219,221,
     224,225,227,229,231,233,235,237,238,239,240,242,244,247,251,255,258,260,
     262,265,267,269,271,272,274,278,281,284,286,290,294,299,304,307,309,310,
     311,312,314,318,321,323,325,327,328,329,330]
  | .general17 =>
    [89,90,91,92,94,95,96,97,99,100,101,102,103,104,106,108,110,111,
     112,113,114,115,117,118,120,121,123,124,125,127,129,132,136,142,146,149,
     152,156,158,160,162,164,166,168,172,176,179,181,183,186,188,190,191,193,
     194,196,197,198,199,201,202,203,204,205,206,207,208,209,210,211,212,213,
     214,215,216,217,218,219,220,221,222,224,225,226,228,229,230,231,232,233,
     234,236,237,238,241,243,245,248,249,251,253,255,257,259,261,262,263,264,
     266,268,271,275,279,282,284,285,286,288,292,295,298,300,302,306,310,314,
     316,317,318,320,323,326,329,332,334,335,337,341,344,347,348,349,350,352,
     353,356,357,360,361,364,365,369,371,375,377,382,384,390,391,395,396,398,
     399,400,401,402,403,405,407,410,414,417,420,423,427,428,431,432,435,436,
     437,438,439,440,441,443,444,448,450,454,456,462,463,468,469,475,476,483,
     485,492,493,498,499,507,516]

def rotationClear (v : Entry) (pc : Nat) :=
  let keep := watchRotation v
  let ordinary := guarded keep (collectorSite true v).columnLoans (role true v) pc
  match v with
  | .batch => Parents.outside keep 6 pc && ordinary
  | .general17 => Parents.boxSites.contains pc || (Parents.outside keep 7 pc && ordinary)
  | .direct16 => ordinary

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 110000 in
theorem rotation_intervals (v : Entry) :
    tracedInterval (role true v) (rotationStart v) (rotationPath v).query (rotationSpan v) = true ∧
    inInterval (rotationSpan v) (rotationPath v).query 0 = false := by cases v <;> decide +kernel

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 110000 in
theorem rotation_clear (v : Entry) :
    (rotationSpan v).all (rotationClear v) = true := by cases v <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
