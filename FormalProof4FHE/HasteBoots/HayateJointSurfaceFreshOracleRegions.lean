module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOracleVector

@[expose] public section
/-! Check every control-flow edge and write site between extraction and the first collector borrow. -/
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
open Parents (mainAddress switchAddress atCell Pass)
open NativeRootMessage (Digest)
variable {bank : Bool → List Digest} {ds : List Digest} {front : Bool}
open Parents (localPointer transfer Slicing)
variable {pre : Bool} {m₀ : Heap}
variable {pcs : List Nat} {id : Nat}
open HayateRustUllbcRelocate (pop pop_push addr_inverse value_inverse)
variable {param : Addr} {out : Datum} {r₀ : RosterMethods}
open HayateRustUllbc (Invocation)
open HayateRustUllbcCall (resolve)
open HayateRustUllbcExit (leave)
open HayateRustUllbcEval (tagOrBits)
variable {inv : Invocation} {child : Child S} {current written : Heap}
    {input : Datum} {op : ResultOp} {fromTag toTag : Nat}
def ScheduleSite.columnRegion : ScheduleSite → List Nat
  | .direct =>
    [123,127,131,134,137,138,139,141,143,145,147,148,149,151,154,157,160,164,168,170,
     171,172,173,175,179,182,185,187,191,194,196,198,200,202,203,204,206,209,212,214,
     216,217,218,219,221,225,228,231,233,234,235,237,240,241,244,248,250]
  | .fused =>
    [136,141,146,151,156,159,162,164,166,167,169,170,172,173,174,175,177,178,179,180,
     181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,200,201,
     202,204,205,206,207,208,209,210,212,213,214,217,219,221,224,225,227,229,231,233,
     235,237,238,239,240,242,244,247,251,255,258,260,262,265,267,269,271,272,274,278,
     281,284,286,290,294,299,304,307,309,310,311,312]
  | .prefixed =>
    [168,172,176,179,181,183,186,188,190,191,193,194,196,197,198,199,201,202,203,204,
     205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,224,225,
     226,228,229,230,231,232,233,234,236,237,238,241,243,245,248,249,251,253,255,257,
     259,261,262,263,264,266,268,271,275,279,282,284,285,286,288,292,295,298,300,302,
     306,310,314,316,317,318,320,323,326,329,332,334,335,337,341,344,347,348,349,350,
     352,353,356,357,360,361,364,365,369,371,375,377,382,384,390,391,395,396,398,399,
     400,401,402,403,405,407,414,420,427,431,435,437,439,440,443,444,448,450,454,456,
     462,463,468,469,475,476,483,485,492,493,498,499,507,516]
  | .singleKey =>
    [130,134,138,141,144,145,146,148,150,151,153,155,156,157,158,160,163,166,169,172,
     175,177,178,179,180,182,186,189,192,195,198,199,200,202,206,210,215,218,220,221,
     222,224,228,231,233,236,240,244,247,249,252,255,259,262,265,268,269,272,276,278]
  | .batchKey =>
    [73,77,80,82,84,88,91,93,94,95,96,97,98,99,100,101,102,103,104,106,
     107,110,112,114,117,119,122,124,128,129,131,133,135,139,141,144,146,149,151,153,
     154,155,156,157,158,160,161,163,164,167,168,170,172,174,176,179,181,182,184,185,
     188,189,191,192,194,195,196,197,198,199,201,202,203,204,205,206,208,209,210,211,
     212,213,215,216,218,221,222,227,229,230,231,232,233,234,235,236,237,238,239,240,
     241,242,243,244,245,246,247,248,249,251,252,253,255,256,257,258,259,260,261,263,
     264,265,268,270,272,275,276,278,280,282,284,286,288,289,290,291,293,295,298,302,
     307,311,313,315,318,322,326,331,335,339,343,347,350,352,353,354]

def ScheduleSite.columnLoans : ScheduleSite → List Nat
  | .direct => directLoans
  | .fused => [136,200,227,267]
  | .prefixed => [168,224,251,279,288]
  | .singleKey => singleLoans
  | .batchKey => batchLoans

def ScheduleSite.columnClear (s : ScheduleSite) (pc : Nat) :=
  let guardedSlot := [s.columnsSlot]
  let ordinary := guarded guardedSlot s.columnLoans s.path.method pc
  match s with
  | .fused => Parents.outside guardedSlot 6 pc && ordinary
  | .prefixed => Parents.boxSites.contains pc ||
      (Parents.outside guardedSlot 7 pc && ordinary)
  | .singleKey => keyRegion true pc && ordinary
  | .batchKey => keyRegion false pc && ordinary
  | .direct => ordinary

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 125000 in
theorem column_intervals (s : ScheduleSite) :
    tracedInterval s.path.method s.oracleExtract s.startPC s.columnRegion = true ∧
    inInterval s.columnRegion s.startPC 0 = false := by cases s <;> decide +kernel

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 125000 in
theorem column_clear (s : ScheduleSite) :
    s.columnRegion.all s.columnClear = true := by cases s <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
