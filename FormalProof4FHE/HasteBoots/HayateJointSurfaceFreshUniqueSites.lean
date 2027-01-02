module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryRole

@[expose] public section
/-! Control-flow certificates isolate the unique call sites on the two paths from API to role verifier. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 62000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
open Loop.Wiring.Prelude (ReadOnly)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pp : Addr} {q : Datum}
open Loop (Incoming uniqueFrom)
variable {ps : List (Passage S)} {p p' e : Passage S} {back : Incoming} {ev : Receipt}
    {a : Call α} {id tag : Nat}
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)
open Loop.Wiring.Scratch (splitSteps locals_kept)
variable {ids : Fin 4 → Digest} {lo len cell : Nat} {m : Heap} {arg body : Datum}
open HayateRustUllbcEffects (base)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (away root_eq)
open Parents (Prepared)
variable {pin total : Nat} {table₀ : Addr} {fields₀ : HeaderData}
    {dims : Dimensions} {test₀ : DigitTest} {mid₀ : Heap}
open HayateRustMir (Tick SiteRef)
open HayateRustVerifiers (role)
variable {ref : SiteRef} {x₁ y₁ : S} {qs : List (Passage S)} {ys : List Datum}
    {ans₁ : Reply} {a₁ : Call α} {fuel₁ depth₁ : Nat} {post₁ : Heap} {bb : Bool}
def roleChain := [0,1,2,3,4,5,6,7,17,18,19,20]

def roleParent (s : Surface) : Nat → Option (Nat × Nat)
  | 3 => if s = .wired17 then some (2,14) else none
  | 4 => some (3,12)
  | 5 => some (0,51)
  | 6 => some (1,51)
  | 7 => some (4,51)
  | 17 => some (5,290)
  | 18 => if s = .batch16 then some (6,396) else some (7,545)
  | 19 => some (17,0)
  | 20 => some (18,0)
  | _ => none

theorem role_root (s : Surface) : roleParent s s.id = none := by cases s <;> rfl

def roleBefore : Nat → List Nat
  | 2 => [0,2,4,6,7,10]
  | 3 => [0,2,4,5,8]
  | 0 | 1 | 4 => [0,2,4,6,8,9,12,16,19,21,23,26,30,33,35,37,39,40,41,42,44,48]
  | 5 => [0,2,5,9,12,15,18,20,21,23,26,28,29,30,31,33,36,38,39,40,42,45,47,49,50,52,55,57,59,60,
      63,65,67,70,72,75,76,78,80,81,82,84,88,93,97,99,102,106,108,110,112,115,118,119,120,
      121,123,127,131,134,137,138,139,141,143,145,147,148,149,151,154,157,160,164,168,170,
      171,172,173,175,179,182,185,187,191,194,196,198,200,202,203,204,206,209,212,214,216,
      217,218,219,221,225,228,231,233,234,235,237,240,241,244,245,248,249,250,252,254,256,
      258,260,261,262,263,265,266,270,271,274,275,276,277,278,279,281,282,285,286,288,292,
      297,300,303,306,309,313,317,320,322]
  | 6 => [0,2,5,10,14,17,19,21,22,24,25,27,28,30,31,33,34,35,36,39,42,44,45,47,50,52,53,54,56,
      59,61,63,64,66,69,71,73,74,77,79,81,83,84,85,86,87,88,89,90,92,93,96,98,101,103,104,
      107,109,114,116,119,120,122,123,126,127,130,131,132,133,135,136,139,141,143,146,148,
      151,152,156,159,162,164,166,167,169,170,172,173,174,175,177,178,179,180,181,182,183,
      184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,200,201,202,204,205,206,
      207,208,209,210,212,213,214,217,219,221,224,225,227,229,231,233,235,237,238,239,240,
      242,244,247,251,255,258,260,262,265,267,269,271,272,274,278,281,284,286,290,294,299,
      304,307,309,310,311,312,314,318,321,323,325,327,328,329,330,332,336,339,340,342,343,
      345,346,350,351,354,355,356,357,358,359,360,362,363,364,367,368,369,371,372,373,375,
      376,377,378,379,381,382,383,385,386,387,389,390,391,393,394,397,401,404,407,410,414,
      419,422,424]
  | 7 => [0,2,5,10,15,17,19,20,23,26,28,29,31,34,36,37,38,40,43,45,47,48,50,53,55,57,58,61,63,
      65,67,68,69,71,74,76,78,80,82,85,87,89,90,91,92,94,95,96,97,99,100,101,102,103,104,
      106,108,110,111,112,113,114,115,117,118,120,121,123,124,125,127,129,132,136,142,146,
      149,152,156,158,160,162,164,166,168,172,176,179,181,183,186,188,190,191,193,194,196,
      197,198,199,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,
      219,220,221,222,224,225,226,228,229,230,231,232,233,234,236,237,238,241,243,245,248,
      249,251,253,255,257,259,261,262,263,264,266,268,271,275,279,282,284,285,286,288,292,
      295,298,300,302,306,310,314,316,317,318,320,323,326,329,332,334,335,337,341,344,347,
      348,349,350,352,353,356,357,360,361,364,365,369,371,375,377,382,384,390,391,395,396,
      398,399,400,401,402,403,405,407,410,414,417,420,423,427,428,431,432,435,436,437,438,
      439,440,441,443,444,445,448,450,452,454,456,458,459,462,463,464,465,468,469,471,472,
      475,476,481,482,483,485,489,490,492,493,495,496,498,499,501,502,503,507,509,510,511,
      516,517,518,519,522,523,524,526,527,528,529,530,532,533,534,536,537,539,540,542,543,
      546,550,553,556,559,563,568,571,573]
  | _ => []

def roleSitesOnce := [(2,14),(3,12),(0,51),(1,51),(4,51),(5,290),(6,396),(7,545),(17,0),(18,0)]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 144000000 in
theorem role_sites_once :
    roleSitesOnce.all (fun pair => onceAt pair.1 pair.2 (roleBefore pair.1)) = true := by
  decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
