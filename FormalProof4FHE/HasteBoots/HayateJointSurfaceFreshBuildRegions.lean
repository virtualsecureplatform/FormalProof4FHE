module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBuildInterval

@[expose] public section
/-! Certify the two switch regions from a sampled query to claim construction and registration. -/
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
variable {pts input head₀ tail₀ : Datum} {reg : List Datum} {out : Option (List Datum)}
variable {build : SwitchBuilders} {P : Heap → Prop}
def buildStart (solo : Bool) := if solo then 247 else 318
def buildEnd (solo : Bool) := if solo then 262 else 354
def stageCheck (solo : Bool) := if solo then 288 else 378
def stageLocal (solo : Bool) := if solo then 295 else 469

def beforeCheck (solo : Bool) : List Nat :=
  if solo then [0,2,4,5,8,12,16,20,23,26,28,30,32,34,36,38,41,43,
    44,46,49,51,54,56,58,60,62,63,64,65,66,67,68,69,70,71,
    72,73,74,75,76,78,80,83,86,89,90,92,95,97,99,101]
  else [0,2,4,7,11,14,16,18,20,22,24,26,28,30,32,34,36,37,
    40,44,46,47,49,53,55,57,59,63,66,69,70,71,73,77,80,82,
    84,88,91,93,94,95,96,97,98,99,100,101,102,103,104,106,107,110,
    112,114,117,119,122,124,128,129,131,133,135,139,144,149,153,155,157,160,
    163,167,170,174,179,182,185,189,192,195,196,198,199,202,203,205,206,209,
    210,212,213,216,218,222]

def beforeBuild (solo : Bool) : List Nat :=
  if solo then [108,111,112,113,114,116,119,121,124,127,128,130,134,138,141,144,145,146,
    148,150,151,153,155,156,157,158,160,163,166,169,172,175,177,178,179,180,
    182,186,189,192,195,198,199,200,202,206,210,215,218,220,221,222,224,228,
    231,233,236,240,244]
  else [146,151,154,156,158,161,164,168,172,176,181,184,188,191,194,197,201,204,
    208,211,215,221,227,229,230,231,232,233,234,235,236,237,238,239,240,241,
    242,243,244,245,246,247,248,249,251,252,253,255,256,257,258,259,260,261,
    263,264,265,268,270,272,275,276,278,280,282,284,286,288,289,290,291,293,
    295,298,302,307,311,313,315]

def toStages (solo : Bool) : List Nat :=
  if solo then [265,268,269,272,273,276,277,278,280,282,284,286] else [356,360,363,365,366,367,368,369,371,375]

def buildLoans (solo : Bool) := if solo then singleLoans else batchLoans

set_option maxRecDepth 180000 in
set_option maxHeartbeats 160000000 in
theorem unique_check (solo : Bool) :
    onceAt (endpointMethod solo) (prepareDigitPC solo) (beforeCheck solo) = true := by
  cases solo <;> decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 180000000 in
theorem to_build (solo : Bool) :
    tracedInterval (endpointMethod solo) (prepareDigitPC solo) (buildStart solo)
      (beforeBuild solo) = true ∧
    (prepareDigitPC solo :: beforeBuild solo).all
      (guarded [1,7,queryLocal solo] (buildLoans solo) (endpointMethod solo)) = true := by
  cases solo <;> decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 90000000 in
theorem to_stages (solo : Bool) :
    tracedInterval (endpointMethod solo) (buildEnd solo) (stageCheck solo) (toStages solo) = true ∧
    (toStages solo).all (guarded [stageLocal solo] [] (endpointMethod solo)) = true := by
  cases solo <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
