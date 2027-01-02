module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDirectInstall

@[expose] public section
/-! Certify unique direct calls and both paths from successful returns to stage construction. -/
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
open HayateRustTokens (Token)
open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
open Parents (Existing ambient localPointer)
open Loop.Wiring (front)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
    {ps : List (Passage S)} {p p' e : Passage S} {ev : Receipt}
    {a : Call α} {id tag : Nat} {fs : FoldSite}
    {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {pw : PowerMethods} {main : Bool} {gp : FoldParams}
open Loop (Incoming uniqueFrom)
open NativeRootMessage (Digest)
variable {ids : Fin 4 → Digest} {back : Incoming} {r : Passage S}
    {z : Datum} {result : List Datum} {t₁ t₂ : Heap} {P : Heap → Prop}
variable {ℓ : Nat} {proofs weights : List Datum} {keys gates : Datum}
    {shape : ShapeBuilder} {dims : Dimensions} {test₀ : DigitTest}
    {rs : List (List Datum)} {sh : Datum}
open HayateRustUllbcEffects (base)
variable {nf : Nat} {terms : List Datum} {q : Passage S} {ev₁ ev₂ : Receipt}
variable {build₀ : Nat → Nat → Nat → Option Datum}
variable {b : Bool} {zv : Datum} {m₄ m₅ : Heap}
open Loop.Wiring.Prelude (okValue)
variable {build : SwitchBuilders} {out : Option (List Datum)} {reg : List Datum}
    {x₁ y₁ : S} {ans₁ : Reply} {a₁ : Call α} {ps' : List (Passage S)}
    {xs₁ : List Datum} {fuel₁ depth₁ : Nat} {post₁ : Heap} {sq : Datum}
def beforeDirectRotation : List Nat :=
  [0,2,5,9,12,15,18,20,21,23,26,28,29,30,31,33,36,38,39,40,42,45,47,
   49,50,52,55,57,59,60,63,65,67,70,72,75,76,78,80,81,82,84,88,93,97,99,
   102,106,108,110,112,115,118,119,120,121,123,127,131,134,137,138,139,141,143]

def beforeDirectSwitch : List Nat :=
  [0,2,4,5,8,12,16,20,23,26,28,30,32,34,36,38,41,43,44,46,49,51,54,
   56,58,60,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,78,80,83,86,89,
   90,92,95,97,99,101,105,108,111,112,113,114,116,119,121,124,127,128,130,134,138,141,144,
   145,146,148,150,151]

def toRotationBuild : List Nat :=
  [151,154,157,160,164,168,170,171,172,173,175,179,182,185,187,191,194,196,198,200,202,203,204,
   206,209,212,214,216,217,218,219,221,225,228]

def toSwitchBuild : List Nat :=
  [160,163,166,169,172,175,177,178,179,180,182,186,189,192,195,198,199,200,202,206,210,215,218,
   220,221,222,224,228,231,233,236,240,244]

def directRegistryPath : List Nat :=
  [237,240,241,244,245,248,249,250,252,254,256,258,260,262,265,270,274]

def rotationBuildBack : Incoming
  | 233 => some 231 | 234 => some 233 | 235 => some 234 | _ => none

set_option maxHeartbeats 210000000 in
set_option maxRecDepth 150000 in
theorem rotation_build_path :
    onceAt 5 145 beforeDirectRotation = true ∧
    tracedInterval 5 149 231 toRotationBuild = true ∧
    toRotationBuild.all (guarded [162] directLoans 5) = true ∧
    uniqueFrom 5 rotationBuildBack = true ∧
    tracedInterval 5 235 276 directRegistryPath = true ∧
    directRegistryPath.all (plainBlock [299] 5) = true := by decide +kernel

set_option maxHeartbeats 210000000 in
set_option maxRecDepth 150000 in
theorem switch_build_path :
    onceAt 19 153 beforeDirectSwitch = true ∧
    tracedInterval 19 158 247 toSwitchBuild = true ∧
    toSwitchBuild.all (fun j => keyRegion true j && guarded [184] singleLoans 19 j) = true := by
  decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
