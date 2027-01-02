module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraResults

@[expose] public section
/-! Certify predecessor edges and unique caller occurrences in both algebra bodies. -/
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

open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcHashState (message)
open HayateRustUllbcRelocate (map_eq)
open NativeTranscript (utf8)
variable {pp₀ : Addr} {c₀ arg : Datum} {bytes : Bytes} {top : List Datum}
open Parents (localPointer)
variable {tr₀ : Addr} {pts cur : List Datum}
variable {tree : TreeOperations}
open HayateLeaves (Sextic)
open Loop.Wiring (front)
variable {layer₀ : Nat} {polys rhos : List Datum} {claim update : Sextic} {poly : Datum}
    {addr₀ : Addr} {flag : Bool} {r₀ : List Datum}
variable {alg : CubicOperations}
open HayateRustUllbcEffects (base)
open HayateRustUllbcEval (tagOrBits)
variable {proof : Addr} {pairs weights : List Datum} {p₀ v₀ : Addr}
    {weight expected result₀ : Sextic} {qs : List Datum} {sum₀ : Sextic} {ns₀ : List Nat}
variable {cub : CubicOperations} {layer : LayerOperations}
variable {la : LayerArgs}
variable {read₀ : CubicRead}
variable {apply₀ : List Datum → List Datum → Option Sextic} {out eq₀ prod : Sextic}
variable {layers seen pts' cur' : List Datum}
variable {pw : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
variable {ta : TopArgs} {logical reps : Nat} {slots : List Datum}
open Loop.Wiring.Scratch (splitSteps locals_kept)
open HayateRustEntry (Entry)
variable {ver : Entry} {path : List (Passage (State α T))}
    {hit hit' : Passage (State α T)} {words : LookupTape}
variable {g : AlgebraArgs}
def beforeAlgebraTop : List Nat :=
  [0,2,4,6,7,11,13,15,18,22,24,26,27,28,29,30,31,32,33,35,36,39,40,
   44,45,48,49,50,52,53,56,57,58,60,61,62,64,65,66,69,71,73,75,76,78,80,
   81,82,84,85,86,88,90,92]

def beforeAlgebraSeed : List Nat :=
  [0,2,4,6,7,11,13,15,18,22,24,26,27,28,29,30,31,32,33,35,36,39,40,
   44,45,48,49,50,52,53,56,57,58,60,61,62,64,65,66,69,71,73,75,76,78,80,
   81,82,84,85,86,88,90,92,94,95,96,97,98,100]

def beforeAlgebraLayers : List Nat :=
  [0,2,4,6,7,11,13,15,18,22,24,26,27,28,29,30,31,32,33,35,36,39,40,
   44,45,48,49,50,52,53,56,57,58,60,61,62,64,65,66,69,71,73,75,76,78,80,
   81,82,84,85,86,88,90,92,94,95,96,97,98,100,104,107,110]

def algebraBack : Incoming
  | 11 => some 7
  | 13 => some 11
  | 15 => some 13
  | 18 => some 15
  | 22 => some 18
  | 24 => some 22
  | 31 => some 29
  | 33 => some 31
  | 36 => some 33
  | 40 => some 36
  | 45 => some 40
  | 49 => some 45
  | 52 => some 49
  | 56 => some 52
  | 60 => some 56
  | 64 => some 60
  | 69 => some 64
  | 73 => some 69
  | 76 => some 73
  | 80 => some 76
  | 82 => some 80
  | 85 => some 82
  | 86 => some 85
  | 88 => some 86
  | 90 => some 88
  | 92 => some 90
  | 94 => some 92
  | 95 => some 94
  | 96 => some 95
  | 97 => some 96
  | 98 => some 97
  | 100 => some 98
  | 104 => some 100
  | 107 => some 104
  | 109 | 110 => some 107
  | 113 => some 109
  | 114 => some 110
  | 116 => some 113
  | 117 => some 114
  | 120 => some 116
  | 123 => some 120
  | 126 => some 123
  | 130 => some 126
  | 135 => some 130
  | 139 => some 135
  | 143 => some 139
  | _ => none

set_option maxHeartbeats 168000000 in
set_option maxRecDepth 117000 in
theorem algebra_edges (ver : Entry) :
    uniqueFrom (algebraFor ver) algebraBack = true ∧
    onceAt (algebraFor ver) 94 beforeAlgebraTop = true ∧
    onceAt (algebraFor ver) 104 beforeAlgebraSeed = true ∧
    onceAt (algebraFor ver) 114 beforeAlgebraLayers = true := by
  cases ver <;> decide +kernel

theorem algebra_bound (ver : Entry) : algebraFor ver < count := by cases ver <;> decide

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
