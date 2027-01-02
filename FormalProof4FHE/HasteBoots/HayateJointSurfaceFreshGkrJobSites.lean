module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrCanonicalInstall

@[expose] public section
/-! Identify the four Rust virtual request builders and their exact forwarding paths -/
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
open HayateRustRun (Line)
variable {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {line : Line α S} {path₀ : List (Passage (State α T))}
    {seedHit topHit layerHit : Passage (State α T)} {ev₁ ev₂ ev₃ : Receipt}
variable {baseHit : Passage (State α T)}
open Parents (Nested Sends)
variable {ℓ tx : Nat} {b : Bool}
variable {inside : Heap}
variable {total : List Datum → List Datum → Nat → Option Bool}

variable {canon : List Datum → Option (List Datum)} {pack : Addr} {req : Request}

inductive JobSite where
  | direct | single | rotation | switching

def jobSite (b : Bool) : Entry → JobSite
  | .direct16 => if b then .direct else .single
  | _ => if b then .rotation else .switching

namespace JobSite

def main : JobSite → Bool
  | .direct | .rotation => true
  | .single | .switching => false
def stacked : JobSite → Bool
  | .rotation | .switching => true
  | .direct | .single => false

def outer : JobSite → Nat
  | .direct => 13
  | .single => 15
  | .rotation => 14
  | .switching => 16
def inner (js : JobSite) := if js.stacked then 22 else 21
def build : JobSite → Nat
  | .direct => 51
  | .single => 38
  | .rotation => 91
  | .switching => 73
def testPC (js : JobSite) := js.build + (if js.stacked then 7 else 2)
def switchPC (js : JobSite) := js.testPC + (if js.stacked then 4 else 2)
def unpack (js : JobSite) := js.switchPC + (if js.stacked then 4 else 1)
def views (js : JobSite) := js.unpack + (if js.stacked then 4 else 2)
def borrowPC (js : JobSite) := js.views + (if js.stacked then 0 else 4)
def formsPC (js : JobSite) := js.borrowPC + (if js.stacked then 6 else 4)
def handoff (js : JobSite) := js.formsPC + (if js.stacked then 6 else 3)

def row : JobSite → Nat
  | .direct => 65
  | .single => 53
  | .rotation => 161
  | .switching => 135

def linear (js : JobSite) := js.row + 1
def reply (js : JobSite) := js.row + 4
def flow (js : JobSite) := js.row + 3
def rowPtr (js : JobSite) := js.row + (if js.stacked then 21 else 22)
def linearPtr (js : JobSite) := js.rowPtr + 4
def rowSlot (js : JobSite) := if js.stacked then 5 else 4

def initial (js : JobSite) := [js.build,js.testPC,js.switchPC,js.unpack]
def forward (js : JobSite) := (if js.stacked then [] else [js.views]) ++ [js.borrowPC,js.formsPC]

def previous (js : JobSite) : Incoming
  | k => if k = js.handoff then some js.formsPC
    else if k = js.formsPC then some js.borrowPC
    else if k = js.views then some js.unpack
    else if k = js.borrowPC then some js.views
    else if k = js.unpack then some js.switchPC
    else if k = js.switchPC then some js.testPC
    else if k = js.testPC then some js.build
    else none

end JobSite

set_option maxHeartbeats 48000000 in
theorem JobSite.path_ok (js : JobSite) :
    uniqueFrom js.outer js.previous = true ∧ js.outer < count ∧
    Parents.segment js.previous (js.initial ++ js.forward).reverse js.handoff js.build = true := by
  cases js <;> decide +kernel

abbrev JobBuilder := Bool → Nat → Option (List Datum × List Datum)

def jobPair (rs fs : List Datum) := Datum.tuple [.vector rs,.vector fs]

def jobCall (make : JobBuilder) (b : Bool) : PureFn := fun m args => do
  let [r,.bits paired,.bits single] := args | none
  let .data 122 none [.bits bits,.bits len,.bits 1] ← borrowOne m r | none
  if paired ≠ b.toNat ∨ single ≠ b.toNat ∨ bits ≠ (if b then 8 else 5) then none
  else
    let (rows,forms) ← make b len
    let result := okValue 315 (jobPair rows forms)
    if virtualOutput b result then some result else none

structure JobMethods (lib : Imports S) (make : JobBuilder) (js : JobSite) : Prop where
  builder : ReadOnlyAt lib js.outer js.build (jobCall make js.main)
  sources : js.stacked = false → ReadOnlyAt lib js.outer js.views derefVec
  rows : ReadOnlyAt lib js.outer js.borrowPC derefVec
  forms : ReadOnlyAt lib js.outer js.formsPC derefVec

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
