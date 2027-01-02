module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrCubicInstall

@[expose] public section
/-! Record the heap reads and field methods of a multiplication-tree transition. -/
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
def alphaLabel := utf8 "Mult-GKR layer batch alpha"
def pairLabel := utf8 "Mult-GKR child evals v1"

structure LayerOperations where
  combine : List Datum → Datum → Option (List Datum × Sextic)
  equality : List Datum → List Datum → Option Sextic
  products : List Datum → List Datum → Option Sextic
  multiply : Datum → Datum → Option Sextic
  emit : Nat → List Datum → Option Bytes

def LayerOperations.mix (layer : LayerOperations) : PureFn := fun m args => do
  let [v,c] := args | none
  let (ys,claim) ← layer.combine (← borrowSlice m v) c
  return .tuple [.vector ys,sexticCell claim]

def layerBinary (apply : List Datum → List Datum → Option Sextic) : PureFn := fun m args => do
  let [v,w] := args | none
  return sexticCell (← apply (← borrowSlice m v) (← borrowSlice m w))

def LayerOperations.mul (layer : LayerOperations) : PureFn := fun _ args => do
  let [v,w] := args | none
  return sexticCell (← layer.multiply v w)

def LayerOperations.send (layer : LayerOperations) (m : Heap) :=
  borrowedBytes (fun v => do
    let .tuple [.bits k,p] := v | none
    let .vector pairs ← borrowOne m p | none
    layer.emit k pairs) pairLabel m

structure LayerMethods (machine : Imports (State α T)) (tree : TreeOperations)
    (cub : CubicOperations) (layer : LayerOperations) : Prop where
  polys : Records machine 83 0 (quietRead vecLen)
  point : Records machine 83 4 (quietRead sliceSize)
  children : Records machine 83 10 (quietRead vecLen)
  claims : Records machine 83 12 (quietRead sliceSize)
  alpha : Records machine 83 16 coinRecord
  mix : Records machine 83 18 (quietRead layer.mix)
  rows : Records machine 83 24 (quietRead derefVec)
  draws : Records machine 83 35 (quietRead derefVec)
  equality : Records machine 83 39 (quietRead (layerBinary layer.equality))
  weights : Records machine 83 42 (quietRead derefVec)
  pairs : Records machine 83 44 (quietRead derefVec)
  products : Records machine 83 46 (quietRead (layerBinary layer.products))
  mul : Records machine 83 47 (quietRead layer.mul)
  compare : Records machine 83 51 (quietRead cub.compare)
  child : Records machine 83 56 (appendRead pairLabel layer.send)
  mu : Records machine 83 58 coinRecord
  rhos : Records machine 83 59 (quietRead derefVec)
  coordinate : Records machine 83 60 (quietRead tree.nextPoint)
  evals : Records machine 83 61 (quietRead derefVec)
  interpolate : Records machine 83 63 (quietRead tree.nextValues)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
