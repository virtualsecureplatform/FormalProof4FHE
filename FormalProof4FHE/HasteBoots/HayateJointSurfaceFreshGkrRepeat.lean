module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDrawInstall

@[expose] public section
/-! Bind the imported operations for one request's repeated top product checks. -/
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
variable {pw table : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
def configData (logical : Nat) (rows : List Datum) (reps : Nat) :=
  Datum.data 500 none [.bits logical,.vector rows,.bits reps]

def configTable (ptr : Addr) := ptr.field (.adt 500 none) 1

def repeatCount : PureFn := inspectShared fun v => do
  let .data 500 none [_,_,.bits n] := v | none
  return .bits n

def configView : PureFn := fun m args => do
  let [.pointer ptr none] := args | none
  let .vector rows ← (configTable ptr).load m | none
  return endView (configTable ptr) rows

structure RepeatOperations where
  columns : Datum → Option Nat
  product : List Datum → Datum → List Datum → Option Sextic

def RepeatOperations.size (rep : RepeatOperations) : PureFn :=
  inspectShared fun v => (rep.columns v).map Datum.bits

def RepeatOperations.evaluate (rep : RepeatOperations) : PureFn := fun m args => do
  let [xs,u,ms] := args | none
  return sexticCell (← rep.product (← borrowSlice m xs) u (← borrowSlice m ms))

structure RepeatMethods (machine : Imports (State α T)) (rep : RepeatOperations)
    (layer : LayerOperations) (cub : CubicOperations) : Prop where
  times : Records machine 82 1 (quietRead repeatCount)
  columns : Records machine 82 6 (quietRead rep.size)
  table : Records machine 82 8 (quietRead configView)
  index : Records machine 82 10 (quietRead vecLen)
  multiply : Records machine 82 15 (quietRead layer.mul)
  values : Records machine 82 17 (quietRead derefVec)
  product : Records machine 82 19 (quietRead rep.evaluate)
  check : Records machine 82 20 (quietRead cub.compare)
  push : Records machine 82 23 (quietEdit pushSources)

structure RepeatArgs where
  id : Nat
  request : Nat
  cfg : Addr
  counts : Addr
  evals : Addr
  logical : Nat
  rows : List Datum
  reps : Nat
  mults : List Datum
  top : List Datum

def RepeatArgs.config (ra : RepeatArgs) := configData ra.logical ra.rows ra.reps

def ticketCell (n : Nat) (pw : List Datum) (u : Sextic) :=
  Datum.tuple [.bits n,.data 764 none [.vector pw,sexticCell u]]

def ticketsResult (seen : List Datum) := okValue 767 (.vector seen)

def repeatKeep := [1,2,3,4,5,6,7]

structure RepeatInput (ra : RepeatArgs) (m : Heap) : Prop where
  tx : m (.localSlot 1) = allocated ra.id
  request : m (.localSlot 2) = .bits ra.request
  cfg : m (.localSlot 3) = .pointer ra.cfg none
  counts : m (.localSlot 4) = endView ra.counts ra.mults
  top : m (.localSlot 5) = endView ra.evals ra.top
  data : IsolatedRead ra.id ra.cfg ra.config m
  mults : IsolatedRead ra.id ra.counts (.vector ra.mults) m
  evals : IsolatedRead ra.id ra.evals (.vector ra.top) m

structure RepeatState (ra : RepeatArgs) (idx : Nat) (seen : List Datum) (m : Heap) : Prop
    extends RepeatInput ra m where
  tickets : m (.localSlot 6) = .vector seen
  current : m (.localSlot 7) = .bits idx

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
