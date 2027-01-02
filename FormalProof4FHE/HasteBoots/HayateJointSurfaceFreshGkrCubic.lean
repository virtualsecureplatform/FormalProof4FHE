module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSeedInstall

@[expose] public section
/-! Heap readers for one multiplication-tree cubic round. -/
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
def cubicLabel := utf8 "Mult-GKR sumcheck poly v1"
def rhoLabel := utf8 "Mult-GKR sumcheck rho"

structure CubicOperations where
  total : Datum → Option Sextic
  different : Datum → Datum → Option Bool
  encode : Nat → Nat → Datum → Option Bytes
  eval : Datum → Datum → Option Sextic

def CubicOperations.sum (alg : CubicOperations) : PureFn :=
  inspectShared fun v => (alg.total v).map sexticCell

def CubicOperations.compare (alg : CubicOperations) : PureFn := fun m args => do
  let [x,y] := args | none
  return .bits (← alg.different (← borrowOne m x) (← borrowOne m y)).toNat

def CubicOperations.send (alg : CubicOperations) (m : Heap) :=
  borrowedBytes (fun v => do
    let .tuple [.bits k,.bits j,p] := v | none
    alg.encode k j (← borrowOne m p)) cubicLabel m

def CubicOperations.next (alg : CubicOperations) : PureFn := fun m args => do
  let [p,u] := args | none
  return sexticCell (← alg.eval (← borrowOne m p) u)

structure CubicMethods (machine : Imports (State α T)) (alg : CubicOperations) : Prop where
  allocate : Records machine 89 0 (quietRead emptySources)
  size : Records machine 89 3 (quietRead sliceSize)
  total : Records machine 89 10 (quietRead alg.sum)
  compare : Records machine 89 11 (quietRead alg.compare)
  emit : Records machine 89 14 (appendRead cubicLabel alg.send)
  rho : Records machine 89 16 coinRecord
  eval : Records machine 89 17 (quietRead alg.next)
  push : Records machine 89 18 (quietEdit pushSources)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
