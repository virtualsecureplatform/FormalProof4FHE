module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrCoin

@[expose] public section
/-! State the operations recorded by the first layer of the multiplication tree. -/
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
def topLabel := utf8 "Mult-GKR top evals v1"
def muLabel := utf8 "Mult-GKR layer fold mu"

structure TreeOperations where
  emit : List Datum → Option Bytes
  coordinate : Datum → List Datum → Option (List Datum)
  interpolate : List Datum → Datum → Option (List Datum)

def TreeOperations.nextPoint (tree : TreeOperations) : PureFn := fun m args => do
  let [mu,r] := args | none
  return .vector (← tree.coordinate mu (← borrowSlice m r))

def TreeOperations.nextValues (tree : TreeOperations) : PureFn := fun m args => do
  let [v,mu] := args | none
  return .vector (← tree.interpolate (← borrowSlice m v) mu)

structure SeedMethods (machine : Imports (State α T)) (tree : TreeOperations) : Prop where
  top : Records machine 69 0 (appendRead topLabel (appendSlice tree.emit topLabel))
  mu : Records machine 69 2 coinRecord
  point : Records machine 69 4 (quietRead tree.nextPoint)
  values : Records machine 69 6 (quietRead tree.nextValues)

def SeedLog (tree : TreeOperations) (top : List Datum) (ops : List Token) (ret : Datum) :=
  ∃ bytes ns pt cur, tree.emit top = some bytes ∧
    ops = .append topLabel bytes :: Feedback.coin muLabel ns ∧
    tree.coordinate (drawnCell ns) [] = some pt ∧
    tree.interpolate top (drawnCell ns) = some cur ∧
    ret = value pop (.tuple [.vector pt,.vector cur])

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
