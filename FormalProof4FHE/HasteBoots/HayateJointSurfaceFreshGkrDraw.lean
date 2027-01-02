module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRetries

@[expose] public section
/-! Describe the tuple hash and reciprocal challenge operations in the lookup sampler. -/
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
def tupleHash := utf8 "extension tuple hash challenge"
def reciprocal := utf8 "extension tuple reciprocal challenge"

structure DrawOperations where
  powers : Nat → Datum → Option (List Datum)
  values : List Datum → List Datum → Option (List Datum)
  reject : List Datum → Datum → Option Bool

def DrawOperations.hash (draw : DrawOperations) : PureFn := fun _ args => do
  let [.bits n,c] := args | none
  return .vector (← draw.powers n c)

def DrawOperations.compress (draw : DrawOperations) : PureFn := fun m args => do
  let [v,w] := args | none
  return .vector (← draw.values (← borrowSlice m v) (← borrowSlice m w))

def DrawOperations.checkRow (draw : DrawOperations) : PureFn := fun m args => do
  let [v,c] := args | none
  return .bits (← draw.reject (← borrowSlice m v) c).toNat

structure DrawMethods (machine : Imports (State α T)) (draw : DrawOperations) : Prop where
  first : Records machine 88 0 coinRecord
  powers : Records machine 88 2 (quietRead draw.hash)
  weights : Records machine 88 4 (quietRead derefVec)
  values : Records machine 88 6 (quietRead draw.compress)
  sample : Records machine 88 9 coinRecord
  table : Records machine 88 13 (quietRead derefVec)
  rejected : Records machine 88 14 (quietRead draw.checkRow)
  retry : Records machine 88 16 coinRecord

def drawKeep := [1,2,3]

structure DrawInput (tr ptr : Addr) (n : Nat) (rows : List Datum) (m : Heap) : Prop where
  tx : m (.localSlot 1) = .pointer tr none
  columns : m (.localSlot 2) = .bits n
  view : m (.localSlot 3) = endView ptr rows
  table : OuterRead ptr (.vector rows) m

theorem DrawInput.kept (st : DrawInput tr ptr n rows mem) (held : SavedSlots drawKeep mem after) :
    DrawInput tr ptr n rows after :=
  ⟨(held.slot_eq (by decide)).trans st.tx,(held.slot_eq (by decide)).trans st.columns,
    (held.slot_eq (by decide)).trans st.view,st.table.saved held⟩

def tupleResult (pw table : List Datum) (ns : List Nat) :=
  Datum.tuple [.vector pw,.vector table,drawnCell ns]

inductive ReciprocalLog (draw : DrawOperations) (table : List Datum) :
    List Nat → List Token → List Nat → Prop
  | done {ns : List Nat} (ok : draw.reject table (drawnCell ns) = some false) :
      ReciprocalLog draw table ns [] ns
  | retry {ns ns' fin : List Nat} {ops : List Token}
      (reject : draw.reject table (drawnCell ns) = some true)
      (more : ReciprocalLog draw table ns' ops fin) :
      ReciprocalLog draw table ns (Feedback.coin reciprocal ns' ++ ops) fin

def DrawLog (draw : DrawOperations) (n : Nat) (rows : List Datum)
    (ops : List Token) (ret : Datum) :=
  ∃ ns pw table ns' tail fin, draw.powers n (drawnCell ns) = some pw ∧
    draw.values rows pw = some table ∧ ReciprocalLog draw table ns' tail fin ∧
    ops = Feedback.coin tupleHash ns ++ Feedback.coin reciprocal ns' ++ tail ∧
    ret = tupleResult pw table fin

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
