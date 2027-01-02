module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrBindReads

@[expose] public section
/-! Certify the required Rust paths and the live parameter and integer slots for both bind routines. -/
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
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

def bindWidth : List Nat := [0,2,4,6,10,12,14]

set_option maxHeartbeats 34000000 in
theorem bind_width_path (ver : Entry) :
    leadsTo (bindFor ver) bindErrors 18 bindWidth = true ∧
    bindWidth.all (plainBlock [3] (bindFor ver)) = true := by
  cases ver <;> decide +kernel

def bindDepth : List Nat := [18,21,22,25,27,29,31,33,34]

set_option maxHeartbeats 34000000 in
theorem bind_depth_path (ver : Entry) :
    leadsTo (bindFor ver) bindErrors 37 bindDepth = true ∧
    bindDepth.all (plainBlock [3,17] (bindFor ver)) = true := by
  cases ver <;> decide +kernel

def bindHelper : List Nat := [37,41,44,46,47,50,52,54,56,59,62]

set_option maxHeartbeats 34000000 in
theorem bind_helper_path (ver : Entry) :
    leadsTo (bindFor ver) bindErrors 64 bindHelper = true ∧
    bindHelper.all (plainBlock bindKeep (bindFor ver)) = true := by
  cases ver <;> decide +kernel

def bindReturn : List Nat := [75,78,82,84,86,88,90,92,93,94,95,97,101,104,107,108,111,115]

set_option maxHeartbeats 34000000 in
theorem bind_return_path (ver : Entry) :
    leadsTo (bindFor ver) bindErrors 117 bindReturn = true ∧
    bindReturn.all (plainBlock bindKeep (bindFor ver)) = true := by
  cases ver <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
