module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRelationInstall

@[expose] public section
/-! Direct product call sites and preservation of the rotation width while collecting sources. -/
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
def productSite (b : Bool) : FoldSite := if b then .fused else .key

def directVars (b : Bool) := if b then 139 else 146
def directBuild (b : Bool) := if b then 141 else 150
def directView (b : Bool) := if b then 143 else 151
def directShape (b : Bool) := if b then 169 else 191
def directTx (b : Bool) := if b then 165 else 188
def directDigitSlot (b : Bool) := if b then 49 else 54
def directData (b : Bool) := if b then 4 else 7
def directAddr (b : Bool) (api : Surface) (ℓ : Nat) :=
  if b then (Parents.rotation api ℓ).field (.adt 30 none) 4
  else (Parents.switching api ℓ).field (.adt 82 none) 2

def directEdges (b : Bool) : Incoming :=
  if b then fun
    | 141 => some 139 | 143 => some 141 | 145 => some 143
    | 147 => some 145 | 148 => some 147 | 149 => some 148 | 151 => some 149
    | _ => none
  else fun
    | 148 => some 146 | 150 => some 148 | 151 => some 150 | 153 => some 151
    | 155 => some 153 | 156 => some 155 | 157 => some 156 | 158 => some 157
    | 160 => some 158 | _ => none

def directWidths :=
  [36,38,39,40,42,45,47,49,50,52,55,57,59,60,63,65,67,70,72,75,76,78,80,81,82,
   84,88,93,97,99,102,106,108,110,112,115,118,119,120,121,123,127,131,134,137,138]

set_option maxHeartbeats 130000000 in
theorem direct_paths :
    uniqueFrom 5 (directEdges true) = true ∧ uniqueFrom 19 (directEdges false) = true ∧
    tracedInterval 5 33 139 directWidths = true ∧
    directWidths.all (plainBlock [39] 5) = true := by decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
