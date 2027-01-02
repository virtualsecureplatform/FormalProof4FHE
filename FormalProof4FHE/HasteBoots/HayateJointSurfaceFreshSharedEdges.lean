module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedSampling

@[expose] public section
/-! Check the unique incoming edges and absence of a second weight call even with validation loops. -/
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
def FoldSite.size : FoldSite → Nat
  | .fused => 141 | .prefixed => 172 | .key => 168

def FoldSite.checks : FoldSite → Nat
  | .fused => 146 | .prefixed => 176 | .key => 172

def FoldSite.compare : FoldSite → Nat
  | .fused => 151 | .prefixed => 179 | .key => 176

def FoldSite.success : FoldSite → Nat
  | .fused => 156 | .prefixed => 181 | .key => 181

def FoldSite.vars : FoldSite → Nat
  | .fused => 189 | .prefixed => 213 | .key => 240

def FoldSite.build : FoldSite → Nat
  | .fused => 193 | .prefixed => 217 | .key => 244

def FoldSite.view : FoldSite → Nat
  | .fused => 196 | .prefixed => 220 | .key => 247

def FoldSite.weightsSlot : FoldSite → Nat
  | .fused => 182 | .prefixed => 202 | .key => 276

def FoldSite.proofSlot : FoldSite → Nat
  | .fused => 188 | .prefixed => 208 | .key => 281

def FoldSite.sizeSlot : FoldSite → Nat
  | .fused => 186 | .prefixed => 206 | .key => 279

def FoldSite.checksSlot : FoldSite → Nat
  | .fused => 190 | .prefixed => 210 | .key => 283

def FoldSite.dataSlot : FoldSite → Nat
  | .fused => 4 | .prefixed => 4 | .key => 7

def FoldSite.proofTy : FoldSite → Nat
  | .fused => 45 | .prefixed => 46 | .key => 189

def FoldSite.field : FoldSite → Nat
  | .fused => 4 | .prefixed => 4 | .key => 2

def FoldSite.varsSlot : FoldSite → Nat
  | .fused => 287 | .prefixed => 307 | .key => 379

def FoldSite.shapeSlot : FoldSite → Nat
  | .fused => 286 | .prefixed => 306 | .key => 378

def FoldSite.viewSlot : FoldSite → Nat
  | .fused => 303 | .prefixed => 323 | .key => 393

def FoldSite.digitsSlot : FoldSite → Nat
  | .fused => 68 | .prefixed => 48 | .key => 47

def FoldSite.widthSlot : FoldSite → Nat
  | .fused => 58 | .prefixed => 38 | .key => 63

def FoldSite.edges : FoldSite → Incoming
  | .fused => fun
    | 141 => some 136
    | 146 => some 141
    | 151 => some 146
    | 156 => some 151
    | 193 => some 189
    | 196 => some 193
    | 200 => some 196
    | _ => none
  | .prefixed => fun
    | 172 => some 168
    | 176 => some 172
    | 179 => some 176
    | 181 => some 179
    | 217 => some 213
    | 220 => some 217
    | 224 => some 220
    | _ => none
  | .key => fun
    | 168 => some 164
    | 172 => some 168
    | 176 => some 172
    | 181 => some 176
    | 244 => some 240
    | 247 => some 244
    | 251 => some 247
    | _ => none

def FoldSite.beforeWeights : FoldSite → List Nat
  | .fused =>
    [0,2,5,10,14,17,19,21,22,24,25,27,28,30,31,33,34,35,36,39,
     42,44,45,47,50,52,53,54,56,59,61,63,64,66,69,71,73,74,77,79,
     81,83,84,85,86,87,88,89,90,92,93,96,98,101,103,104,107,109,114,116,
     119,120,122,123,126,127,130,131,132,133,135,139,143,148,152]
  | .prefixed =>
    [0,2,5,10,15,17,19,20,23,26,28,29,31,34,36,37,38,40,43,45,
     47,48,50,53,55,57,58,61,63,65,67,68,69,71,74,76,78,80,82,85,
     87,89,90,91,92,94,95,96,97,99,100,101,102,103,104,106,108,110,111,112,
     113,114,115,117,118,120,121,123,124,125,127,129,132,136,142,146,149,152,156,158,
     160,162,164,166]
  | .key =>
    [0,2,4,7,11,14,16,18,20,22,24,26,28,30,32,34,36,37,40,44,
     46,47,49,53,55,57,59,63,66,69,70,71,73,77,80,82,84,88,91,93,
     94,95,96,97,98,99,100,101,102,103,104,106,107,110,112,114,117,119,122,124,
     128,129,131,133,135,139,141,144,146,149,151,153,154,155,156,157,158,160,161,163,
     167,170,174,179,182,185,189,192,195,196,198,199,202,203,205,206,209,210,212,213,
     216,218,222]

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 150000 in
theorem FoldSite.paths (fs : FoldSite) :
    uniqueFrom fs.parent fs.edges = true ∧
    onceAt fs.parent fs.weight fs.beforeWeights = true := by
  cases fs <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
