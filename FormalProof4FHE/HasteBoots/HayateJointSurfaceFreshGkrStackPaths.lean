module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrProjectionCount

@[expose] public section
/-! Certify the three paths from the stacked lookup to the opening builder. -/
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
open Loop.Wiring.Prelude (okValue)
variable {build : SwitchBuilders} {reg points : List Datum} {arg result₀ : Datum}
open Parents (Locals)
variable {cols coeffs : List Datum} {m : Heap} {proof : Datum}
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
variable {gateCols matrix : List Datum} {b : Bool} {ver : Entry} {pAddr : Addr}
def FoldSite.stackLookup : FoldSite → Nat
  | .fused => 227
  | .prefixed => 251
  | .key => 278

def FoldSite.mapLookup : FoldSite → Nat
  | .fused => 231
  | .prefixed => 255
  | .key => 282

def FoldSite.branchLookup : FoldSite → Nat
  | .fused => 235
  | .prefixed => 259
  | .key => 286

def FoldSite.tagLookup : FoldSite → Nat
  | .fused => 238
  | .prefixed => 262
  | .key => 289

def FoldSite.copyLookup : FoldSite → Nat
  | .fused => 240
  | .prefixed => 264
  | .key => 291

def FoldSite.lookupReturnSlot : FoldSite → Nat
  | .fused => 325
  | .prefixed => 345
  | .key => 414

def FoldSite.lookupPoints : FoldSite → Nat
  | .fused => 322
  | .prefixed => 342
  | .key => 411

def FoldSite.flowLookup : FoldSite → Nat
  | .fused => 205
  | .prefixed => 205
  | .key => 591

def FoldSite.lookupPredecessor : FoldSite → Incoming
  | .fused =>
    fun j => match j with
      | 231 => some 227 | 235 => some 231 | 238 => some 235 | 240 => some 238
      | _ => none
  | .prefixed =>
    fun j => match j with
      | 255 => some 251 | 259 => some 255 | 262 => some 259 | 264 => some 262
      | _ => none
  | .key =>
    fun j => match j with
      | 282 => some 278 | 286 => some 282 | 289 => some 286 | 291 => some 289
      | _ => none

def FoldSite.beforeLookup : FoldSite → List Nat
  | .fused =>
    [0,2,5,10,14,17,19,21,22,24,25,27,28,30,31,33,34,35,36,39,
     42,44,45,47,50,52,53,54,56,59,61,63,64,66,69,71,73,74,77,79,
     81,83,84,85,86,87,88,89,90,92,93,96,98,101,103,104,107,109,114,116,
     119,120,122,123,126,127,130,131,132,133,135,136,139,141,143,146,148,151,152,156,
     159,162,164,166,167,169,170,172,173,174,175,177,178,179,180,181,182,183,184,185,
     186,187,188,189,190,191,192,193,194,195,196,197,198,200,201,202,204,205,206,207,
     208,209,210,212,213,214,217,219,221,224,225,229,233,237,239,242,247]
  | .prefixed =>
    [0,2,5,10,15,17,19,20,23,26,28,29,31,34,36,37,38,40,43,45,
     47,48,50,53,55,57,58,61,63,65,67,68,69,71,74,76,78,80,82,85,
     87,89,90,91,92,94,95,96,97,99,100,101,102,103,104,106,108,110,111,112,
     113,114,115,117,118,120,121,123,124,125,127,129,132,136,142,146,149,152,156,158,
     160,162,164,166,168,172,176,179,181,183,186,188,190,191,193,194,196,197,198,199,
     201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,
     221,222,224,225,226,228,229,230,231,232,233,234,236,237,238,241,243,245,248,249,
     253,257,261,263,266,271]
  | .key =>
    [0,2,4,7,11,14,16,18,20,22,24,26,28,30,32,34,36,37,40,44,
     46,47,49,53,55,57,59,63,66,69,70,71,73,77,80,82,84,88,91,93,
     94,95,96,97,98,99,100,101,102,103,104,106,107,110,112,114,117,119,122,124,
     128,129,131,133,135,139,141,144,146,149,151,153,154,155,156,157,158,160,161,163,
     164,167,168,170,172,174,176,179,181,182,184,185,188,189,191,192,194,195,196,197,
     198,199,201,202,203,204,205,206,208,209,210,211,212,213,215,216,218,221,222,227,
     229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,
     249,251,252,253,255,256,257,258,259,260,261,263,264,265,268,270,272,275,276,280,
     284,288,290,293,298]

def FoldSite.lookupInterval : FoldSite → List Nat
  | .fused =>
    [244,251,255,258,260,262,265,267,269,271,272,274,278,281,284,286,290,294]
  | .prefixed =>
    [268,275,279,282,284,285,286,288,292,295,298,300,302,306,310,314,316,317,318,320,
     323,326,329,332,334,335,337,341,344,347,348,349,350,352,353,356,357,360,361,364,
     365,369,371,375,377,384,391,396,399,401,403,407,414,420,427,431,435,437,439,440,
     443,444,448,450,454,456,462,463,468,469,475,476,483,485,492,493,498,499,507,516]
  | .key =>
    [295,302,307,311,313,315,318,322,326,331,335,339]

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 175000 in
theorem FoldSite.lookup_paths (fs : FoldSite) :
    uniqueFrom fs.parent fs.lookupPredecessor = true ∧
    onceAt fs.parent fs.stackLookup fs.beforeLookup = true := by
  cases fs <;> decide +kernel

set_option maxHeartbeats 210000000 in
set_option maxRecDepth 175000 in
theorem FoldSite.lookup_interval (fs : FoldSite) :
    tracedInterval fs.parent fs.copyLookup fs.readValues fs.lookupInterval = true ∧
    fs.lookupInterval.all (fs.protectedSlot fs.lookupPoints) = true ∧
    fs.clearSlot fs.lookupPoints := by
  cases fs <;> simp only [FoldSite.clearSlot,clearBoxes] <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
