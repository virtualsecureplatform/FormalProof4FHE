module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshAssemblySites

@[expose] public section
/-! Check the complete control-flow intervals and write sets for the three assembly values. -/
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
def FoldSite.stagePC : FoldSite → Nat
  | .fused => 378 | .prefixed => 529 | .key => 378

def FoldSite.protectedSlot (fs : FoldSite) (d j : Nat) :=
  match fs with
  | .fused => Parents.outside [d] 6 j && guarded [d] ScheduleSite.fused.columnLoans 6 j
  | .prefixed => Parents.boxSites.contains j ||
      (Parents.outside [d] 7 j && guarded [d] ScheduleSite.prefixed.columnLoans 7 j)
  | .key => (!batchLoans.contains j || keyRegion false j) && guarded [d] batchLoans 20 j

def FoldSite.clearSlot (fs : FoldSite) (d : Nat) : Prop :=
  match fs with
  | .fused => 368 ≠ d ∧ 145 ≠ d
  | .prefixed => 165 ≠ d ∧ clearBoxes d
  | .key => reservedIn 20 [d] = true ∧ 244 ≠ d ∧ 443 ≠ d

def FoldSite.pointsRegion : FoldSite → List Nat
  | .fused =>
    [221,227,231,235,238,240,244,251,255,258,260,262,265,267,269,271,272,274,278,281,
     284,286]
  | .prefixed =>
    [245,251,255,259,262,264,268,275,279,282,284,285,286,288,292,295,298,300,302,306,
     310,314,316,317,318,320,323,326,329,332,334,335,337,341,344,347,348,349,350,352,
     353,356,357,360,361,364,365,371,377,384,391,396,399,401,403,407,414,420,427,431,
     435,437,439,440,443,444,448,450,454,456,462,463,468,469,475,476,483,485,492,493,
     498,499,507,516]
  | .key =>
    [272,278,282,286,289,291,295,302,307,311,313,315,318,322,326,331]

set_option maxHeartbeats 215000000 in
set_option maxRecDepth 170000 in
theorem FoldSite.points_region (fs : FoldSite) :
    tracedInterval fs.parent fs.copyProduct fs.readCoeffs fs.pointsRegion = true ∧
    fs.pointsRegion.all (fs.protectedSlot fs.pointsSlot) = true ∧
    fs.clearSlot fs.pointsSlot := by
  cases fs <;> simp only [FoldSite.clearSlot,clearBoxes] <;> decide +kernel

def FoldSite.proofRegion : FoldSite → List Nat
  | .fused =>
    [151,156,159,162,164,166,167,169,170,172,173,174,175,177,178,179,180,181,182,183,
     184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,200,201,202,204,205,
     206,207,208,209,210,212,213,214,217,219,221,224,225,227,229,231,233,235,237,238,
     239,240,242,244,247,251,255,258,260,262,265,267,269,271,272,274,278,281,284,286]
  | .prefixed =>
    [179,181,183,186,188,190,191,193,194,196,197,198,199,201,202,203,204,205,206,207,
     208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,224,225,226,228,229,
     230,231,232,233,234,236,237,238,241,243,245,248,249,251,253,255,257,259,261,262,
     263,264,266,268,271,275,279,282,284,285,286,288,292,295,298,300,302,306,310,314,
     316,317,318,320,323,326,329,332,334,335,337,341,344,347,348,349,350,352,353,356,
     357,360,361,364,365,371,377,384,391,396,399,401,403,407,414,420,427,431,435,437,
     439,440,443,444,448,450,454,456,462,463,468,469,475,476,483,485,492,493,498,499,
     507,516]
  | .key =>
    [176,181,184,188,191,194,197,201,204,208,211,215,221,227,229,230,231,232,233,234,
     235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,251,252,253,255,256,
     257,258,259,260,261,263,264,265,268,270,272,275,276,278,280,282,284,286,288,289,
     290,291,293,295,298,302,307,311,313,315,318,322,326,331]

set_option maxHeartbeats 215000000 in
set_option maxRecDepth 170000 in
theorem FoldSite.proof_region (fs : FoldSite) :
    tracedInterval fs.parent fs.checks fs.readCoeffs fs.proofRegion = true ∧
    fs.proofRegion.all (fs.protectedSlot fs.proofSlot) = true ∧
    fs.clearSlot fs.proofSlot := by
  cases fs <;> simp only [FoldSite.clearSlot,clearBoxes] <;> decide +kernel

def FoldSite.claimsRegion : FoldSite → List Nat
  | .fused =>
    [314,318,321,323,325,327,328,329,330,332,336,339,342,345,350,354,356,358,359,362,
     363,367,368,371,372,375,376,379,383,387,391]
  | .prefixed =>
    [410,417,423,428,432,436,438,441,445,452,458,464,471,481,489,495,501,502,509,510,
     517,518,522,523,526,527,530,534]
  | .key =>
    [356,360,363,365,366,367,368,369,371,375]

set_option maxHeartbeats 215000000 in
set_option maxRecDepth 170000 in
theorem FoldSite.claims_region (fs : FoldSite) :
    tracedInterval fs.parent fs.copyClaims fs.stagePC fs.claimsRegion = true ∧
    fs.claimsRegion.all (fs.protectedSlot fs.claimsSlot) = true ∧
    fs.clearSlot fs.claimsSlot := by
  cases fs <;> simp only [FoldSite.clearSlot,clearBoxes] <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
