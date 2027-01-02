module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedGuard

@[expose] public section
/-! Keep the authenticated role width live from the setup call to the shared shape constructor. -/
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

def FoldSite.widthPC : FoldSite → Nat
  | .fused => 47 | .prefixed => 31 | .key => 59

def FoldSite.toShape : FoldSite → List Nat
  | .fused =>
    [50,52,53,54,56,59,61,63,64,66,69,71,73,74,77,79,81,83,84,85,
     86,87,88,89,90,92,93,96,98,101,103,104,107,109,114,116,119,120,122,123,
     126,127,130,131,132,133,135,136,139,141,143,146,148,151,152,156,159,162,164,166,
     167,169,170,172,173,174,175,177,178,179,180,181,182,183,184,185,186,187,188,190,
     191,192,194,195,197,198,201,202,205,206,207,209,210,213,214,219,224,225,229,233,
     237,239,242,247]
  | .prefixed =>
    [34,36,37,38,40,43,45,47,48,50,53,55,57,58,61,63,65,67,68,69,
     71,74,76,78,80,82,85,87,89,90,91,92,94,95,96,97,99,100,101,102,
     103,104,106,108,110,111,112,113,114,115,117,118,120,121,123,124,125,127,129,132,
     136,142,146,149,152,156,158,160,162,164,166,168,172,176,179,181,183,186,188,190,
     191,193,194,196,197,198,199,201,202,203,204,205,206,207,208,209,210,211,212,214,
     215,216,218,219,221,222,225,226,229,230,231,233,234,237,238,243,248,249,253,257,
     261,263,266,271]
  | .key =>
    [63,66,69,70,71,73,77,80,82,84,88,91,93,94,95,96,97,98,99,100,
     101,102,103,104,106,107,110,112,114,117,119,122,124,128,129,131,133,135,139,141,
     144,146,149,151,153,154,155,156,157,158,160,161,163,164,167,168,170,172,174,176,
     179,181,182,184,185,188,189,191,192,194,195,196,197,198,199,201,202,203,204,205,
     206,208,209,210,211,212,213,215,216,218,221,222,227,229,230,231,232,233,234,235,
     236,237,238,239,241,242,243,245,246,248,249,252,253,256,257,258,260,261,264,265,
     270,275,276,280,284,288,290,293,298]

def FoldSite.keepWidth (fs : FoldSite) (pc : Nat) :=
  match fs with
  | .fused => Parents.outside [58] 6 pc && guarded [58] ScheduleSite.fused.columnLoans 6 pc
  | .prefixed => Parents.outside [38] 7 pc && guarded [38] ScheduleSite.prefixed.columnLoans 7 pc
  | .key => keyRegion false pc && guarded [63] batchLoans 20 pc

set_option maxHeartbeats 220000000 in
set_option maxRecDepth 160000 in
theorem FoldSite.width_path (fs : FoldSite) :
    tracedInterval fs.parent fs.widthPC fs.vars fs.toShape = true ∧
    fs.toShape.all fs.keepWidth = true := by
  cases fs <;> decide +kernel

theorem FoldSite.width_held (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (seen : Reach lib pick entry fs.parent x mem xs ans y a)
    (pc : j ∈ fs.toShape) (prior : Before lib fs.parent j (enter fs.parent mem xs) m₀)
    (step : Transition lib fs.parent j m₀ m₁) :
    m₁ (.localSlot fs.widthSlot) = m₀ (.localSlot fs.widthSlot) := by
  have ok := List.all_eq_true.mp fs.width_path.2 _ pc
  cases fs with
  | fused =>
    exact (guarded_parent (keep := [58]) init.host.foreign init.storage.clean step
      ScheduleSite.fused.columnLoans ok
      (batch_free_loans (by decide) (by decide) init.host.foreign prior)).slot_eq List.mem_cons_self
  | prefixed =>
    exact (guarded_parent (keep := [38]) init.host.foreign init.storage.clean step
      ScheduleSite.prefixed.columnLoans ok
      (prefix_free_loans (by decide) init.host.foreign prior)).slot_eq List.mem_cons_self
  | key =>
    have root := (init.frame (solo := false) seen nofun).1
    obtain ⟨point,safe⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,tx⟩ := (init.storage.key_live root std read prior point).transcript root
    exact (init.storage.guarded_step (keep := [63]) (exceptions := batchLoans)
      (by decide) step safe (batch_loans init.storage prior tx (by decide))).slot List.mem_cons_self

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
