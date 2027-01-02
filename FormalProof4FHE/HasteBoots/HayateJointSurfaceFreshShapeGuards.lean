module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshExtractExport

@[expose] public section
/-! Guard the switch profile and both normalized ciphertexts through the extraction call. -/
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
open Loop.Wiring.Scratch (splitSteps locals_kept)
variable {ids : Fin 4 → Digest} {lo len cell : Nat} {m : Heap} {arg body : Datum}
open HayateRustUllbcEffects (base)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (away root_eq)
open Parents (Prepared)
variable {pin total : Nat} {table₀ : Addr} {fields₀ : HeaderData}
    {dims : Dimensions} {test₀ : DigitTest} {mid₀ : Heap}
open HayateRustMir (Tick SiteRef)
open HayateRustVerifiers (role)
variable {ref : SiteRef} {x₁ y₁ : S} {qs : List (Passage S)} {ys : List Datum}
    {ans₁ : Reply} {a₁ : Call α} {fuel₁ depth₁ : Nat} {post₁ : Heap} {bb : Bool}
variable {pts input head₀ tail₀ : Datum} {reg : List Datum} {out : Option (List Datum)}
variable {build : SwitchBuilders} {P : Heap → Prop}
variable {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {arg₁ arg₂ : Datum} {r : Passage S} {m₄ m₅ m₆ m₇ m₈ : Heap}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
variable {cells₀ endRows : List Datum} {ty off : Nat} {place : Place}
variable {q₀ : Passage (State α T)} {ps₁ : List (Passage (State α T))}
variable {expected equality factorRow : List Datum} {ans₂ : Reply}
    {m₉ m₁₀ m₁₁ m₁₂ m₁₃ m₁₄ m₁₅ m₁₆ : Heap}
def cipherSlots (solo : Bool) := if solo then [1,9,10,11] else [1,76]
def cipherStart (solo : Bool) := if solo then 23 else 84
def cipherTail (solo : Bool) :=
  (beforeExtract solo).filter fun j => cipherStart solo < j

def shapePrior (solo : Bool) : Incoming :=
  if solo then fun
    | 192 => some 189
    | 189 => some 186
    | 186 => some 182
    | _ => none
  else fun
    | 302 => some 295
    | 66 => some 63
    | 63 => some 59
    | _ => none

def variableTail :=
  (beforeExtract false).filter fun j => 66 < j && j != 295

set_option maxRecDepth 180000 in
set_option maxHeartbeats 210000000 in
theorem extract_profile_path (solo : Bool) :
    Parents.backwards (endpointMethod solo) (beforeExtract solo).contains = true ∧
    (beforeExtract solo).all (guarded [1,2] (buildLoans solo) (endpointMethod solo)) = true ∧
    uniqueFrom (endpointMethod solo) (shapePrior solo) = true := by
  cases solo <;> decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 210000000 in
theorem cipher_path (solo : Bool) :
    tracedInterval (endpointMethod solo) (cipherStart solo) (extractBlock solo) (cipherTail solo) = true ∧
    (cipherStart solo :: cipherTail solo).all
      (guarded (cipherSlots solo) (buildLoans solo) (endpointMethod solo)) = true := by
  cases solo <;> decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 170000000 in
theorem variables_path :
    tracedInterval 20 66 295 variableTail = true ∧
    (66 :: variableTail).all (guarded [1,63,65] batchLoans 20) = true := by
  decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
