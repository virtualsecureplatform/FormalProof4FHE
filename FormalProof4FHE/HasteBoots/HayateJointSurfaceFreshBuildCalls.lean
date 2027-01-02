module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshUniqueFrame

@[expose] public section
/-! Read the shared query values and slices used by both Rust switch claim builders. -/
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
/-- Pure Aeneas adapters. The outer option records return from a call.
A nested option distinguishes an accepted claim list from Rust's Err. -/
structure SwitchBuilders where
  copy : Bool → Datum → Datum → Option Datum
  direct : List Datum → Option (Option (List Datum))
  groups : Bool → List Datum → Option Datum
  assemble : List Datum → Option (Option (List Datum))

def claimResult (solo : Bool) : Option (List Datum) → Datum
  | some cs => okValue (if solo then 609 else 213) (.vector cs)
  | none => if solo then .data 609 (some 1) [.data 183 none [.tuple []]]
    else .data 213 (some 1) [.tuple []]

def SwitchBuilders.pair (build : SwitchBuilders) (known : Bool) : PureFn := fun m xs => do
  let [q,r] := xs | none
  build.copy known q (← borrowOne m r)

def SwitchBuilders.single (build : SwitchBuilders) : PureFn := fun _ xs =>
  (build.direct xs).map (claimResult true)

def SwitchBuilders.group (build : SwitchBuilders) (known : Bool) : PureFn := fun m xs => do
  let [d,stride,q,r] := xs | none
  build.groups known [d,stride,q,← readVector m r]

def SwitchBuilders.batch (build : SwitchBuilders) : PureFn := fun m xs => do
  let [g,b,d,first,br,n,qs,cs,ks,q,rows,inputs,tail] := xs | none
  let cv ← readVector m cs
  let kv ← readVector m ks
  let vs ← readVector m rows
  return claimResult false (← build.assemble [g,b,d,first,br,n,qs,cv,kv,q,vs,inputs,tail])

structure BuildMethods (lib : Imports S) (build : SwitchBuilders) : Prop where
  directInputs : ReadOnlyAt lib 19 247 (build.pair true)
  directOutputs : ReadOnlyAt lib 19 249 (build.pair false)
  single : ReadOnlyAt lib 19 252 build.single
  inputRows : ReadOnlyAt lib 20 318 derefVec
  batchInputs : ReadOnlyAt lib 20 322 (build.group true)
  extractionRows : ReadOnlyAt lib 20 326 derefVec
  batchOutputs : ReadOnlyAt lib 20 331 (build.group false)
  coefficients : ReadOnlyAt lib 20 335 derefVec
  keys : ReadOnlyAt lib 20 339 derefVec
  values : ReadOnlyAt lib 20 343 derefVec
  batch : ReadOnlyAt lib 20 347 build.batch

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
