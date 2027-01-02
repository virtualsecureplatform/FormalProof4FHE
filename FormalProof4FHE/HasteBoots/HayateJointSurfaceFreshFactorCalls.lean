module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshShapeInstall

@[expose] public section
/-! Install Rust-compatible arguments and result tags for the terminal factor and zero-subclaim checks. -/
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
variable {shape : ShapeBuilder} {sh : Datum}
open Loop.Wiring.Prelude (keyConfig)
variable {a₀ b₀ z₀ : Datum} {cfgRef shapePtr endPtr : Addr}
    {answers : List Datum} {qvs : List Datum}
structure EndChecks where
  factors : List Datum → Option (Option (List Datum))
  check : Datum → Datum → Datum → Option Bool

def factorReply : Option (List Datum) → Datum
  | some rows => okValue 607 (.vector rows)
  | none => .data 607 (some 1) [.data 183 none [.tuple []]]

def zeroReply (ok : Bool) :=
  if ok then okValue 339 (.tuple [])
  else Datum.data 339 (some 1) [.data 204 (some 0) [.data 359 (some 0) []]]

def EndChecks.make (ops : EndChecks) : PureFn := fun m xs => do
  let [cfg,w,n,ac,mask,b,q,v] := xs | none
  let key ← borrowOne m cfg
  let ends ← readVector m ac
  let a ← readVector m mask
  let point ← readVector m q
  let vs ← readVector m v
  return factorReply (← ops.factors [key,w,n,ends,a,b,point,vs])

def EndChecks.verify (ops : EndChecks) : PureFn := fun m xs => do
  let [sub,shape,factors] := xs | none
  let sub₀ ← borrowOne m sub
  let sh ← borrowOne m shape
  let rows ← readVector m factors
  return zeroReply (← ops.check sub₀ sh rows)

structure FactorMethods (lib : Imports S) (checks : EndChecks) : Prop where
  acc : ReadOnlyAt lib 19 202 derefVec
  mask : ReadOnlyAt lib 19 206 derefVec
  point : ReadOnlyAt lib 19 210 derefVec
  values : ReadOnlyAt lib 19 215 derefVec
  direct : ReadOnlyAt lib 19 218 checks.make
  rows : ReadOnlyAt lib 19 224 derefVec
  accept : ReadOnlyAt lib 19 228 checks.verify
  first : ReadOnlyAt lib 79 0 vecIndex
  batchAcc : ReadOnlyAt lib 79 11 vecIndex
  readAcc : ReadOnlyAt lib 79 15 derefVec
  batchMask : ReadOnlyAt lib 79 19 vecIndex
  readMask : ReadOnlyAt lib 79 24 derefVec
  batchBody : ReadOnlyAt lib 79 26 vecIndex
  query : ReadOnlyAt lib 79 27 derefVec
  last : ReadOnlyAt lib 79 28 vecIndex
  readValues : ReadOnlyAt lib 79 29 derefVec
  batch : ReadOnlyAt lib 79 30 checks.make
  batchRows : ReadOnlyAt lib 79 35 derefVec
  batchAccept : ReadOnlyAt lib 79 39 checks.verify

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
