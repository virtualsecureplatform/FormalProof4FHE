module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackInstall

@[expose] public section
/-! Interfaces for the two Rust oracle builders used by the direct lookup registries. -/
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
set_option maxRecDepth 135000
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

open Parents (Locals readPart)
open Loop.Wiring (front)
open Loop.Wiring.Scratch (splitSteps)
variable {job : IssueArgs}

variable {g : AlgebraArgs} {root : Nat}

variable {make : JobBuilder} {js : JobSite} {middle : Heap}

open NativeRootMessage (Digest)
open HayateRustVerifiers (role)
variable {ids : Fin 4 → Digest} {words : List ProfileWord} {cell : Nat}

variable {left₀ right₀ roots₀ : List Datum} {p₀ p₁ p₂ : Addr}
open Loop.Wiring.Scratch (locals_kept)
open Parents (localPointer)
structure RegistryBuilders where
  digits : Bool → PureFn
  ordered : PureFn

def vectorPair (xs ys : List Datum) := Datum.tuple [.vector xs,.vector ys]
def digitLength (b : Bool) := if b then 8 else 13
def otherLength (b : Bool) := if b then 8 else 0
def rootLength (b : Bool) := if b then 2 else 12

theorem registry_length (b : Bool) :
    digitLength b + otherLength b + rootLength b = basisSlots b := by cases b <;> rfl

structure RegistryBuilders.Valid (build : RegistryBuilders) : Prop where
  digits : ∀ b m xs v, build.digits b m xs = some v →
    xs[2]? = some (.bits (digitLength b)) →
    ∃ left right, v = vectorPair left right ∧
      left.length = digitLength b ∧ right.length = otherLength b
  ordered : ∀ b m xs v p q r, build.ordered m xs = some v →
    xs[0]? = some (.pointer p (some (digitLength b))) →
    xs[1]? = some (.pointer q (some (otherLength b))) →
    xs[3]? = some (.pointer r (some (rootLength b))) →
    ∃ rows, v = .vector rows ∧ rows.length = basisSlots b

structure RegistryMethods (lib : Imports S) (build : RegistryBuilders) : Prop where
  pair : ReadOnlyAt lib 5 157 (build.digits true)
  single : ReadOnlyAt lib 19 166 (build.digits false)
  left : ReadOnlyAt lib 5 160 derefVec
  right : ReadOnlyAt lib 5 164 derefVec
  key : ReadOnlyAt lib 19 172 derefVec
  mainRoots : ReadOnlyAt lib 13 47 derefVec
  keyRoots : ReadOnlyAt lib 15 31 derefVec
  mainList : ReadOnlyAt lib 13 49 build.ordered
  keyList : ReadOnlyAt lib 15 35 build.ordered

def DigitViews (b : Bool) (m : Heap) :=
  ∃ p q : Addr, m (.localSlot 5) =
    if b then .array [.pointer p (some 8),.pointer q (some 8)]
    else .pointer p (some 13)

def DirectRootView (b : Bool) (m : Heap) :=
  ∃ p rows, m (.localSlot 6) = .pointer p none ∧
    (p.field (.adt 79 none) 0).load m = some (.vector rows) ∧ rows.length = rootLength b

variable {build : RegistryBuilders}

theorem RegistryBuilders.Valid.at_digit (valid : build.Valid)
    (read : ReadOnlyAt lib i j (build.digits b))
    (tr : Transition lib i j mem after)
    (num : mem (.localSlot src) = .bits (digitLength b))
    (site : producer i j = some (d,114)) (passed : carries i j 2 dst = true)
    (safe : apart i j 3 1 src dst = true)
    (copy : ∀ m, m (.localSlot src) = .bits (digitLength b) →
      readPart i j 3 1 dst m = some (.bits (digitLength b))) :
    ∃ left right, after (.localSlot d) = vectorPair left right ∧
      left.length = digitLength b ∧ right.length = otherLength b := by
  obtain ⟨_,ev,call⟩ := pure_step tr read site
  have current := (call.moved 2 dst passed).trans (congrArg some (call.ops.extract num safe copy))
  obtain ⟨l,r,eq,len,len'⟩ := valid.digits b _ _ _ call.answer current
  exact ⟨l,r,call.stored.trans eq,len,len'⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
