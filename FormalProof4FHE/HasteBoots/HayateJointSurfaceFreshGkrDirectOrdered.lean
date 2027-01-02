module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDirectBorrow

@[expose] public section
/-! Follow the empty single digit block and compute the size of ordered_sources. -/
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
variable {build : RegistryBuilders}
theorem RegistryMethods.single_views (methods : RegistryMethods lib build)
    (tr : Transition lib 15 31 mem after) (inputs : DigitViews false mem)
    (cloud : DirectRootView false mem) (live : RowLive 15 ℓ tx mem) :
    SliceSize 44 13 after ∧ SliceSize 45 0 after ∧ SliceSize 50 12 after := by
  obtain ⟨_,_,read⟩ := pure_step (d := 50) (fn := 97) tr methods.keyRoots rfl
  have roots := PureStep.direct_roots (b := false) read cloud live
  obtain ⟨p,_,arg⟩ := inputs
  change mem (.localSlot 5) = .pointer p (some 13) at arg
  have first := read.ops.slice (lo := 14) (dst := 44) (a := 19440) (b := 7566) (c := 533)
    (e := 53764) arg rfl rfl
  have second := initial_ops (d := 45) (l := 22) (v := .pointer (factorRoot 104) (some 0))
    read.ops rfl (by rw [←overwrite arg];rfl)
  have held := read.after_locals (keep := [44,45]) rfl (by decide)
  exact ⟨⟨p,(held.slot_eq (by decide)).trans first⟩,
    ⟨_,(held.slot_eq (by decide)).trans second⟩,roots⟩

def orderedListPC (b : Bool) := if b then 49 else 35
def orderedListSlot (b : Bool) := if b then 53 else 43
def secondSlot (b : Bool) := if b then 57 else 45

def RegistrySlices (b : Bool) (m : Heap) :=
  SliceSize (orderedListSlot b+1) (digitLength b) m ∧
  SliceSize (secondSlot b) (otherLength b) m ∧ SliceSize (rootSliceSlot b) (rootLength b) m

def RegistrySize (b : Bool) (m : Heap) :=
  ∃ rows : List Datum, m (.localSlot (orderedListSlot b)) = .vector rows ∧ rows.length = basisSlots b

theorem RegistryMethods.collected (methods : RegistryMethods lib build) (valid : build.Valid)
    (step : Transition lib (lookupWrapper b .direct16) (orderedListPC b) mem after)
    (views : RegistrySlices b mem) : RegistrySize b after := by
  have method : ReadOnlyAt lib (lookupWrapper b .direct16) (orderedListPC b) build.ordered := by
    cases b
    · exact methods.keyList
    exact methods.mainList
  obtain ⟨_,_,read⟩ := pure_step (d := orderedListSlot b) (fn := 369)
    step method (by cases b <;> rfl)
  obtain ⟨⟨p,left⟩,⟨q,right⟩,⟨r,roots⟩⟩ := views
  have held := read.ops.kept (keep := [orderedListSlot b+1,secondSlot b]) (by cases b <;> rfl)
  have first := (read.moved 0 (orderedListSlot b+1) (by cases b <;> rfl)).trans
    (congrArg some ((held.slot_eq (by simp)).trans left))
  have second := (read.moved 1 (secondSlot b) (by cases b <;> rfl)).trans
    (congrArg some ((held.slot_eq (by simp)).trans right))
  have cell := read.ops.slice (dst := rootSliceSlot b-1) (lo := 0)
    (a := if b then 19469 else 19468) (b := 7055) (c := 533) (e := if b then 19468 else 19467)
    roots (by cases b <;> rfl) (by cases b <;> rfl)
  have third := (read.moved 3 (rootSliceSlot b-1) (by cases b <;> rfl)).trans
    (congrArg some cell)
  obtain ⟨_,eq,len⟩ := valid.ordered b _ _ _ p q r read.answer first second third
  exact ⟨_,read.stored.trans eq,len⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
