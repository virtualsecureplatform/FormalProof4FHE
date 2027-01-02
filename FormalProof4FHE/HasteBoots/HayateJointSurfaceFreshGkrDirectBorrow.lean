module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDirectGuard

@[expose] public section
/-! Read the direct borrow commitments and the two checked digit indices. -/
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
def rootPC (b : Bool) := if b then 47 else 31
def rootSliceSlot (b : Bool) := if b then 62 else 50

theorem PureStep.direct_roots
    (call : PureStep (lookupWrapper b .direct16) (rootPC b) (rootSliceSlot b)
      derefVec mem after m ev)
    (cloud : DirectRootView b mem)
    (live : RowLive (lookupWrapper b .direct16) ℓ tx mem) :
    SliceSize (rootSliceSlot b) (rootLength b) after := by
  obtain ⟨p,rows,arg,load,len⟩ := cloud
  have loc : base (p.field (.adt 79 none) 0) = some (.allocation ℓ) := by
    have at₀ := live.proof
    have eq : rowSlot (lookupWrapper b .direct16) = 6 := by cases b <;> rfl
    rw [atRow,eq,arg] at at₀
    exact at₀
  have ptr := call.ops.extract (lo := if b then 8 else 29) (len := 2)
    (dst := rootSliceSlot b+1) (val := .pointer (p.field (.adt 79 none) 0) none)
    arg (by cases b <;> rfl) (fun _ h => by rw [←overwrite h];cases b <;> rfl)
  have sent := (call.moved 0 (rootSliceSlot b+1) (by cases b <;> rfl)).trans (congrArg some ptr)
  have read := call.view_at sent ((same_root_read loc
    ((call.saved [] (by cases b <;> rfl)).allocations _)).trans load)
  rw [endView,len] at read
  exact ⟨_,read⟩

theorem pair_views (path : Walk lib 13 [40,44] mem after)
    (inputs : DigitViews true mem) :
    SliceSize 54 8 after ∧ after (.localSlot 58) = .bits 1 := by
  obtain ⟨p,q,both⟩ := inputs
  obtain ⟨m,step,tail⟩ := path.uncons
  have eq : m (.localSlot 5) = .array [.pointer p (some 8),.pointer q (some 8)] ∧
      m (.localSlot 55) = .bits 0 := by
    apply fixed_step (test := fun m =>
      m (.localSlot 5) = .array [.pointer p (some 8),.pointer q (some 8)] ∧
      m (.localSlot 55) = .bits 0) step
    intro x gas d
    rw [←overwrite both]
    exact ⟨_,_,rfl,rfl,rfl⟩
  apply fixed_step (test := fun m => SliceSize 54 8 m ∧ m (.localSlot 58) = .bits 1) tail.single
  intro x gas d
  rw [←overwrite eq.1,←overwrite eq.2]
  exact ⟨_,_,rfl,⟨p,rfl⟩,rfl⟩

theorem RegistryMethods.paired_views (methods : RegistryMethods lib build)
    (tr : Transition lib 13 47 mem after)
    (inputs : DigitViews true mem)
    (first : SliceSize 54 8 mem)
    (one : mem (.localSlot 58) = .bits 1)
    (cloud : DirectRootView true mem) (live : RowLive 13 ℓ tx mem) :
    SliceSize 54 8 after ∧ SliceSize 57 8 after ∧ SliceSize 62 2 after := by
  obtain ⟨_,_,read⟩ := pure_step (d := 62) (fn := 97) tr methods.mainRoots rfl
  have roots := PureStep.direct_roots (b := true) read cloud live
  obtain ⟨p,q,both⟩ := inputs
  obtain ⟨r,left⟩ := first
  have second := initial_ops (d := 57) (l := 2) (v := .pointer q (some 8))
    read.ops rfl (by rw [←overwrite both,←overwrite one];rfl)
  exact ⟨⟨r,((read.kept (keep := [54]) rfl (by decide)).slot_eq (by decide)).trans left⟩,
    ⟨q,((read.after_locals (keep := [57]) rfl (by decide)).slot_eq (by decide)).trans second⟩,
    roots⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
