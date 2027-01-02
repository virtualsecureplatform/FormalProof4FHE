module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryCopy

@[expose] public section
/-! Recover the key input public parameter reference from both Rust stage records. -/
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
theorem allocated_value (hit : mem (.allocation cell) = v) :
    replace mem (.allocation cell) v = mem := by
  funext r
  by_cases h : r = .allocation cell
  · subst r
    exact (HayateRustUllbcStore.root_eq ..).trans hit.symm
  exact HayateRustUllbcStore.away h

theorem load_part (ops : Locals i j mem after)
    (safe : Parents.apart i j lo len src dst = true)
    (read : ∀ m, SavedSlots [src] mem m → readPart i j lo len dst m = some v) :
    after (.localSlot dst) = v := by
  obtain ⟨b,found,steps⟩ := ops
  simp only [Parents.apart,found,Option.any_some,Bool.and_eq_true] at safe
  obtain ⟨left,init,rest⟩ := splitSteps (n := lo) steps
  obtain ⟨right,selected,tail⟩ := splitSteps (n := len) rest
  specialize read left (locals_kept init safe.1)
  simp only [readPart,found,Option.bind_eq_bind,Option.bind_some,selected,pure,
    Option.some.injEq] at read
  exact ((locals_kept tail safe.2).slot_eq List.mem_cons_self).trans read

def keyWords (num width : Nat) : List ProfileWord := [⟨2,0,num⟩,⟨2,1,width⟩]

def profileSlot (solo : Bool) := if solo then 122 else 240

theorem query_profile
    (ops : Locals (endpointMethod solo) (queryBlock solo) mem after)
    (src₀ : StageInput mem 411) (record : mem (.allocation 411) = parameterRecord ptr) :
    after (.localSlot (profileSlot solo)) = rolePointer ptr 2 := by
  apply load_part (lo := if solo then 7 else 10) (len := 2) (src := 2) ops
    (by cases solo <;> decide +kernel)
  intro m saved
  rw [←overwrite ((saved.slot_eq List.mem_cons_self).trans src₀),
    ←allocated_value ((saved.allocations _).trans record)]
  cases solo <;> rfl

structure QueryProfile (mem : Heap) (ptr : Addr) (num width : Nat) : Prop where
  outer : OuterRef ptr
  vars : (geometryWord ptr 0).load mem = some (.bits num)
  columns : (geometryWord ptr 1).load mem = some (.bits width)

theorem QueryProfile.kept (data : QueryProfile mem ptr num width)
    (held : SavedSlots keep mem after) : QueryProfile after ptr num width :=
  ⟨data.outer,(held.load (a₀ := geometryWord ptr 0) data.outer).trans data.vars,
    (held.load (a₀ := geometryWord ptr 1) data.outer).trans data.columns⟩

theorem QueryProfile.enter (data : QueryProfile mem ptr num width)
    (copy : ambient k mem after) :
    QueryProfile after (migrate push ptr) num width :=
  ⟨Parents.outer_push _,copy.load (a₀ := geometryWord ptr 0) data.outer data.vars,
    copy.load (a₀ := geometryWord ptr 1) data.outer data.columns⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
