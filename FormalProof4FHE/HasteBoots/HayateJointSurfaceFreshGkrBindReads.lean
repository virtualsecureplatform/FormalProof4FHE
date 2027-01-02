module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrHelper

@[expose] public section
/-! Decode the Rust usize inputs of the power-of-two test and the checked shift conversion. -/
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
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

def wordArgument (op : Nat → Datum) : PureFn := fun _ args => do
  let [.bits k] := args | none
  if k < 2^64 then some (op k) else none

def powerTest (k : Nat) := Datum.bits (HayateRustUllbcEval.power k).toNat

def narrowShift (k : Nat) :=
  if k < 2^32 then okValue 507 (.bits k)
  else Datum.data 507 (some 1) [.data 478 none []]

structure BindGeometry (lib : Imports S) (ver : Entry) : Prop where
  clean : lib.cleanup = Parents.discard
  boundary : Cells.Boundary lib
  safe : ∀ j, RowImport lib (bindFor ver) j 3 bindKeep
  power : ReadOnlyAt lib (bindFor ver) 18 (wordArgument powerTest)
  shift : ReadOnlyAt lib (bindFor ver) 37 (wordArgument narrowShift)
  depth : ReadOnlyAt lib (bindFor ver) 64 (helperReader ver 0)
  lanes : ReadOnlyAt lib (bindFor ver) 71 (helperReader ver 1)
  fallback : ReadOnlyAt lib (bindFor ver) 74 (helperReader ver 1)

theorem CostContract.bind_guard (cost : CostContract lib radix) (ver : Entry) (j : Nat) :
    RowImport lib (bindFor ver) j 3 bindKeep := by
  refine cost.row (by cases ver <;> decide) ?_
  cases ver <;> exact List.mem_cons_of_mem _ List.mem_cons_self

def copiesSlot (i j src dst : Nat) (m : Heap) :=
  ((source i j).bind fun b => localSteps b.body m).map
    (fun t => t (.localSlot dst)) = some (m (.localSlot src)) ∨
  (source i j).bind (fun b => localSteps b.body m) = none

theorem word_call (step : Transition lib i j mem after)
    (call : ReadOnlyAt lib i j (wordArgument op))
    (sig : producer i j = some (d,fn)) (arg : carries i j 0 dst = true)
    (copy : copiesSlot i j src dst mem) : ∃ k, Loop.Word mem src k := by
  obtain ⟨mid,ev,actual⟩ := pure_step step call sig
  have answer := actual.answer
  unfold wordArgument at answer
  split at answer <;> try contradiction
  rename_i k values
  split at answer <;> try contradiction
  have moved := actual.moved _ _ arg
  rw [values] at moved
  obtain ⟨bb,hit,run⟩ := actual.ops
  simp only [copiesSlot,hit,Option.bind_some,run,Option.map_some,Option.some.injEq,
    reduceCtorEq,or_false] at copy
  exact ⟨k,copy.symm.trans (Option.some.inj moved.symm),by assumption⟩

theorem BindGeometry.width_word (calls : BindGeometry lib ver)
    (trn : Transition lib (bindFor ver) 18 mem after) : ∃ w, Loop.Word mem 17 w := by
  apply word_call (dst := 23) (d := 22) (fn := 378) trn calls.power
    (by cases ver <;> rfl) (by cases ver <;> rfl)
  cases slot : mem (.localSlot 17) <;> rw [←overwrite slot] <;> cases ver <;>
    first | exact Or.inl rfl | exact Or.inr rfl

theorem BindGeometry.depth_word (calls : BindGeometry lib ver)
    (trn : Transition lib (bindFor ver) 37 mem after) : ∃ n, Loop.Word mem 27 n := by
  apply word_call (dst := 49) (d := 48) (fn := 764) trn calls.shift
    (by cases ver <;> rfl) (by cases ver <;> rfl)
  cases slot : mem (.localSlot 27) <;> rw [←overwrite slot] <;> cases ver <;>
    first | exact Or.inl rfl | exact Or.inr rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
