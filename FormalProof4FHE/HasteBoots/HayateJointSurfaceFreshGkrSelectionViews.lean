module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSelection

@[expose] public section
/-! Prepare the borrowed broadcast matrices and raw source table for the selected claims. -/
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

variable {coins trials pt cur scs : List Datum} {oracle₀ : PureFn}

open Parents (localPointer)
variable {data : Datum} {aux₀ : Nat}

variable {ops₀ : LeafOperations}
variable {pulled : LeafQuery}

variable {total : List Datum → List Datum → Nat → Option Bool} {matrix : List Datum}
    {reps : List Datum} {rep : Datum} {targets : List Datum}

variable {chooseClaims : SelectClaims}

def pulledAddr := (factorRoot 268).field (.adt 368 none) 0

theorem SelectionInput.query_view (input : SelectionInput g ℓ tx trials pt pulled mem)
    (methods : SelectMethods lib (algebraFor ver) chooseClaims)
    (trn : Transition lib (algebraFor ver) 240 mem after)
    (indices : mem (.localSlot 330) = .vector reps) :
    SavedSlots selectionKeep mem after ∧ after (.localSlot 356) = .vector reps ∧
      after (.localSlot 358) = endView pulledAddr pulled.matrices := by
  obtain ⟨m,e,call⟩ := pure_step (d := 358) (fn := 413) trn methods.point
    (by cases ver <;> rfl)
  have read : m (.localSlot 356) = .vector reps := by
    apply call.ops.extract (lo := 11) (len := 1) indices (by cases ver <;> rfl)
    intro _ live
    rw [←overwrite live]
    cases ver <;> rfl
  have ref : m (.localSlot 359) = .pointer pulledAddr none :=
    call.ops.set (idx := 16) (len := 2) (by cases ver <;> rfl) (by intro; cases ver <;> rfl)
  have arg := (call.moved 0 359 (by cases ver <;> rfl)).trans (congrArg some ref)
  have held := (call.saved selectionKeep (by cases ver <;> rfl)).slot_eq (d := 268) (by decide)
  have load : pulledAddr.load e.taken = some (.vector pulled.matrices) := by
    rw [pulledAddr,factorRoot,Addr.load,Addr.load,held,input.query]
    rfl
  have later := call.after_locals (keep := [356]) (by cases ver <;> rfl) (by decide)
  exact ⟨call.kept (by cases ver <;> rfl) (by decide),
    (later.slot_eq (by decide)).trans read,call.view_at arg load⟩

theorem SelectionInput.source_view (input : SelectionInput g ℓ tx trials pt pulled mem)
    (methods : SelectMethods lib (algebraFor ver) chooseClaims)
    (trn : Transition lib (algebraFor ver) 244 mem after)
    (view : mem (.localSlot 358) = endView pulledAddr pulled.matrices) :
    SavedSlots (356::selectionKeep) mem after ∧
      after (.localSlot 357) = endView pulledAddr pulled.matrices ∧
      after (.localSlot 362) = endView (lookupField g.proof 3) g.sources := by
  obtain ⟨m,e,call⟩ := pure_step (d := 362) (fn := 178) trn methods.sources
    (by cases ver <;> rfl)
  have read : m (.localSlot 357) = endView pulledAddr pulled.matrices :=
    call.ops.slice (lo := 0) (a := 47224) (b := 20349) (c := 533) (e := 47223)
      view (by cases ver <;> rfl) (by cases ver <;> rfl)
  have ref : m (.localSlot 363) = .pointer (lookupField g.proof 3) none := by
    apply call.ops.extract (lo := 6) (len := 2) input.proof (by cases ver <;> rfl)
    intro _ live
    rw [←overwrite live]
    cases ver <;> rfl
  have arg := (call.moved 0 363 (by cases ver <;> rfl)).trans (congrArg some ref)
  have later := call.after_locals (keep := [357]) (by cases ver <;> rfl) (by decide)
  exact ⟨call.kept (by cases ver <;> rfl) (by decide),
    (later.slot_eq (by decide)).trans read,call.outer_view arg input.sources
      (by cases ver <;> rfl)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
