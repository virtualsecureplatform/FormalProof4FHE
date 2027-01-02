module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrIssueTest

@[expose] public section
/-! Identify the exact request selected by the checked Rust slice index on each successful iteration. -/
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

variable {calls : BindGeometry lib ver}

open Parents (Locals readPart)
open Loop.Wiring (front)
open Loop.Wiring.Scratch (splitSteps)
variable {job : IssueArgs}

theorem IssueIndex.bound (st : IssueIndex ver job idx mem)
    (calls : IssueCalls lib ver) (step : Transition lib (issueFor ver) 4 mem after) :
    IssueIndex ver job idx after ∧ after (.localSlot 13) = .bits idx := by
  have safe : ImportAt lib (issueFor ver) 4 false (13::issueBase) :=
    no_call_import (by cases ver <;> rfl)
  obtain ⟨m,ops,save⟩ := safe.exit calls.binder.clean step (by cases ver <;> rfl)
  have stable := ops.kept (keep := issueBase) (by cases ver <;> rfl)
  refine ⟨st.kept (stable.trans (save.thin (by decide))),?_⟩
  rw [save.slot_eq (by decide)]
  apply ops.extract (lo := 4) (len := 1) st.index (by cases ver <;> rfl)
  intro _ h
  rw [←overwrite h]
  cases ver <;> rfl

theorem IssueIndex.selected (st : IssueIndex ver job idx mem)
    (pos : mem (.localSlot 13) = .bits idx)
    (ops : Locals (issueFor ver) 7 mem after) :
    after (.localSlot 12) = .pointer (job.row idx) none := by
  obtain ⟨bb,hit,run⟩ := ops
  have borrow := entry_borrow (srcTy := 29056) (sliceTy := 19642) (elemTy := 19499)
    (md := 603) (dstTy := 57039) (dst := 12) st.view pos
  have steps : ∃ a rest, bb.body = a :: rest ∧
      MachineCode.step mem a = some (replace mem (.localSlot 12) (.pointer (job.row idx) none)) ∧
      rest.all (Loop.Wiring.Scratch.operation [12]) = true := by
    cases ver <;> cases hit <;> exact ⟨_,_,rfl,borrow,rfl⟩
  obtain ⟨a,rest,eq,op,code⟩ := steps
  rw [eq,localSteps,op,Option.bind_eq_bind,Option.bind_some] at run
  exact ((Loop.Wiring.Scratch.locals_kept run code).slot_eq List.mem_cons_self).trans
    (root_eq ..)

theorem IssueIndex.select_row (st : IssueIndex ver job idx mem) (calls : IssueCalls lib ver)
    (pos : mem (.localSlot 13) = .bits idx) (step : Transition lib (issueFor ver) 7 mem after) :
    Issuing ver job idx after := by
  have safe := (calls.guard₀ 7).restrict (keep := issueRow) (by decide)
  obtain ⟨m,ops,save⟩ := safe.exit calls.binder.clean step (by cases ver <;> rfl)
  have first := ops.kept (keep := issueBase) (by cases ver <;> rfl)
  exact ⟨st.kept (first.trans (save.thin (by decide))),
    (save.slot_eq (by decide)).trans (st.selected pos ops)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
