module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrIssueRow

@[expose] public section
/-! Retain the selected request and the actual mutable and shared arguments prepared for bind. -/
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

structure IssuePrepared (ver : Entry) (job : IssueArgs) (idx : Nat) (m : Heap) : Prop
    extends Issuing ver job idx m where
  txArg : m (.localSlot 27) = allocated job.tx
  helperArg : m (.localSlot 30) = .pointer job.helper none

theorem Issuing.prepare (st : Issuing ver job idx mem) (calls : IssueCalls lib ver)
    (step : Transition lib (issueFor ver) 13 mem after) :
    IssuePrepared ver job idx after := by
  have safe := (calls.guard₀ 13).restrict (keep := 27::30::issueRow) (by decide)
  obtain ⟨m,ops,held⟩ := safe.exit calls.binder.clean step (by cases ver <;> rfl)
  have stable := ops.kept (keep := issueRow) (by cases ver <;> rfl)
  refine ⟨st.kept (stable.trans (held.thin (by decide))),?_,?_⟩
  · rw [held.slot_eq (by decide)]
    apply ops.extract (lo := 8) (len := 1) st.transcript (by cases ver <;> rfl)
    intro _ read
    rw [←overwrite read]
    cases ver <;> rfl
  rw [held.slot_eq (by decide)]
  apply ops.extract (lo := 14) (len := 1) st.helper.arg (by cases ver <;> rfl)
  intro _ read
  rw [←overwrite read]
  cases ver <;> rfl

theorem IssueIndex.prepare (st : IssueIndex ver job idx mem) (calls : IssueCalls lib ver)
    (run : AcceptsFrom lib (issueFor ver) post 4 mem) :
    ∃ m, IssuePrepared ver job idx m ∧ AcceptsFrom lib (issueFor ver) post 15 m := by
  have rej := issue_errors ver calls.binder.clean
  obtain ⟨_,step₁,t₁⟩ := rej.edge (k := 7) run (by cases ver <;> decide +kernel)
  obtain ⟨_,step₂,t₂⟩ := rej.edge (k := 11) t₁ (by cases ver <;> decide +kernel)
  obtain ⟨_,step₃,t₃⟩ := rej.edge (k := 13) t₂ (by cases ver <;> decide +kernel)
  obtain ⟨_,step₄,t₄⟩ := rej.edge (k := 15) t₃ (by cases ver <;> decide +kernel)
  obtain ⟨next,pos⟩ := st.bound calls step₁.transition
  have live := next.select_row calls pos step₂.transition
  have safe := unchanged_import step₃.transition calls.binder.clean
    ((calls.guard₀ 11).restrict (keep := issueRow) (by decide)) (by cases ver <;> rfl)
  exact ⟨_,(live.kept safe).prepare calls step₄.transition,t₄⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
