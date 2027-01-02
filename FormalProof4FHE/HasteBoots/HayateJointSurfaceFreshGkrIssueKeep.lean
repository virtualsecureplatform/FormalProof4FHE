module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrIssueInput

@[expose] public section
/-! Prove that bind writeback can change only the parent transcript among all live input roots. -/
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

theorem IssueInput.held (st : IssueInput ver job mem)
    (data : RowKept flightSlots job.cell mem after)
    (params : RowKept flightSlots job.root mem after)
    (degree : SixthDegree after) : IssueInput ver job after :=
  ⟨(data.slot_eq (by decide)).trans st.transcript,
    st.helper.held params (by decide),
    (data.slot_eq (by decide)).trans st.view,data.cell.trans st.table,degree⟩

theorem IssueInput.kept (st : IssueInput ver job mem)
    (save : SavedSlots flightSlots mem after) : IssueInput ver job after :=
  st.held (row_kept save) (row_kept save) (st.degree.saved save)

theorem IssueIndex.kept (st : IssueIndex ver job idx mem)
    (save : SavedSlots issueBase mem after) : IssueIndex ver job idx after :=
  ⟨st.toIssueInput.kept (save.thin (by decide)),
    (save.slot_eq (by decide)).trans st.count,(save.slot_eq (by decide)).trans st.index⟩

theorem IssueState.kept (st : IssueState ver job idx mem)
    (save : SavedSlots (5::issueBase) mem after) : IssueState ver job idx after :=
  ⟨st.toIssueIndex.kept (save.thin (by decide)),
    fun h => (save.slot_eq (by decide)).trans (st.pair h)⟩

theorem Issuing.kept (st : Issuing ver job idx mem)
    (save : SavedSlots issueRow mem after) : Issuing ver job idx after :=
  ⟨st.toIssueIndex.kept (save.thin (by decide)),(save.slot_eq (by decide)).trans st.selected⟩

theorem Issuing.across (st : Issuing ver job idx mem) (ok : job.Valid)
    (save : Across job.tx issueRow mem after) : Issuing ver job idx after := by
  have degree : SixthDegree after := by
    obtain ⟨_,held⟩ := save
    intro n seen
    rw [held.globals] at seen
    exact st.degree n seen
  have roots := save.thin (other₀ := flightSlots) (by decide)
  exact ⟨⟨st.toIssueInput.held (roots.row ok.data) (roots.row ok.params) degree,
    (save.slot_eq (by decide)).trans st.count,(save.slot_eq (by decide)).trans st.index⟩,
    (save.slot_eq (by decide)).trans st.selected⟩

theorem IssueCalls.stable (calls : IssueCalls lib ver) (sub : keep.all issueKeep.contains = true)
    (trace : Walk lib (issueFor ver) pcs mem after)
    (clear : pcs.all (plainBlock keep (issueFor ver)) = true) :
    SavedSlots keep mem after :=
  stable_walk trace calls.binder.clean (fun j _ => (calls.guard₀ j).restrict sub) clear

theorem IssueInput.init (input : IssueInput ver job mem)
    (trn : Transition lib (issueFor ver) 0 mem after) : IssueState ver job 0 after := by
  have ret : SavedSlots flightSlots mem after ∧ after (.localSlot 6) = .bits 0 ∧
      after (.localSlot 7) = .bits 0 := by
    apply fixed_step (test := fun m => SavedSlots flightSlots mem m ∧
      m (.localSlot 6) = .bits 0 ∧ m (.localSlot 7) = .bits 0) trn
    intro _ _ _
    cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl⟩
  exact ⟨⟨input.kept ret.1,ret.2.1,ret.2.2⟩,by omega⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
