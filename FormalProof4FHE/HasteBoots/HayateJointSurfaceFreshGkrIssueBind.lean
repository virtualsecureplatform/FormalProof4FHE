module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrIssuePrepare

@[expose] public section
/-! Connect a successful nested bind and its mutable transcript writeback to one request iteration. -/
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

theorem InnerCall.value (call : InnerCall lib i j k d mem after x y ev inner) :
    after (.localSlot d) = value pop (inner (.localSlot 0)) := by
  obtain ⟨_,_,frame⟩ := call.frame
  have stored := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  rw [call.stored,stored,HayateRustUllbcRelocate.back]

theorem IssuePrepared.bound (st : IssuePrepared ver job idx mem)
    (calls : IssueCalls lib ver) (ok : job.Valid)
    (call : InnerCall lib (issueFor ver) 15 (bindFor ver) 26 mem after x y ev inner)
    (passed₀ : passed (bindFor ver) inner) :
    Issuing ver job idx after ∧ after (.localSlot 26) = bindResult job.depth := by
  obtain ⟨_,_,frame⟩ := call.frame
  obtain ⟨m,prep⟩ := call.prepared
  have saved := prep.saved issueRow (by cases ver <;> rfl)
  have live := prep.ops.kept (keep := [27,30]) (by cases ver <;> rfl)
  have receiver : ev.request.values[0]? = some (allocated job.tx) := by
    rw [prep.moved 0 27 (by cases ver <;> rfl),live.slot_eq (by decide),st.txArg]
  have passedArg := prep.argument frame.size (n := 2) (d := 30) (by cases ver <;> rfl)
  rw [live.slot_eq (by decide),st.helperArg] at passedArg
  have helper := st.helper.sent (saved.thin (by decide)) passedArg
  have degree := (st.degree.saved saved).entered (bindFor ver) ev.request.values
  have result := calls.binder.result helper degree ok.small (Frame.accepted_start frame passed₀)
  have written₀ := call.writer (by cases ver <;> rfl) receiver saved (by decide)
  refine ⟨st.toIssuing.across ok written₀,?_⟩
  rw [call.value,result]
  rfl

set_option maxRecDepth 135000 in
theorem issue_tag (branch : Transition lib (issueFor ver) 18 mem m)
    (edge : OnEdge lib (issueFor ver) 19 20 m after) :
    tagOrBits (mem (.localSlot 26)) = some 0 := by
  apply normal_after_try (d := 25) (l := 21) branch edge (by cases ver <;> decide +kernel)
    (by decide) (by cases ver <;> rfl)
  intro _ _ _ _ _ _
  cases ver <;> exact ⟨_,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
