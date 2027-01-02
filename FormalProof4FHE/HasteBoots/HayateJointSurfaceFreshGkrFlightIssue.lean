module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrIssueReturn

@[expose] public section
/-! The preflight prefix preserves both shared roots through the call to issue_requests. -/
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

def flightPrefix := [0,2,4,7,11,13,15,17,19,21,23]

theorem flight_preserves (ver : Entry) :
    leadsTo (preflightFor ver) preflightErrors 27 flightPrefix = true ∧
      flightPrefix.all (plainBlock flightSlots (preflightFor ver)) = true := by
  cases ver <;> decide +kernel

theorem IssueInput.before_issue (input : IssueInput ver job origin) (calls : IssueCalls lib ver)
    (cost : CostContract lib radix)
    (walk : Walk lib (preflightFor ver) flightPrefix origin mem) : IssueInput ver job mem := by
  have root : atRow 4 job.cell origin := by rw [atRow,input.view]; rfl
  have active : preflightFor ver ∈ costFrames := by cases ver <;> decide
  have inside (j : Nat) (h : j ∈ flightPrefix) : preflightPath.contains j = true :=
    List.all_eq_true.mp (show flightPrefix.all preflightPath.contains = true by decide) _ h
  apply input.held _ _ (input.degree.walk calls.binder.boundary (by cases ver <;> decide) walk)
  · refine row_walk walk calls.binder.clean root (by decide) ?_ (flight_preserves ver).2
    intro j h
    apply cost.row active
    have ok := inside j h
    cases ver <;> simp only [preflightFor,costWatches,ok] <;>
      exact List.mem_cons_of_mem _ List.mem_cons_self
  refine row_walk walk calls.binder.clean input.helper.root (by decide) ?_ (flight_preserves ver).2
  intro j h
  apply cost.row active
  have ok := inside j h
  cases ver <;> simp only [preflightFor,costWatches,ok] <;>
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

def IssueArgs.pushed (job : IssueArgs) : IssueArgs :=
  ⟨2*job.tx+1,2*job.cell+1,migrate push job.helper,2*job.root+1,job.depth,job.requests⟩

theorem IssueArgs.Valid.pushed (ok : job.Valid) : job.pushed.Valid := by
  have a := ok.data
  have b := ok.params
  exact ⟨by simp only [IssueArgs.pushed]; omega,by simp only [IssueArgs.pushed]; omega,
    ok.small,ok.positive,ok.short,ok.one⟩

theorem IssueInput.sent (input : IssueInput ver job mem)
    (stable : value push (.vector job.requests) = .vector job.requests)
    (call : InnerCall lib (preflightFor ver) 27 (issueFor ver) 0 mem after x y ev inner) :
    IssueInput ver job.pushed (enter (issueFor ver) ev.taken ev.request.values) := by
  obtain ⟨_,_,frame⟩ := call.frame
  obtain ⟨m,prep⟩ := call.prepared
  have saved := prep.saved flightSlots (by cases ver <;> rfl)
  have next : m (.localSlot 34) = allocated job.tx :=
    prep.ops.extract (lo := 7) (len := 1) input.transcript (by cases ver <;> rfl)
      (fun _ h => by rw [←overwrite h]; cases ver <;> rfl)
  have helper : m (.localSlot 35) = .pointer job.helper none :=
    prep.ops.extract (lo := 9) (len := 1) input.helper.arg (by cases ver <;> rfl)
      (fun _ h => by rw [←overwrite h]; cases ver <;> rfl)
  have slice := prep.ops.slice (lo := 13) (dst := 37) (a := 29056) (b := 19642) (c := 533)
    (e := 57157) input.view (by cases ver <;> rfl) (by cases ver <;> rfl)
  have passedArg := prep.argument frame.size (n := 1) (d := 35) (by cases ver <;> rfl)
  rw [helper] at passedArg
  refine ⟨(prep.argument frame.size (n := 0) (d := 34) (by cases ver <;> rfl)).trans
    (congrArg (value push) next),input.helper.sent (saved.thin (by decide)) passedArg,
    (prep.argument frame.size (n := 3) (d := 37) (by cases ver <;> rfl)).trans
    (congrArg (value push) slice),?_,(input.degree.saved saved).entered _ _⟩
  have eq := mirror (issueFor ver) ev.taken ev.request.values (.allocation job.cell)
  rw [saved.allocations,input.table,stable] at eq
  exact eq

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
