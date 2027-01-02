module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrFlightIssue

@[expose] public section
/-! Derive the full preflight result from a passing direct or stacked Rust frame. -/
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

theorem IssueCalls.preflight (calls : IssueCalls lib ver) (cost : CostContract lib radix)
    (ok : job.Valid) (input : IssueInput ver job origin)
    (stable : value push (.vector job.requests) = .vector job.requests)
    (run : AcceptsFrom lib (preflightFor ver) post 0 origin) :
    post (.localSlot 0) = preflightResult job.depth job.requests.length := by
  have rej := preflight_errors ver calls.binder.clean
  obtain ⟨_,prefix₀,tail⟩ := rej.walk (pcs := flightPrefix) run (flight_preserves ver).1
  have arg := input.before_issue calls cost prefix₀
  obtain ⟨_,step,done⟩ := rej.edge (k := 29) tail (by cases ver <;> decide +kernel)
  obtain ⟨_,_,_,_,call⟩ := transition_inner (k := issueFor ver) (d := 0) step.transition
    (by cases ver <;> rfl)
  have ret := done.terminal rej.top (by cases ver <;> decide +kernel)
  have last := result_saved (pcs := [29]) (.cons ret (.nil _)) calls.binder.clean
    (by cases ver <;> rfl)
  have pass := call.passed_body (last ▸ run.ok (by cases ver <;> rfl))
  obtain ⟨_,_,frame⟩ := call.frame
  have out := calls.result ok.pushed (arg.sent stable call) (Frame.accepted_start frame pass)
  rw [last,call.value,out]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
