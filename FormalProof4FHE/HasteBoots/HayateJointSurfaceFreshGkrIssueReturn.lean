module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrIssueIncrement

@[expose] public section
/-! Recover the complete preflight return for all positive, word-sized request vectors with one trial each. -/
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

theorem IssueState.finished (st : IssueState ver job job.requests.length mem)
    (calls : IssueCalls lib ver) (ok : job.Valid)
    (run : AcceptsFrom lib (issueFor ver) post 5 mem) :
    post (.localSlot 0) = preflightResult job.depth job.requests.length := by
  have rej := issue_errors ver calls.binder.clean
  obtain ⟨_,step,done⟩ := rej.edge (k := 9) run (by cases ver <;> decide +kernel)
  have wire : Wired (issueFor ver) 5 mem [activePair job.depth] [6] := by
    rw [←overwrite (st.pair ok.positive)]
    cases ver <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨save,paired⟩ := calls.geometry.wired (d := 67) (fn := 2524) (val := geometryPair job.depth)
    step.transition (by cases ver <;> rfl) wire (by decide) (by intros; rfl)
  have count := (save.slot_eq (by decide)).trans st.count
  apply fixed_step (test := fun m => m (.localSlot 0) = preflightResult job.depth job.requests.length)
    (done.terminal rej.top (by cases ver <;> decide +kernel))
  intro _ _ _
  rw [←overwrite paired,←overwrite count]
  cases ver <;> exact ⟨_,_,rfl,rfl⟩

theorem IssueCalls.loop (calls : IssueCalls lib ver) (ok : job.Valid)
    (st : IssueState ver job idx mem) (remaining : Nat)
    (total : idx + remaining = job.requests.length)
    (run : AcceptsFrom lib (issueFor ver) post 1 mem) :
    post (.localSlot 0) = preflightResult job.depth job.requests.length := by
  induction remaining generalizing idx mem with
  | zero =>
    have eq : idx = job.requests.length := by omega
    subst idx
    have rej := issue_errors ver calls.binder.clean
    obtain ⟨_,step,run⟩ := rej.edge (k := 3) run (by cases ver <;> decide +kernel)
    obtain ⟨live,pos,len⟩ := st.length calls ok step.transition
    obtain ⟨_,live,run⟩ := live.guard ok (le_refl _) pos len run
    rw [ite_eq_right (Nat.lt_irrefl _)] at run
    exact live.finished calls ok run
  | succ remaining ih =>
    have lt : idx < job.requests.length := by omega
    have rej := issue_errors ver calls.binder.clean
    obtain ⟨_,step,run⟩ := rej.edge (k := 3) run (by cases ver <;> decide +kernel)
    obtain ⟨live,pos,len⟩ := st.length calls ok step.transition
    obtain ⟨_,live,run⟩ := live.guard ok lt.le pos len run
    rw [ite_eq_left lt] at run
    obtain ⟨_,ready,run⟩ := live.toIssueIndex.prepare calls run
    obtain ⟨_,paired,run⟩ := ready.issued calls ok run
    obtain ⟨_,next,run⟩ := paired.next calls ok lt run
    exact ih next (by omega) run

theorem IssueCalls.result (calls : IssueCalls lib ver) (ok : job.Valid)
    (input : IssueInput ver job origin)
    (run : AcceptsFrom lib (issueFor ver) post 0 origin) :
    post (.localSlot 0) = preflightResult job.depth job.requests.length := by
  have rej := issue_errors ver calls.binder.clean
  obtain ⟨_,step,run⟩ := rej.edge (k := 1) run (by cases ver <;> decide +kernel)
  exact calls.loop ok (input.init step.transition) job.requests.length (by omega) run

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
