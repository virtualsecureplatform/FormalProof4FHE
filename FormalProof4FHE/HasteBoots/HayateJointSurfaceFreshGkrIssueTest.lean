module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrIssueKeep

@[expose] public section
/-! Recover both sides of the Rust request-loop test and its actual branch on every iteration. -/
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

theorem IssueState.length (st : IssueState ver job idx mem)
    (calls : IssueCalls lib ver) (ok : job.Valid) (step : Transition lib (issueFor ver) 1 mem after) :
    IssueState ver job idx after ∧ after (.localSlot 9) = .bits idx ∧
      after (.localSlot 10) = .bits job.requests.length := by
  obtain ⟨m,ev,call⟩ := pure_step (d := 10) (fn := 1335) step calls.length
    (by cases ver <;> rfl)
  have view : m (.localSlot 11) = endView job.base job.requests :=
    call.ops.slice (lo := 5) (a := 29056) (b := 19642) (c := 533) (e := 66669)
      st.view (by cases ver <;> rfl) (by cases ver <;> rfl)
  have arg := (call.moved 0 11 (by cases ver <;> rfl)).trans (congrArg some view)
  have len : after (.localSlot 10) = .bits job.requests.length := by
    have read := call.answer
    unfold issueLength at read
    split at read <;> try contradiction
    rename_i p size vals
    rw [vals] at arg
    have eq : size = job.requests.length := Option.some.inj (Datum.pointer.inj
      (Option.some.inj arg)).2
    subst size
    rw [ite_eq_left ok.short] at read
    exact call.stored.trans (Option.some.inj read.symm)
  have save := call.kept (keep := 5::issueBase) (by cases ver <;> rfl) (by decide)
  obtain ⟨_,ops,held⟩ := ImportAt.exit (keep := [9]) calls.length.imports
    calls.binder.clean step (by cases ver <;> rfl)
  have pos := ops.extract (dst := 9) (lo := 2) (len := 1) (val := .bits idx) st.index
    (by cases ver <;> rfl) (by intro _ h; rw [←overwrite h]; cases ver <;> rfl)
  exact ⟨st.kept save,(held.slot_eq (by decide)).trans pos,len⟩

theorem IssueState.guard (st : IssueState ver job idx mem)
    (ok : job.Valid) (le : idx ≤ job.requests.length)
    (pos : mem (.localSlot 9) = .bits idx) (len : mem (.localSlot 10) = .bits job.requests.length)
    (run : AcceptsFrom lib (issueFor ver) post 3 mem) :
    ∃ t, IssueState ver job idx t ∧ AcceptsFrom lib (issueFor ver) post
      (if idx < job.requests.length then 4 else 5) t := by
  obtain ⟨x,y,ran⟩ := run.resumes
  suffices ∃ t, IssueState ver job idx t ∧ Resumes lib (issueFor ver) post y
      (some (if idx < job.requests.length then 4 else 5)) t x by
    obtain ⟨_,live,rest⟩ := this
    exact ⟨_,live,run.ok,_,_,rest⟩
  apply ran.local_exit (check := fun m => SavedSlots (5::issueBase) mem m ∧
    m (.localSlot 8) = .bits (Visitor.ltWord idx job.requests.length)) (by cases ver <;> rfl)
  · rw [←overwrite pos,←overwrite len]
    cases ver <;> exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  rintro m ⟨keep,bit⟩
  simp only [Visitor.ltWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (le.trans_lt ok.short),
    Nat.mod_eq_of_lt ok.short] at bit
  suffices ∃ m', runExit lib (issueFor ver) 3 m =
      some (some (if idx < job.requests.length then 4 else 5),m') ∧
        SavedSlots (5::issueBase) m m' by
    obtain ⟨_,hit,save⟩ := this
    exact ⟨_,hit,st.kept (keep.trans save)⟩
  rw [←overwrite bit]
  by_cases lt : idx < job.requests.length
  · rw [ite_eq_left lt,decide_eq_true lt]
    cases ver <;> exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  rw [ite_eq_right lt,decide_eq_false lt]
  cases ver <;> exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
