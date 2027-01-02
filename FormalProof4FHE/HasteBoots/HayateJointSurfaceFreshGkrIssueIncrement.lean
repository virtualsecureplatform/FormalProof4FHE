module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrIssueAdvance

@[expose] public section
/-! Show that a successful issue iteration advances both Rust counters without wrapping. -/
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

theorem issue_increment_both (ops : Locals (issueFor ver) 39 mem after)
    (st : IssueIndex ver job idx mem) (one : mem (.localSlot 55) = .bits 1)
    (fit : idx+1 < 2^64) :
    after (.localSlot 6) = .bits (idx+1) ∧ after (.localSlot 7) = .bits (idx+1) := by
  obtain ⟨_,hit,run⟩ := ops
  have both : ∃ m, runLocals (issueFor ver) 39 mem = some m ∧
      m (.localSlot 6) = .bits (idx+1) ∧ m (.localSlot 7) = .bits (idx+1) := by
    rw [←Visitor.bump_eq fit,←overwrite st.count,←overwrite st.index,←overwrite one]
    cases ver <;> exact ⟨_,rfl,rfl,rfl⟩
  obtain ⟨_,eq,ret⟩ := both
  rw [runLocals,hit,Option.bind_some,run] at eq
  cases eq
  exact ret

theorem IssueIndex.incremented (st : IssueIndex ver job idx mem) (calls : IssueCalls lib ver)
    (pair : mem (.localSlot 5) = activePair job.depth) (one : mem (.localSlot 55) = .bits 1)
    (fit : idx+1 < 2^64) (step : Transition lib (issueFor ver) 39 mem after) :
    IssueState ver job (idx+1) after := by
  have safe := (calls.guard₀ 39).restrict (keep := 5::issueBase) (by decide)
  obtain ⟨_,ops,held⟩ := safe.exit calls.binder.clean step (by cases ver <;> rfl)
  have save := (ops.kept (keep := 5::flightSlots) (by cases ver <;> rfl)).trans
    (held.thin (by decide))
  obtain ⟨a,b⟩ := issue_increment_both ops st one fit
  exact ⟨⟨st.toIssueInput.kept (save.thin (by decide)),
    (held.slot_eq (by decide)).trans a,(held.slot_eq (by decide)).trans b⟩,
    fun _ => (save.slot_eq (by decide)).trans pair⟩

theorem IssuedPair.next (st : IssuedPair ver job idx mem) (calls : IssueCalls lib ver)
    (ok : job.Valid) (lt : idx < job.requests.length)
    (run : AcceptsFrom lib (issueFor ver) post 23 mem) :
    ∃ t, IssueState ver job (idx+1) t ∧ AcceptsFrom lib (issueFor ver) post 1 t := by
  have rej := issue_errors ver calls.binder.clean
  obtain ⟨_,pair,r⟩ := st.checked calls run
  obtain ⟨_,arg,a⟩ := rej.edge (k := 35) r (by cases ver <;> decide +kernel)
  obtain ⟨_,guard,b⟩ := rej.edge (k := 39) a (by cases ver <;> decide +kernel)
  obtain ⟨_,add,c⟩ := rej.edge (k := 42) b (by cases ver <;> decide +kernel)
  obtain ⟨_,jump,d⟩ := rej.edge (k := 1) c (by cases ver <;> decide +kernel)
  obtain ⟨live,packed,one⟩ := pair.counted calls ok lt arg.transition
  have saved := quiet_saved (keep := 55::5::issueBase) guard.transition calls.binder.clean
    (by cases ver <;> rfl) (by cases ver <;> rfl)
  have advanced := (live.kept (saved.thin (by decide))).incremented calls
    ((saved.slot_eq (by decide)).trans packed) ((saved.slot_eq (by decide)).trans one)
    (Nat.lt_of_le_of_lt lt ok.short) add.transition
  exact ⟨_,advanced.kept (quiet_saved jump.transition calls.binder.clean
    (by cases ver <;> rfl) (by cases ver <;> rfl)),d⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
