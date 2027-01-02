module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrIssuePair

@[expose] public section
/-! Follow either successful geometry branch and read the repetition count from the indexed request. -/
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

theorem IssuedPair.checked (st : IssuedPair ver job idx mem) (calls : IssueCalls lib ver)
    (run : AcceptsFrom lib (issueFor ver) post 23 mem) :
    ∃ t, IssuedPair ver job idx t ∧ AcceptsFrom lib (issueFor ver) post 30 t := by
  have rej := issue_errors ver calls.binder.clean
  obtain ⟨k,h,_,edge,tail⟩ := rej.next (pcs := [26,30]) run (by cases ver <;> decide +kernel)
  have save := quiet_saved (keep := pairKeep) edge.transition calls.binder.clean
    (by cases ver <;> rfl) (by cases ver <;> rfl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · obtain ⟨_,w,r⟩ := rej.walk (pcs := [26,29,34]) (dst := 30) tail
      (by cases ver <;> decide +kernel)
    exact ⟨_,(st.kept save).kept (calls.stable (by decide) w (by cases ver <;> rfl)),r⟩
  exact ⟨_,st.kept save,tail⟩

def IssueArgs.config (job : IssueArgs) (idx : Nat) :=
  (job.row idx).field (.adt 310 none) 0

theorem IssuedPair.counted (st : IssuedPair ver job idx mem)
    (calls : IssueCalls lib ver) (ok : job.Valid) (lt : idx < job.requests.length)
    (trn : Transition lib (issueFor ver) 30 mem after) :
    IssueIndex ver job idx after ∧ after (.localSlot 5) = activePair job.depth ∧
      after (.localSlot 55) = .bits 1 := by
  have wire : Wired (issueFor ver) 30 mem [.pointer (job.config idx) none] issueBase := by
    rw [←overwrite st.depth,←overwrite st.width,←overwrite st.selected]
    cases ver <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have read : ∀ m, SavedSlots issueBase mem m →
      repeatCount m [.pointer (job.config idx) none] = some (.bits 1) := by
    intro m held
    obtain ⟨k,rs,slots,request⟩ := ok.one idx lt
    have data₀ : job.base.load m = some (.vector job.requests) := by
      rw [IssueArgs.base,Addr.load,held.allocations,st.table]
      rfl
    have cfg : (job.config idx).load m = some (configData k rs 1) := by
      rw [IssueArgs.config,Addr.load,IssueArgs.row,slice_entry_load data₀,request]
      rfl
    simp only [repeatCount,inspectShared,borrowOne,cfg,Option.bind_eq_bind,Option.bind_some]
    rfl
  obtain ⟨save,one⟩ := calls.count.wired (d := 55) (fn := 2514) trn (by cases ver <;> rfl)
    wire (by decide) read
  obtain ⟨m,ev,call⟩ := pure_step (d := 55) (fn := 2514) trn calls.count (by cases ver <;> rfl)
  refine ⟨st.toIssueIndex.kept save,?_,one⟩
  rw [(call.after_locals (keep := [5]) (by cases ver <;> rfl) (by decide)).slot_eq (by decide)]
  obtain ⟨_,hit,ops⟩ := call.ops
  have eq : ∃ m', runLocals (issueFor ver) 30 mem = some m' ∧
      m' (.localSlot 5) = activePair job.depth := by
    rw [←overwrite st.depth,←overwrite st.width,←overwrite st.selected]
    cases ver <;> exact ⟨_,rfl,rfl⟩
  obtain ⟨_,same,ret⟩ := eq
  rw [runLocals,hit,Option.bind_some,ops] at same
  cases same
  exact ret

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
