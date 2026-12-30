module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedFrame

@[expose] public section
/-!
# Identify local writes, hash receipts and the relocated argument
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedResponses

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Address Root)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcDriver (Handler Receipt Next block invoke answer call run)
open HayateRustUllbcCall (Service Request Reply prepare)
open HayateRustUllbcExit (Dispose leave checked)
open HayateRustUllbcHashState (Bytes Output encode digest owner update Read)
open HayateRustUllbcHashCall (executed)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcLocalLibrary (Local library local_call replay)
open HayateRustUllbcTableServices (helpers)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write replace store load_store root_eq)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcRelocate (value address push map_eq)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcFixedServices
open HayateRustUllbcFixedCalls (raw site calls request response answering)
open HayateRustUllbcFixedSteps (next dst Ran shape called moves)
open HayateRustUllbcEffects (Path Change follow destination)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcFixedVisible (Visible Encoded visible live_value)
open HayateRustUllbcEffects (local_unchanged)
open HayateRustUllbcFixedDrops (Owned result_owned vector_owned)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcFixedFrame (Frame Captured Ready Start Retry Written ptr view zeros rootAt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n t u l fuel gas depth : Nat}
    {mem after post out base cur changed : Heap} {r : Next S} {s s' : S}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {h env : Handler S} {read : Read} {p : Local} {orders : Order S} {cleanup : Dispose}
    {lib : Imports S} {eval : HayateRustUllbcTableServices.Eval}
    {ev : Option Receipt} {vs xs : List Datum} {v y : Datum} {a b : Address}
    {msg data : Bytes} {pc : Option Nat}
variable {codec : Codec} {buf : Buffers} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {changes : List Change} {path : Path} {root : Root} {form : HayateRustUllbc.Field}
variable {n₀ d₀ : Nat} {bytes words : Bytes} {z : Output}
theorem local_write {place : Place}
    (dst : place.direct = some d) (wrote : write mem place v = some out) :
    out = replace mem (.localSlot d) v := by
  cases place <;> try contradiction
  cases dst
  cases wrote
  rfl

theorem replied (sel : Selected i) (loc : j ∈ calls)
    (ran : Ran codec eval p orders read env cleanup fuel depth i j mem s r)
    (moved : moves i j mem = some (request i j vs,after)) :
    ∃ ans changed, response codec p read s i j after vs = some (ans,r.state) ∧
      effects after vs ans.changes = some changed ∧
      r.heap = replace changed (.localSlot (dst j)) ans.value ∧
      r.pc = some (next j) ∧ r.receipt = some ⟨after,request i j vs,ans⟩ := by
  obtain ⟨reply,changed,got,eff,wrote,pos,event⟩ := called sel loc ran moved
  exact ⟨reply,changed,got,eff,local_write (shape sel loc).2.2 wrote,pos,event⟩

theorem assigned_result (sel : Selected i) (loc : j ∈ calls)
    (ran : Ran codec eval p orders read env cleanup fuel depth i j mem s r)
    (moved : moves i j mem = some (request i j vs,after))
    (handled : response codec p read s i j after vs = some (ans,s))
    (used : effects after vs ans.changes = some changed) :
    r.heap = replace changed (.localSlot (dst j)) ans.value ∧
    r.pc = some (next j) ∧ r.receipt = some ⟨after,request i j vs,ans⟩ := by
  obtain ⟨reply,post,got,eff,ok⟩ := replied sel loc ran moved
  rw [handled] at got
  cases (Prod.mk.inj (Option.some.inj got)).1
  cases Option.some.inj (used.symm.trans eff)
  exact ok

theorem plain (sel : Selected i) (loc : j ∈ calls)
    (ran : Ran codec eval p orders read env cleanup fuel depth i j mem s r)
    (moved : moves i j mem = some (request i j vs,after))
    (handled : response codec p read s i j after vs = some (⟨v,[]⟩,s)) :
    r.heap = replace after (.localSlot (dst j)) v ∧ r.pc = some (next j) :=
  ⟨(assigned_result sel loc ran moved handled (changed := after) rfl).1,
    (assigned_result sel loc ran moved handled (changed := after) rfl).2.1⟩

theorem enabled (sel : Selected i) : HayateRustUllbcFixedServices.methods.contains i = true := by
  rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem initial (sel : Selected i) :
    Frame base a buf read (some 0) (enter i base [.pointer a none]) := by
  refine .start ⟨visible (mirror i base _),?_⟩
  have arity : [Datum.pointer a none].length = (sourceBody i).arity := by
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact HayateRustUllbcMirror.argument (k := 0) (v := .pointer a none) arity rfl

/-- A receipt witnesses the actual response to the moved request
    and the memory in which it ran. -/
def Recorded (r : Next S) (i j : Nat) (vs : List Datum) (ans : Reply) :=
  ∃ after, r.receipt = some ⟨after,request i j vs,ans⟩

def marked (i j : Nat) (buf : Buffers) (read : Read) (r : Next S) : Prop :=
  match j with
  | 0 => Recorded r i 0 [] ⟨owner .shake [],[]⟩
  | 12 | 21 => ∃ msg d, Captured buf msg ∧
      Recorded r i j [ptr 3,view d msg.length] (update .shake msg (.tuple []))
  | 19 => ∃ msg, Captured buf msg ∧
      Recorded r i 19 [ptr 3] (update .shake [] (digest (read .shake msg)))
  | _ => True

def Advanced (base : Heap) (a : Address) (buf : Buffers) (read : Read)
    (i j : Nat) (r : Next S) := Frame base a buf read r.pc r.heap ∧ marked i j buf read r

def afterMoves (j : Nat) (mem : Heap) := ((moves 152 j mem).map Prod.snd).getD mem
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedResponses
