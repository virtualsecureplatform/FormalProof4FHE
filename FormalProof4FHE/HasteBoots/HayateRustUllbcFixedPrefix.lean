module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedStack

@[expose] public section
/-!
# Resolve the Rust result tag and check the prefix bounds
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedPrefix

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
open HayateRustUllbcFixedResponses (replied assigned_result plain enabled Recorded marked Advanced afterMoves)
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
def tested (len : Option Nat) (mem : Heap) :=
  edit mem [(11,.vacant),(8,.vacant),(7,.vacant),(12,.bits (if len.isSome then 0 else 1)),(12,.vacant)]

def fork : Option Nat → Nat
  | some _ => 9
  | none => 10

theorem test (sel : Selected i) (h : Written base a buf mem len data)
    (ran : Ran codec eval p orders read env cleanup fuel depth i 8 mem s r) :
    Advanced base a buf read i 8 r := by
  let m := replace mem (.localSlot 6) (lengthResult len)
  have eq : r = ⟨some (fork len),tested len m,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite h.six]
    dsimp only [m]
    cases len <;> rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have vis : Visible base (tested len m) := by
    apply h.vis.change
    intro q
    cases q <;> rfl
  have w : Written base a buf (tested len m) len data :=
    ⟨⟨⟨vis,h.one⟩,h.three,h.four⟩,h.two,rfl,h.got,h.size⟩
  refine ⟨?_,trivial⟩
  rw [eq]
  cases len with
  | none => exact Frame.error w
  | some n => exact Frame.prefix w
def rangeArgs (n : Nat) := [ptr 2,Datum.data 616 none [.bits n]]

theorem index (sel : Selected i) (h : Written base a buf mem (some n) data)
    (ran : Ran codec eval p orders read env cleanup fuel depth i 9 mem s r) :
    Advanced base a buf read i 9 r := by
  let m := afterMoves 9 (replace mem (.localSlot 6) (lengthResult (some n)))
  have moved : moves i 9 mem = some (request i 9 (rangeArgs n),m) := by
    conv => lhs; rw [← overwrite h.six]
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨ans,changed,got,eff,heap,pos,_⟩ := replied sel (by decide +kernel) ran moved
  simp only [response,service,enabled sel,ite_true,request,HayateRustUllbcFixedCalls.decl,
    rangeArgs,ptr,range] at got
  split at got <;> try contradiction
  rename_i fits
  cases (Prod.mk.inj (Option.some.inj got)).1
  cases eff
  have vis : Visible base m := by
    apply h.vis.change
    intro q
    cases q <;> rfl
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  exact Frame.slice (data := data)
    ⟨⟨⟨vis.write _ _,h.one⟩,h.three,h.four⟩,h.two,rfl,h.got,h.size⟩ fits rfl rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedPrefix
