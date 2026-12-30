module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedResponses

@[expose] public section
/-!
# Construct SHAKE and the fixed-width encoder at the Rust call sites
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedSetup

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
theorem create (sel : Selected i) (h : Start base a mem)
    (ran : Ran codec eval p orders read env cleanup fuel depth i 0 mem s r) :
    Advanced base a buf read i 0 r := by
  let m := afterMoves 0 mem
  have moved : moves i 0 mem = some (request i 0 [],m) := by
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have ok : response codec p read s i 0 m [] = some (⟨owner .shake [],[]⟩,s) := rfl
  obtain ⟨heap,pos,event⟩ := assigned_result sel (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨?_,⟨m,event⟩⟩
  rw [pos,heap]
  refine Frame.init ⟨⟨h.vis.change ?_,h.one⟩,rfl,rfl⟩
  intro q
  cases q <;> rfl

theorem config (sel : Selected i) (h : Ready base a mem)
    (ran : Ran codec eval p orders read env cleanup fuel depth i 2 mem s r) :
    Advanced base a buf read i 2 r := by
  let m := afterMoves 2 mem
  have moved : moves i 2 mem = some (request i 2 [],m) := by
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have ok : response codec p read s i 2 m [] = some (⟨standard,[]⟩,s) := by
    simp only [response,service,enabled sel,ite_true]
    rfl
  obtain ⟨heap,pos⟩ := plain sel (by decide +kernel) ran moved ok
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  refine Frame.config ⟨⟨h.vis.change ?_,h.one⟩,h.two,h.three⟩ rfl
  intro q
  cases q <;> rfl

theorem configure (sel : Selected i) (h : Ready base a mem) (five : mem (.localSlot 5) = standard)
    (ran : Ran codec eval p orders read env cleanup fuel depth i 4 mem s r) :
    Advanced base a buf read i 4 r := by
  let m := afterMoves 4 (replace mem (.localSlot 5) standard)
  have moved : moves i 4 mem = some (request i 4 [standard],m) := by
    conv => lhs; rw [← overwrite five]
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have ok : response codec p read s i 4 m [standard] = some (⟨fixed,[]⟩,s) := by
    simp only [response,service,enabled sel,ite_true]
    rfl
  obtain ⟨heap,pos⟩ := plain sel (by decide +kernel) ran moved ok
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  refine Frame.encode ⟨⟨h.vis.change ?_,h.one⟩,h.two,h.three⟩ rfl
  intro q
  cases q <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedSetup
