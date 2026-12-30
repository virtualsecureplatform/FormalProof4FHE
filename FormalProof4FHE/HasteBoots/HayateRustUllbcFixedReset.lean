module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedDestructors

@[expose] public section
/-!
# Join both paths, reset SHAKE and return the resulting digest
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedReset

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
open HayateRustUllbcFixedBorrows (stack_moves vec_moves fast slow cleared)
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
theorem joined (sel : Selected i) (loc : j = 17 ∨ j = 25)
    (got : Captured buf msg) (three : mem (.localSlot 3) = owner .shake msg)
    (ran : Ran codec eval p orders read env cleanup fuel depth i j mem s r) :
    Advanced base a buf read i j r := by
  let post := if j = 17 then cleared mem 10 6 else replace mem (.localSlot 22) .vacant
  have eq : r = ⟨some 19,post,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    unfold post
    rcases loc with rfl|rfl <;>
      rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [eq]
  rcases loc with rfl|rfl <;> exact ⟨Frame.reset got three,trivial⟩

theorem reset (sel : Selected i) (got : Captured buf msg)
    (three : mem (.localSlot 3) = owner .shake msg)
    (ran : Ran codec eval p orders read env cleanup fuel depth i 19 mem s r) :
    Advanced base a buf read i 19 r := by
  let m := afterMoves 19 mem
  have moved : moves i 19 mem = some (request i 19 [ptr 3],m) := by
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  let ans := update .shake [] (digest (read .shake msg))
  have load : (rootAt 3).load m = some (owner .shake msg) := by
    rw [rootAt,Address.load,show m (.localSlot 3) = _ from three]
    rfl
  have result : HayateRustUllbcHashState.eval read m .shake .reset [ptr 3] = some ans :=
    reset_iff.mpr ⟨msg,load,rfl⟩
  have ok : response codec p read s i 19 m [ptr 3] = some (ans,s) := by
    rw [response,result]
    rfl
  have write : effects m [ptr 3] ans.changes =
      some (replace m (.localSlot 3) (owner .shake [])) := effect_iff.mpr rfl
  obtain ⟨heap,pos,event⟩ := assigned_result sel (by decide +kernel) ran moved ok write
  refine ⟨?_,⟨msg,got,m,event⟩⟩
  rw [pos,heap]
  exact Frame.drop got rfl
theorem cleanup_hash (safe : SafeDrop cleanup) (sel : Selected i) (got : Captured buf msg)
    (zero : mem (.localSlot 0) = digest (read .shake msg))
    (ran : Ran codec eval p orders read env cleanup fuel depth i 22 mem s r) :
    Advanced base a buf read i 22 r := by
  let m := cleared mem 34 4
  have term : (raw i 22).exit = .drop (.slot 3 1664) 1591 26 5 := by
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have body : (raw i 22).body.foldlM step mem = some m := by
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨pc,_,glue,eff⟩ := HayateRustUllbcFixedDestructors.dropped ran term body rfl
  refine ⟨?_,trivial⟩
  rw [pc]
  exact Frame.last got ((safe glue eff).trans zero)

theorem result (sel : Selected i) (got : Captured buf msg)
    (zero : mem (.localSlot 0) = digest (read .shake msg))
    (ran : Ran codec eval p orders read env cleanup fuel depth i 26 mem s r) :
    Advanced base a buf read i 26 r := by
  let m := replace mem (.localSlot 0) (digest (read .shake msg))
  have eq : r = ⟨none,cleared (cleared m 3 2) 12 1,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite zero]
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [eq]
  exact ⟨Frame.done got rfl,trivial⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedReset
