module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedAbsorb

@[expose] public section
/-!
# Reconstruct the vector retry, expect and dereference
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedVector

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
theorem retry (sel : Selected i) (same : Encoded codec i base a buf)
    (h : Retry base a mem) (error : buf.stack = some (none,data))
    (ran : Ran codec eval p orders read env cleanup fuel depth i 13 mem s r) :
    Advanced base a buf read i 13 r := by
  let m := afterMoves 13 (edit mem [(1,.pointer (address push a) none),(4,fixed)])
  let vs := [Datum.pointer (address push a) none,fixed]
  have moved : moves i 13 mem = some (request i 13 vs,m) := by
    conv => lhs; rw [← overwrite h.four,← overwrite h.one]
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have vis : Visible base m := by
    apply h.vis.change
    intro q
    cases q <;> rfl
  obtain ⟨ans,changed,got,eff,heap,pos,_⟩ := replied sel (by decide +kernel) ran moved
  have eq : response codec p read s i 13 m vs =
      buf.vector.map (fun msg => (⟨owned msg,[]⟩,s)) := by
    simp only [response,service,enabled sel,ite_true,request,HayateRustUllbcFixedCalls.decl,
      vs,fixed,vector,same vis,Option.bind_eq_bind,Option.bind_some]
    cases buf.vector <;> rfl
  rw [eq] at got
  obtain ⟨msg,bytes,eq₀⟩ := Option.map_eq_some_iff.mp got
  cases (Prod.mk.inj eq₀).1
  cases eff
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  exact Frame.unwrap (.vector error bytes) h.three rfl

def message := HayateRustUllbcHeap.literal (.text "WHIR hash serialization")

theorem unwrap (sel : Selected i) (got : Captured buf msg)
    (three : mem (.localSlot 3) = owner .shake [])
    (res : mem (.localSlot 23) = owned msg)
    (ran : Ran codec eval p orders read env cleanup fuel depth i 16 mem s r) :
    Advanced base a buf read i 16 r := by
  let m := afterMoves 16 (replace mem (.localSlot 23) (owned msg))
  have moved : moves i 16 mem = some (request i 16 [owned msg,message],m) := by
    conv => lhs; rw [← overwrite res]
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have ok : response codec p read s i 16 m [owned msg,message] =
      some (⟨.vector (encode msg),[]⟩,s) := rfl
  obtain ⟨heap,pos⟩ := plain sel (by decide +kernel) ran moved ok
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  exact Frame.vector got three rfl
theorem deref (sel : Selected i) (got : Captured buf msg)
    (three : mem (.localSlot 3) = owner .shake [])
    (vec : mem (.localSlot 22) = .vector (encode msg))
    (ran : Ran codec eval p orders read env cleanup fuel depth i 18 mem s r) :
    Advanced base a buf read i 18 r := by
  let m := afterMoves 18 mem
  have moved : moves i 18 mem = some (request i 18 [ptr 22],m) := by
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have slot : m (.localSlot 22) = .vector (encode msg) := vec
  obtain ⟨ans,changed,used,eff,heap,pos,_⟩ := replied sel (by decide +kernel) ran moved
  simp only [response,ptr,rootAt,HayateRustUllbcVectors.eval,HayateRustUllbcVectors.borrowed,
    HayateRustUllbcVectors.items,Address.load,slot,Datum.present,Option.bind_eq_bind,
    Option.bind_some,encode,List.length_map] at used
  split at used <;> try contradiction
  cases (Prod.mk.inj (Option.some.inj used)).1
  cases eff
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  refine Frame.borrow got three vec rfl ?_
  rw [List.length_map]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedVector
