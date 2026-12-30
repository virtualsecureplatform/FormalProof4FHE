module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedSetup

@[expose] public section
/-!
# Validate the entire 2048-byte slice write, including the error path
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedStack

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
def args (a : Address) := [Datum.pointer a none,view 2 2048,fixed]

theorem stored (two : mem (.localSlot 2) = zeros)
    (ok : effects mem (args a) (writeBytes len data).changes = some after) :
    data.length = 2048 ∧ after = replace mem (.localSlot 2) (.array (encode data)) := by
  change (store mem (.slice (.root (.localSlot 2)) 2048) (.array (encode data))).bind
    (fun h => some h) = some after at ok
  rw [store,Address.load,two] at ok
  simp only [zeros,Datum.present,Option.bind_eq_bind,Option.bind_some,encode,List.length_map,
    List.length_replicate,Nat.le_refl,and_true,List.drop_replicate,Nat.sub_self,
    List.replicate_zero,List.append_nil] at ok
  split at ok <;> try contradiction
  rename_i fits
  cases ok
  exact ⟨fits,rfl⟩

theorem encoded (sel : Selected i) (vis : Visible base mem) (same : Encoded codec i base a buf) :
    response codec p read s i 7 mem (args (address push a)) =
      buf.stack.map (fun x => (writeBytes x.1 x.2,s)) := by
  simp only [response,service,enabled sel,ite_true,request,HayateRustUllbcFixedCalls.decl,args,
    fixed,stack,view,same vis,Option.bind_eq_bind,Option.bind_some]
  cases buf.stack with
  | none => rfl
  | some x => cases x; rfl
theorem write_stack (sel : Selected i) (same : Encoded codec i base a buf)
    (h : Ready base a mem) (four : mem (.localSlot 4) = fixed)
    (ran : Ran codec eval p orders read env cleanup fuel depth i 7 mem s r) :
    Advanced base a buf read i 7 r := by
  let m := afterMoves 7 (edit mem [(1,.pointer (address push a) none),(4,fixed)])
  have moved : moves i 7 mem = some (request i 7 (args (address push a)),m) := by
    conv => lhs; rw [← overwrite four,← overwrite h.one]
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have vis : Visible base m := by
    apply h.vis.change
    intro q
    cases q <;> rfl
  obtain ⟨ans,changed,got,eff,heap,pos,_⟩ := replied sel (by decide +kernel) ran moved
  rw [encoded sel vis same] at got
  obtain ⟨⟨len,data⟩,stack₀,eq⟩ := Option.map_eq_some_iff.mp got
  cases (Prod.mk.inj eq).1
  obtain ⟨size,rfl⟩ := stored (mem := m) h.two eff
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  exact Frame.branch (data := data) (len := len)
    ⟨⟨⟨(vis.write _ _).write _ _,rfl⟩,h.three,rfl⟩,rfl,rfl,stack₀,size⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedStack
