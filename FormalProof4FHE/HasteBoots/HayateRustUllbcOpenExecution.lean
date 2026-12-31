module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenProgress

@[expose] public section
/-!
# Prove the success contract for all finite extension-opening executions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenExecution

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
open HayateRustUllbcFixedServices (Codec Buffers standard owned range writeBytes lengthResult)
open NativeTranscript (utf8)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n t u l fuel gas depth : Nat}
    {mem after post out base cur changed : Heap} {r : Next S} {s s' : S}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {h env : Handler S} {read : Read} {p : Local} {orders : Order S} {cleanup : Dispose}
    {lib : Imports S} {eval : HayateRustUllbcTableServices.Eval}
    {ev : Option Receipt} {vs xs : List Datum} {v y : Datum} {a b : Address}
    {msg data : Bytes} {pc : Option Nat}
variable {codec full : Codec} {buf : Buffers} {len : Option Nat} {z : Output}

open HayateRustUllbcFixedCalls (site raw)
open HayateRustUllbcFixedSteps (moves)
open HayateRustUllbcParameterServices (service libraryAt)
open HayateRustUllbcParameterCalls (request response sites decl)
open HayateRustUllbcParameterSteps (Ran replied assigned_result dst next)
open HayateRustUllbcFixedVisible (Visible visible Encoded)
open HayateRustUllbcFixedFrame (Start Ready Captured ptr view zeros rootAt)
open HayateRustUllbcHashState (update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
variable {n₀ d₀ : Nat} {bytes : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {expected dg : Output}

open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcPathData (Tree path path_owned owned_value)
open HayateRustUllbcExit (success)
open HayateRustUllbcVectors (items)
variable {row : List Datum} {ds : List Output}
open HayateRustUllbcOpenFrame
variable {x : Packet} {f : Nat → Output}
open HayateRustUllbcOpenStage (Pre Prefix At Advanced Reached nextIndex leaves route)
open HayateRustUllbcOpenSuccess (Accept)
open HayateRustUllbcOpenLeaf (Hashes)
open HayateRustUllbcOpenVote (Authenticated)
local notation "nextPC" => HayateRustUllbcOpenStage.target

variable {state : S}

theorem reached (safe : SafeDrop cleanup) (ok : Stored x base)
    (cert : Hashes (libraryAt codec full eval p orders read env) cleanup fuel x base f)
    (start : Reached (libraryAt codec full eval p orders read env) cleanup fuel x base f mem n pc)
    (ran : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas pc mem s = some (post,state))
    (yes : success (post (.localSlot 0)) = true) :
    ∃ m, Reached (libraryAt codec full eval p orders read env) cleanup fuel x base f post m none := by
  induction gas generalizing n pc mem s with
  | zero => cases pc <;> cases ran; exact ⟨_,start⟩
  | succ gas ih =>
    cases pc with
    | none => cases ran; exact ⟨_,start⟩
    | some j =>
      obtain ⟨_,r,hit,step,tail⟩ := HayateRustUllbcDriver.split ran
      have moved : Ran codec full eval p orders read env cleanup fuel depth method j mem s r :=
        by unfold Ran raw; rw [hit]; exact step
      have next₀ := HayateRustUllbcOpenProgress.progress safe ok cert start moved
        ⟨gas,post,state,tail,yes⟩
      exact ih next₀.2 tail

/-- Success of the extension verifier determines every dimension,
    authenticates all the computed digests, and returns the original
    borrow of the opening in the option. -/
theorem execute (safe : SafeDrop cleanup) (ok : Stored x base)
    (cert : Hashes (libraryAt codec full eval p orders read env) cleanup fuel x base f)
    (ran : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas (some 0) (enter method base x.args) s = some (post,state))
    (yes : success (post (.localSlot 0)) = true) :
    Prefix x x.ids.length ∧ post (.localSlot 0) = x.returned ∧
      Authenticated (libraryAt codec full eval p orders read env) cleanup fuel x
        (leaves f x.ids.length) := by
  obtain ⟨n,pre,stage⟩ := reached safe ok cert
    (n := 0) (pc := some 0) ⟨rfl,.initial (first x)⟩ ran yes
  cases stage with
  | finished eq slot auth =>
    subst n
    exact ⟨pre,slot,auth⟩

open HayateRustUllbcWriteback (reply reply_iff paths)

def exported (x : Packet) := Datum.data 1115 (some 0) [.pointer x.sourcePtr none]

theorem reply_ok (slot : post (.localSlot 0) = x.returned) :
    reply method mem x.args post = some ⟨exported x,[]⟩ := by
  rw [reply_iff,show paths method = [] by decide +kernel,slot]
  exact ⟨rfl,.nil⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenExecution
