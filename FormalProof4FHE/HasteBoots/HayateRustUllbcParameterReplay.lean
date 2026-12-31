module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcParameterBranches
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedReplay

@[expose] public section
/-!
# Replay the SHAKE receiver independently of the digest oracle until reset
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcParameterReplay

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
variable {n₀ d₀ : Nat} {bytes words : Bytes}
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcTableState (noTrailer)
open HayateRustReturnValues (target)
open HayateRustMir (SiteRef Instruction Poll Register Rhs)
open HayateRustUllbcForwardSites (emit)

open HayateRustUllbcEval (tagOrBits)
open HayateRustUllbcCapture (collect capture captured Segment Write)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcBranchReads (Agrees)
open HayateRustUllbcSchedule (clear)
open HayateRustUllbcFixedSites (Stage Watch passing external)
variable {reg : Register} {ref : SiteRef} {op : Instruction} {ph : Phase}
open HayateRustUllbcParameterSites
open HayateRustUllbcParameterControl (checks instruction observed_at)
open HayateRustUllbcFixedTags (same_block)
open HayateRustUllbcLeafTests (matches_slot)
variable {svc : Service} {writes : List Write} {seg : Segment} {rhs : Rhs}
open HayateRustUllbcParameterFrame (Input Frame slot Recorded marked Advanced)
open HayateRustUllbcReceipt (atState)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWorkerTargets (resolve)

def ShakeSite (i j : Nat) := (i = 142 ∧ (j = 0 ∨ j = 11 ∨ j = 18 ∨ j = 22)) ∨
    (i = 71 ∧ (j = 8 ∨ j = 13 ∨ j = 15))

def Update (i j : Nat) := (i = 142 ∧ (j = 11 ∨ j = 22)) ∨ (i = 71 ∧ j = 13)

theorem outside (loc : ShakeSite i j) :
    implementation i j (.direct (decl i j)) = none ∧
    resolve (.direct (decl i j)) = none ∧
    ∃ ref, primary (siteHooks i j) = some ref := by
  rcases loc with ⟨rfl,rfl|rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩ <;> exact ⟨rfl,rfl,_,rfl⟩

theorem update_reply (loc : Update i j) (read₀ : Read) :
    atState (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      i j s mem (request i j [ptr (slot i),view d n]) =
      HayateRustUllbcHashState.eval read₀ mem .shake .update [ptr (slot i),view d n] := by
  have eq : atState (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      i j s mem (request i j [ptr (slot i),view d n]) =
      ((HayateRustUllbcHashState.eval read₀ mem .shake .update [ptr (slot i),view d n]).map
        (fun ans => (ans,s))).map Prod.fst := by
    rcases loc with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> rfl
  rw [eq]
  cases HayateRustUllbcHashState.eval read₀ mem .shake .update [ptr (slot i),view d n] <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcParameterReplay
