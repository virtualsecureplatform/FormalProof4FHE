module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootCount

@[expose] public section
/-!
# Inputs to the lifted and plain table-root binders
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootMoves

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
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {tree expected dg : Output}
open HayateRustUllbcRootFrame (method commitment Batch element acc result Stored Frame Cursor Active)
open HayateRustUllbcExit (asserted readBits success)
open HayateRustUllbcBindFrame (equal equal_eq)
variable {x : Batch}
open HayateRustUllbcRootLoads (load_root load_tree load_index load_count load_context preserve less lower upper)
open HayateRustUllbcForwardFrames (pop_flag)
open HayateRustUllbcRootSelect (treePtr Pick Choice)
open HayateRustUllbcRootIndex (Index Count)

def values (x : Batch) (n idx size : Nat) :=
  [Datum.pointer (address push x.context) none,treePtr x n,.bits idx,.bits size]

theorem lift (ok : Stored x base) (fr : Count x base mem n 22 idx)
    (got : x.counts[n]? = some size) (called : AtCall method 17 mem req after) :
    req.values = values x n idx size ∧ Active x base after n := by
  obtain ⟨cur,inv,l,u,ran,e,packed⟩ := called
  change (step mem (HayateRustUllbcRootWords.copy 6 73139 (22+7) (22+6)) >>= some) = some cur at ran
  rw [HayateRustUllbcRootWords.count ok fr got] at ran
  cases ran
  cases e
  rw [← overwrite fr.c₀,← overwrite fr.t₀,← overwrite fr.slot] at packed
  cases packed
  refine ⟨rfl,⟨⟨⟨?_,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,fr.sz⟩,fr.seen,fr.index,fr.le⟩,fr.live⟩⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem plain (ok : Stored x base) (fr : Count x base mem n 32 idx)
    (got : x.counts[n]? = some size) (called : AtCall method 18 mem req after) :
    req.values = values x n idx size ∧ Active x base after n := by
  obtain ⟨cur,inv,l,u,ran,e,packed⟩ := called
  change (step mem (HayateRustUllbcRootWords.copy 6 73139 (32+7) (32+6)) >>= some) = some cur at ran
  rw [HayateRustUllbcRootWords.count ok fr got] at ran
  cases ran
  cases e
  rw [← overwrite fr.c₀,← overwrite fr.t₀,← overwrite fr.slot] at packed
  cases packed
  refine ⟨rfl,⟨⟨⟨?_,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,fr.sz⟩,fr.seen,fr.index,fr.le⟩,fr.live⟩⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootMoves
