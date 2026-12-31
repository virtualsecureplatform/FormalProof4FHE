module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootWords

@[expose] public section
/-!
# Bound the count after evaluating the slot in the selected branch
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootCount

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

open HayateRustUllbcRootWords (copy)

theorem lift_count (ok : Stored x base) (fr : Index x base mem n 22)
    (ran : block h cleanup method (raw method 15) mem s = some r) :
    (∃ idx, Count x base r.heap n 22 idx) ∧ r.pc = some 17 := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  obtain ⟨idx,got⟩ : ∃ idx, x.slots[n]? = some idx := ⟨_,List.getElem?_eq_getElem fr.indices⟩
  let rest := (raw method 15).body.tail
  change (step mem (copy 5 55705 (22+3) (22+2)) >>= fun m => rest.foldlM step m) = some cur at body
  rw [HayateRustUllbcRootWords.index ok fr got] at body
  rw [← overwrite fr.index,← overwrite fr.sz] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 15).exit = .check (.move (.slot 31 2098)) true
      (.bounds (.move (.slot 32 827)) (.copy (.slot 31 827))) 17 6 := rfl
  rw [term] at go
  obtain ⟨pos,read₀⟩ := asserted go
  have bit : less n x.counts.length = 1 := (Prod.mk.inj (Option.some.inj read₀)).1
  have fit := Nat.lt_trans fr.live ok.fits
  rw [pop_flag read₀]
  refine ⟨⟨_,⟨⟨⟨⟨?_,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,rfl⟩,fr.seen,rfl,fr.le⟩,fr.live⟩,
    fr.c₀,fr.t₀,rfl,rfl,fr.trees,got,lower fit ok.countLen bit⟩⟩,pos⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem plain_count (ok : Stored x base) (fr : Index x base mem n 32)
    (ran : block h cleanup method (raw method 16) mem s = some r) :
    (∃ idx, Count x base r.heap n 32 idx) ∧ r.pc = some 18 := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  obtain ⟨idx,got⟩ : ∃ idx, x.slots[n]? = some idx := ⟨_,List.getElem?_eq_getElem fr.indices⟩
  let rest := (raw method 16).body.tail
  change (step mem (copy 5 55705 (32+3) (32+2)) >>= fun m => rest.foldlM step m) = some cur at body
  rw [HayateRustUllbcRootWords.index ok fr got] at body
  rw [← overwrite fr.index,← overwrite fr.sz] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 16).exit = .check (.move (.slot 41 2098)) true
      (.bounds (.move (.slot 42 827)) (.copy (.slot 41 827))) 18 6 := rfl
  rw [term] at go
  obtain ⟨pos,read₀⟩ := asserted go
  have bit : less n x.counts.length = 1 := (Prod.mk.inj (Option.some.inj read₀)).1
  have fit := Nat.lt_trans fr.live ok.fits
  rw [pop_flag read₀]
  refine ⟨⟨_,⟨⟨⟨⟨?_,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,rfl⟩,fr.seen,rfl,fr.le⟩,fr.live⟩,
    fr.c₀,fr.t₀,rfl,rfl,fr.trees,got,lower fit ok.countLen bit⟩⟩,pos⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootCount
