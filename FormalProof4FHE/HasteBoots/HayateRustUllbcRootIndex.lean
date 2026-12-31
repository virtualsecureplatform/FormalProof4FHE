module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootSelect

@[expose] public section
/-!
# Bound the slot lookup and reborrow the two digests on either branch
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootIndex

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

structure Index (x : Batch) (base mem : Heap) (n d : Nat) : Prop extends Active x base mem n where
  c₀ : mem (.localSlot d) = .pointer (address push x.context) none
  t₀ : mem (.localSlot (d+1)) = treePtr x n
  slot : mem (.localSlot (d+3)) = .bits n
  trees : n < x.ts.length
  indices : n < x.slots.length

structure Count (x : Batch) (base mem : Heap) (n d idx : Nat) : Prop extends Active x base mem n where
  c₀ : mem (.localSlot d) = .pointer (address push x.context) none
  t₀ : mem (.localSlot (d+1)) = treePtr x n
  slot : mem (.localSlot (d+2)) = .bits idx
  pos : mem (.localSlot (d+7)) = .bits n
  trees : n < x.ts.length
  indices : x.slots[n]? = some idx
  sizes : n < x.counts.length

theorem lift_index (ok : Stored x base) (fr : Choice x base mem n)
    (ran : block h cleanup method (raw method 13) mem s = some r) :
    Index x base r.heap n 22 ∧ r.pc = some 15 := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite fr.ctx,← overwrite fr.ptr,← overwrite fr.index,← overwrite fr.ix] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 13).exit = .check (.move (.slot 27 2098)) true
      (.bounds (.move (.slot 28 827)) (.copy (.slot 27 827))) 15 6 := rfl
  rw [term] at go
  obtain ⟨pos,got⟩ := asserted go
  have bit : less n x.slots.length = 1 := (Prod.mk.inj (Option.some.inj got)).1
  have fit := Nat.lt_trans fr.live ok.fits
  rw [pop_flag got]
  refine ⟨⟨⟨⟨⟨?_,fr.flag,rfl,fr.cs,fr.ts,rfl,fr.sz⟩,fr.seen,rfl,fr.le⟩,fr.live⟩,
    rfl,rfl,rfl,fr.trees,lower fit ok.slotLen bit⟩,pos⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem plain_index (ok : Stored x base) (fr : Choice x base mem n)
    (ran : block h cleanup method (raw method 14) mem s = some r) :
    Index x base r.heap n 32 ∧ r.pc = some 16 := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite fr.ctx,← overwrite fr.ptr,← overwrite fr.index,← overwrite fr.ix] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 14).exit = .check (.move (.slot 37 2098)) true
      (.bounds (.move (.slot 38 827)) (.copy (.slot 37 827))) 16 6 := rfl
  rw [term] at go
  obtain ⟨pos,got⟩ := asserted go
  have bit : less n x.slots.length = 1 := (Prod.mk.inj (Option.some.inj got)).1
  have fit := Nat.lt_trans fr.live ok.fits
  rw [pop_flag got]
  refine ⟨⟨⟨⟨⟨?_,fr.flag,rfl,fr.cs,fr.ts,rfl,fr.sz⟩,fr.seen,rfl,fr.le⟩,fr.live⟩,
    rfl,rfl,rfl,fr.trees,lower fit ok.slotLen bit⟩,pos⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootIndex
