module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootStart

@[expose] public section
/-!
# Read the loop bound and recover the completed vector including the empty case
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootTest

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

open HayateRustUllbcRootStart (borrow)

def pre (mem : Heap) :=
  (((raw method 5).body.take 5).foldlM step mem).getD mem

structure Test (x : Batch) (base mem : Heap) (n : Nat) : Prop extends Cursor x base mem n where
  lhs : mem (.localSlot 13) = .bits n
  rhs : mem (.localSlot 14) = .bits x.cs.length

theorem measured (fr : Cursor x base mem n)
    (ran : block h cleanup method (raw method 5) mem s = some r) :
    Test x base r.heap n ∧ r.pc = some 7 := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite fr.index] at body
  let m := pre (replace mem (.localSlot 11) (.bits n))
  change (step m (borrow 15 73141) >>= some) = some cur at body
  have label : m (.localSlot 3) = .pointer (address push x.commitments) (some x.cs.length) := fr.cs
  rw [borrow,reborrow label] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  obtain ⟨pc₀,mem₀⟩ := Prod.mk.inj (Option.some.inj go)
  rw [← pc₀,← mem₀]
  refine ⟨⟨⟨⟨?_,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,fr.sz⟩,fr.seen,rfl,fr.le⟩,rfl,rfl⟩,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem test (ok : Stored x base) (fr : Test x base mem n)
    (ran : block h cleanup method (raw method 7) mem s = some r) :
    (r.pc = some 10 ∧ Active x base r.heap n) ∨
    (r.pc = some 11 ∧ n = x.cs.length ∧ Cursor x base r.heap n) := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite fr.lhs,← overwrite fr.rhs] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 7).exit = .bool (.move (.slot 12 2098)) 10 11 := rfl
  rw [term] at go
  have fit := Nat.lt_of_le_of_lt fr.le ok.fits
  rcases branch go with ⟨got,pos⟩|⟨got,pos⟩
  · have bit : less n x.cs.length = 0 := (Prod.mk.inj (Option.some.inj got)).1
    refine .inr ⟨pos,Nat.le_antisymm fr.le (upper fit ok.fits bit),?_⟩
    rw [HayateRustUllbcForwardFrames.pop_flag got]
    refine ⟨⟨?_,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,fr.sz⟩,fr.seen,fr.index,fr.le⟩
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have bit : less n x.cs.length = 1 := (Prod.mk.inj (Option.some.inj got)).1
  refine .inl ⟨pos,?_,lower fit ok.fits bit⟩
  rw [HayateRustUllbcForwardFrames.pop_flag got]
  refine ⟨⟨?_,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,fr.sz⟩,fr.seen,fr.index,fr.le⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem finish (fr : Cursor x base mem x.cs.length)
    (ran : block h cleanup method (raw method 11) mem s = some r) :
    r.pc = none ∧ r.heap (.localSlot 0) = result x.cs := by
  have acc₀ := fr.seen
  rw [acc,List.take_length] at acc₀
  rw [← overwrite acc₀] at ran
  cases ran
  exact ⟨rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootTest
