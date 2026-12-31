module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootTest

@[expose] public section
/-!
# Check the tree index and select the plain or lifted binder
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootSelect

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

def treePtr (x : Batch) (n : Nat) := Datum.pointer (element x.trees x.ts.length n) none

structure Pick (x : Batch) (base mem : Heap) (n : Nat) : Prop extends Active x base mem n where
  pick : mem (.localSlot 17) = .bits n
  trees : n < x.ts.length

structure Choice (x : Batch) (base mem : Heap) (n : Nat) : Prop extends Active x base mem n where
  ptr : mem (.localSlot 16) = treePtr x n
  trees : n < x.ts.length

theorem check_tree (ok : Stored x base) (fr : Active x base mem n)
    (ran : block h cleanup method (raw method 10) mem s = some r) :
    Pick x base r.heap n ∧ r.pc = some 12 := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite fr.index,← overwrite fr.ts] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 10).exit = .check (.move (.slot 19 2098)) true
      (.bounds (.move (.slot 20 827)) (.copy (.slot 19 827))) 12 6 := rfl
  rw [term] at go
  obtain ⟨pos,got⟩ := asserted go
  have bit : less n x.ts.length = 1 := (Prod.mk.inj (Option.some.inj got)).1
  have fit := Nat.lt_trans fr.live ok.fits
  rw [pop_flag got]
  refine ⟨⟨⟨⟨⟨?_,fr.flag,fr.ctx,fr.cs,rfl,fr.ix,fr.sz⟩,fr.seen,rfl,fr.le⟩,fr.live⟩,
    rfl,lower fit ok.treeLen bit⟩,pos⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem choose (fr : Pick x base mem n)
    (ran : block h cleanup method (raw method 12) mem s = some r) :
    Choice x base r.heap n ∧ r.pc = some (if x.lift then 13 else 14) := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite fr.pick,← overwrite fr.flag,← overwrite fr.ts] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 12).exit = .bool (.move (.slot 21 2098)) 13 14 := rfl
  rw [term] at go
  constructor
  · have heap := (branch go).elim (fun z => pop_flag z.1) (fun z => pop_flag z.1)
    rw [heap]
    refine ⟨⟨⟨⟨?_,rfl,fr.ctx,fr.cs,rfl,fr.ix,fr.sz⟩,fr.seen,fr.index,fr.le⟩,fr.live⟩,
      rfl,fr.trees⟩
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  rcases branch go with ⟨got,pos⟩|⟨got,pos⟩
  · have bit : x.lift.toNat = 0 := (Prod.mk.inj (Option.some.inj got)).1
    rw [pos]
    cases b : x.lift <;> simp [b] at bit ⊢
  have bit : x.lift.toNat = 1 := (Prod.mk.inj (Option.some.inj got)).1
  rw [pos]
  cases b : x.lift <;> simp [b] at bit ⊢

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootSelect
