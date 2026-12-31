module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootChild

@[expose] public section
/-!
# Recover the expected root and the index into the commitment slice
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootBound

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

open HayateRustUllbcRootChild (Called child)
open HayateRustUllbcRootMoves (values)
theorem lift (ran : block (handler lib cleanup fuel depth) cleanup method
    (raw method 17) mem s = some r) :
    Called lib cleanup fuel depth 17 146 mem s r ∧ r.pc = some 19 :=
  child (by decide) (by decide +kernel) rfl ran

theorem plain (ran : block (handler lib cleanup fuel depth) cleanup method
    (raw method 18) mem s = some r) :
    Called lib cleanup fuel depth 18 147 mem s r ∧ r.pc = some 20 :=
  child (by decide) (by decide +kernel) rfl ran

structure Bound (x : Batch) (base mem : Heap) (n : Nat) (z : Output) : Prop
    extends Active x base mem n where
  expected : mem (.localSlot 20) = digest z

structure Checked (x : Batch) (base mem : Heap) (n : Nat) (z : Output) : Prop
    extends Bound x base mem n z where
  pos : mem (.localSlot 43) = .bits n

theorem set (fr : Active x base mem n) :
    Bound x base (replace mem (.localSlot 20) (digest z)) n z :=
  ⟨⟨⟨⟨preserve fr.im _ _,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,fr.sz⟩,fr.seen,fr.index,fr.le⟩,fr.live⟩,rfl⟩

theorem lift_done (fr : Bound x base mem n z)
    (ran : block h cleanup method (raw method 19) mem s = some r) :
    Bound x base r.heap n z ∧ r.pc = some 21 := by
  cases ran
  refine ⟨⟨⟨⟨⟨?_,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,fr.sz⟩,fr.seen,fr.index,fr.le⟩,fr.live⟩,fr.expected⟩,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem plain_done (fr : Bound x base mem n z)
    (ran : block h cleanup method (raw method 20) mem s = some r) :
    Bound x base r.heap n z ∧ r.pc = some 21 := by
  cases ran
  refine ⟨⟨⟨⟨⟨?_,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,fr.sz⟩,fr.seen,fr.index,fr.le⟩,fr.live⟩,fr.expected⟩,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem check_commitment (fr : Bound x base mem n z)
    (ran : block h cleanup method (raw method 21) mem s = some r) :
    Checked x base r.heap n z ∧ r.pc = some 22 := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite fr.index,← overwrite fr.cs] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 21).exit = .check (.move (.slot 45 2098)) true
      (.bounds (.move (.slot 46 827)) (.copy (.slot 45 827))) 22 6 := rfl
  rw [term] at go
  obtain ⟨pos,got⟩ := asserted go
  rw [pop_flag got]
  refine ⟨⟨⟨⟨⟨⟨?_,fr.flag,fr.ctx,rfl,fr.ts,fr.ix,fr.sz⟩,fr.seen,rfl,fr.le⟩,fr.live⟩,fr.expected⟩,rfl⟩,pos⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootBound
