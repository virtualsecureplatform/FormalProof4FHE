module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUniformCollect

@[expose] public section
/-!
# Consuming the owned suffix through both option branches and normal return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUniformIterator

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
open HayateRustUllbcStackedServices renaming bytes → wordArray
open HayateRustUllbcDigestAdapters (field as_ref)
open TranscriptFrame (littleEndian)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWriteback (reply reply_iff)


open HayateRustUllbcUniformFrame
open HayateRustUllbcParameterServices (remaining takeOne)
variable {x : Test} {f : Side}
open HayateRustUllbcUniformState

theorem current_iter (fr : Loop f x base mem n) (lt : n < f.order.length) :
    mem (.localSlot (f.pick 30 17)) =
      remaining (x.ref (index f n) :: (x.todo f).drop (n+1)) := by
  rw [fr.iter,Test.iter,Test.todo,← List.map_drop,← List.map_drop,List.drop_eq_getElem_cons lt,
    List.map_cons,index,List.getElem?_eq_getElem lt,Option.getD_some]

theorem step_range (fr : Loop f x base mem n)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) (f.pick 24 15) mem s r) :
    Advanced f x base n (f.pick 24 15) r := by
  by_cases lt : n < f.order.length
  · rw [← overwrite (current_iter fr lt)] at ran
    cases f <;> cases ran <;> refine ⟨rfl,.more ⟨⟨?_,fr.head⟩,rfl,lt,fr.seen⟩ rfl⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
  have done := Nat.le_antisymm fr.bound (Nat.le_of_not_lt lt)
  have tail := fr.iter
  rw [Test.iter,Test.todo,← List.map_drop,List.drop_eq_nil_of_le (Nat.le_of_not_lt lt)] at tail
  rw [← overwrite tail] at ran
  have seen : Agrees f x := by
    intro k hk
    exact fr.seen k (by rw [done]; exact hk)
  cases f <;> cases ran <;> exact ⟨rfl,.empty rfl done seen⟩

theorem found (fr : Active f x base mem n)
    (val : mem (.localSlot (f.pick 31 18)) = yielded f x n)
    (ran : block h cleanup (method f) (raw (method f) (f.pick 26 18)) mem s = some r) :
    Advanced f x base n (f.pick 26 18) r := by
  have lt := fr.bound
  rw [← overwrite val] at ran
  cases f <;> cases ran <;> refine ⟨?_,.item ⟨⟨?_,fr.head⟩,fr.iter,fr.bound,fr.seen⟩ rfl⟩
  all_goals try exact (ite_eq_left lt).symm
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem drained (val : mem (.localSlot (f.pick 31 18)) = exhausted)
    (stop : n = f.order.length) (all : Agrees f x)
    (ran : block h cleanup (method f) (raw (method f) (f.pick 26 18)) mem s = some r) :
    Advanced f x base n (f.pick 26 18) r := by
  have lt := Nat.not_lt.mpr (Nat.le_of_eq stop.symm)
  rw [← overwrite val] at ran
  cases f <;> cases ran <;> exact ⟨(ite_eq_right lt).symm,.drop stop all⟩

theorem cleared (stop : n = f.order.length) (all : Agrees f x)
    (ran : block h cleanup (method f) (raw (method f) (f.pick 28 20)) mem s = some r) :
    Advanced f x base n (f.pick 28 20) r := by
  obtain ⟨cur,out,_,_,go⟩ := completed ran
  have pc : r.pc = some (f.pick 30 22) := by
    cases f <;> unfold raw at go <;> change
      (do let m ← HayateRustUllbcExit.drop cleanup out _ _
          return (some _,m)) = some (r.pc,r.heap) at go <;>
      obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp go <;>
      exact (Prod.mk.inj (Option.some.inj done)).1.symm
  refine ⟨by cases f <;> exact pc,?_⟩
  rw [pc]
  cases f <;> exact .exit stop all

theorem finish (all : Agrees f x)
    (ran : block h cleanup (method f) (raw (method f) (f.pick 30 22)) mem s = some r) :
    Advanced f x base n (f.pick 30 22) r := by
  cases f <;> cases ran <;> exact ⟨rfl,.done rfl all⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUniformIterator
