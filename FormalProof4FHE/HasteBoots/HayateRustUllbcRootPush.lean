module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootError

@[expose] public section
/-!
# Reconstruct the accepted root prefix after Vec::push
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootPush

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
open HayateRustUllbcRootBound (Bound Checked)
def prefix₀ (x : Batch) (n : Nat) := (x.cs.take n).map digest

structure Added (x : Batch) (base mem : Heap) (n : Nat) : Prop extends Frame x base mem where
  seen : mem (.localSlot 8) = acc x (n+1)
  index : mem (.localSlot 11) = .bits n
  live : n < x.cs.length

theorem append (ok : Stored x base) (fr : Active x base mem n)
    (got : x.cs[n]? = some z) (val : mem (.localSlot 42) = digest z)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 25 mem s r) :
    Added x base r.heap n ∧ r.pc = some 27 := by
  let m := afterMoves method 25 (replace mem (.localSlot 42) (digest z))
  have moved : moves method 25 mem = some (request method 25 [ptr 8,digest z],m) := by
    conv => lhs; rw [← overwrite val]
    rfl
  have lt := Nat.lt_trans fr.live ok.fits
  have le := Nat.lt_of_le_of_lt fr.live ok.fits
  have len : (prefix₀ x n).length = n := by
    simp [prefix₀,List.length_take,Nat.min_eq_left fr.le]
  have read₀ : (rootAt 8).load m = some (.vector (prefix₀ x n)) := by
    change (mem (.localSlot 8)).present = _
    rw [fr.seen]
    rfl
  have items : HayateRustUllbcVectors.items m (rootAt 8) = some (prefix₀ x n) := by
    rw [HayateRustUllbcVectors.items,read₀]
    simp [len]
    exact lt
  let answer := HayateRustUllbcVectors.update (prefix₀ x n ++ [digest z])
  have resp : response codec p read s method 25 m [ptr 8,digest z] = some (answer,s) := by
    change (HayateRustUllbcVectors.eval m .push [.pointer (rootAt 8) none,digest z]).map _ = _
    rw [HayateRustUllbcVectors.eval,items]
    change (if (prefix₀ x n).length + 1 < 2^64 then some answer else none).map _ = _
    rw [len,ite_eq_left le]
    rfl
  let v := Datum.vector (prefix₀ x n ++ [digest z])
  have eff : effects m [ptr 8,digest z] answer.changes =
      some (replace m (.localSlot 8) v) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved resp eff
  rw [heap,pos]
  refine ⟨⟨⟨?_,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,fr.sz⟩,?_,fr.index,fr.live⟩,rfl⟩
  · intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have eq : x.cs[n]'fr.live = z := Option.some.inj ((List.getElem?_eq_getElem fr.live).symm.trans got)
  change v = acc x (n+1)
  rw [acc,List.take_succ_eq_append_getElem fr.live,eq,List.map_append]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootPush
