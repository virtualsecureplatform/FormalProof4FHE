module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlotFrame

@[expose] public section
/-!
# Append the current commitment and protect the vector across cleanup
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSlotCommit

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

open HayateRustUllbcStackedServices (span)
open HayateRustUllbcSlotFrame
variable {x : Input}

theorem append (st : Stored x base) (fr : Active x base read mem n)
    (ref₀ : mem (.localSlot 34) = ptr 3)
    (empty : mem (.localSlot 14) = owner .shake [])
    (val : mem (.localSlot 36) = digest (result read x n))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 20 mem s r) :
    Advanced x base read n 20 r := by
  let z := result read x n
  let m := movedHeap 20 (replace (replace mem (.localSlot 34) (ptr 3)) (.localSlot 36) (digest z))
  have moved : moves method 20 mem = some (request method 20 [ptr 3,wrap z],m) := by
    conv => lhs; rw [← overwrite val,← overwrite ref₀]
    rfl
  have lt := Nat.lt_trans fr.lt st.fits
  have le := Nat.lt_of_le_of_lt fr.lt st.fits
  have read₀ : (rootAt 3).load m = some (.vector (vector read x n)) := by
    change (mem (.localSlot 3)).present = _
    rw [fr.seen]
    rfl
  have items₀ : items m (rootAt 3) = some (vector read x n) := by
    rw [items,read₀]
    simp [vector_length]
    exact lt
  let answer := HayateRustUllbcVectors.update (vector read x n ++ [wrap z])
  have resp : response codec p read s method 20 m [ptr 3,wrap z] = some (answer,s) := by
    change (HayateRustUllbcVectors.eval m .push [.pointer (rootAt 3) none,wrap z]).map _ = _
    rw [HayateRustUllbcVectors.eval,items₀]
    change (if (vector read x n).length + 1 < 2^64 then some answer else none).map _ = _
    rw [vector_length,ite_eq_left le]
    rfl
  let v := Datum.vector (vector read x n ++ [wrap z])
  have eff : effects m [ptr 3,wrap z] answer.changes = some (replace m (.localSlot 3) v) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved resp eff
  refine ⟨pos,?_,trivial⟩
  rw [pos,heap]
  refine Phase.appended ⟨⟨?_,fr.arg⟩,?_,fr.iter,fr.lt⟩ empty
  · intro q inuse
    refine Eq.trans ?_ (fr.im q inuse)
    cases q <;> rfl
  rw [more]
  rfl

/-- The live context can be borrowed again even if the cleanup makes
    new allocations in the callee heap. -/
theorem release (fr : Loop x base read mem (n+1))
    (empty : mem (.localSlot 14) = owner .shake [])
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 21 mem s r) :
    Advanced x base read n 21 r := by
  let m := edit mem [(35,.vacant),(34,.vacant),(33,.vacant)]
  have term : (raw method 21).exit = .drop (.slot 14 1664) 1591 22 3 := rfl
  have body : (raw method 21).body.foldlM step mem = some m := rfl
  obtain ⟨pos,_,_,eff⟩ := HayateRustUllbcPlainDestructors.dropped ran term body
    (show m (.localSlot 14) = owner .shake [] from empty)
  have keep := HayateRustUllbcSlotProtection.slots eff
  refine ⟨pos,?_,trivial⟩
  rw [pos]
  refine Phase.dropped ⟨⟨?_,(keep 1).trans fr.arg⟩,(keep 3).trans fr.seen,
    (keep 8).trans fr.iter,fr.le⟩
  intro q live₀
  have preserved : (HayateRustUllbcFixedDestructors.vacant m 14) (push q) =
      value push (base q) := by
    refine Eq.trans ?_ (fr.im q live₀)
    cases q <;> rfl
  exact (HayateRustUllbcSlotProtection.occupied eff (preserved.symm ▸ live₀)).trans preserved

theorem again (fr : Loop x base read mem (n+1))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 22 mem s r) :
    Advanced x base read n 22 r := by
  let m := edit mem [(14,.vacant),(13,.vacant),(11,.vacant),(9,.vacant)]
  have ex : r = ⟨some 7,m,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    rfl
  rw [ex]
  refine ⟨rfl,Phase.loop ⟨⟨?_,fr.arg⟩,fr.seen,fr.iter,fr.le⟩,trivial⟩
  intro q inuse
  refine Eq.trans ?_ (fr.im q inuse)
  cases q <;> rfl

theorem returned (seen : mem (.localSlot 3) = .vector (vector read x n)) (final : n = x.count)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 9 mem s r) :
    Advanced x base read n 9 r := by
  subst n
  let m := replace mem (.localSlot 3) (.vector (vector read x x.count))
  let f := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block f cleanup method (raw method 9) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite seen]
    rfl
  rw [ex]
  exact ⟨rfl,Phase.done rfl,trivial⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSlotCommit
