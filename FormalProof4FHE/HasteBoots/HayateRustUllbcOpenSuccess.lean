module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenDrop

@[expose] public section
/-!
# Derive all extension block widths from the accepted continuation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenSuccess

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
open HayateRustUllbcOpenFrame
variable {x : Packet} {f : Nat → Output}

open HayateRustUllbcOpenReject (missing count_mismatch incomplete invalid)
open HayateRustUllbcOpenDrop (drop_error finish_error finish)

def Accept (h : Handler S) (cleanup : Dispose) (pc : Option Nat) (mem : Heap) (s : S) :=
  ∃ gas post t, run h cleanup method gas pc mem s = some (post,t) ∧
    success (post (.localSlot 0)) = true

theorem Accept.step (ok : Accept h cleanup (some j) mem s) :
    ∃ r, block h cleanup method (raw method j) mem s = some r ∧
      Accept h cleanup r.pc r.heap r.state := by
  obtain ⟨gas,post,t,ran,ret⟩ := ok
  obtain ⟨n,r,one,tail⟩ := proceed ran
  exact ⟨r,one,n,post,t,tail,ret⟩

theorem Accept.next (ok : Accept h cleanup (some j) mem s)
    (ran : block h cleanup method (raw method j) mem s = some r) :
    Accept h cleanup r.pc r.heap r.state := by
  obtain ⟨q,one,tail⟩ := ok.step
  cases Option.some.inj (one.symm.trans ran)
  exact tail

theorem Accept.final (ok : Accept h cleanup none mem s) :
    success (mem (.localSlot 0)) = true := by
  obtain ⟨gas,post,t,ran,ret⟩ := ok
  rw [run] at ran
  cases ran
  exact ret

theorem impossible (ok : Accept h cleanup (some 2) mem s) : False := by
  obtain ⟨r,ran,tail⟩ := ok.step
  obtain ⟨pc,err⟩ := missing ran
  rw [pc] at tail
  rw [tail.final] at err
  contradiction

theorem accepted (ok : Accept h cleanup (some 9) mem s) :
    success (mem (.localSlot 0)) = true := by
  obtain ⟨r,ran,tail⟩ := ok.step
  obtain ⟨pc,slot⟩ := finish (.inl rfl) ran
  rw [pc] at tail
  rw [← slot]
  exact tail.final

theorem enough (ok : Accept h cleanup (some 7) mem s) : False := by
  obtain ⟨r,ran,tail⟩ := ok.step
  obtain ⟨pc,err⟩ := count_mismatch ran
  rw [pc] at tail
  rw [accepted tail] at err
  contradiction

theorem cleanup_ok (safe : SafeDrop cleanup) (ok : Accept h cleanup (some 30) mem s) :
    success (mem (.localSlot 0)) = true := by
  obtain ⟨r,ran,tail⟩ := ok.step
  obtain ⟨pc,slot⟩ := drop_error safe ran
  rw [pc] at tail
  obtain ⟨r',ran',tail'⟩ := tail.step
  obtain ⟨pc',slot'⟩ := finish_error ran'
  rw [pc'] at tail'
  rw [← slot,← slot']
  exact accepted tail'

theorem reject (safe : SafeDrop cleanup) (edge : j = 27 ∨ j = 37)
    (ok : Accept h cleanup (some j) mem s) : False := by
  obtain ⟨r,ran,tail⟩ := ok.step
  have bad : r.pc = some 30 ∧ success (r.heap (.localSlot 0)) = false := by
    rcases edge with rfl|rfl
    · exact incomplete ran
    exact invalid ran
  rw [bad.1] at tail
  exact Bool.noConfusion ((cleanup_ok safe tail).symm.trans bad.2)

theorem complete (safe : SafeDrop cleanup) (ok : Stored x base)
    (fr : Cursor x base mem n ds) (le : n ≤ x.ids.length)
    (lhs : mem (.localSlot 47) = .bits n) (rhs : mem (.localSlot 48) = .bits x.ids.length)
    (ran : block h cleanup method (raw method 24) mem s = some r)
    (tail : Accept h cleanup r.pc r.heap r.state) :
    Cursor x base r.heap n ds ∧ r.pc = some 28 ∧ n = x.ids.length := by
  obtain ⟨cur,pc⟩ := HayateRustUllbcOpenCompare.all_visited ok fr le lhs rhs ran
  split at pc
  · rw [pc] at tail
    exact (reject safe (.inl rfl) tail).elim
  exact ⟨cur,pc,by omega⟩

/-- Rust breaks the loop for a wrong width. The later comparison of
    the processed count with the query length excludes this path. -/
theorem no_break (safe : SafeDrop cleanup) (ok : Stored x base)
    (fr : Cursor x base mem n ds) (live : n < x.ids.length)
    (pass : Accept h cleanup (some 25) mem s) : False := by
  obtain ⟨r,ran,tail⟩ := pass.step
  obtain ⟨cur,pc⟩ := HayateRustUllbcOpenPush.leave_loop fr (.inr rfl) ran
  rw [pc] at tail
  obtain ⟨q,step,more⟩ := tail.step
  obtain ⟨cur',pc',lhs,rhs⟩ := HayateRustUllbcOpenLengths.total cur step
  rw [pc'] at more
  obtain ⟨_,go,last⟩ := more.step
  have eq := (complete safe ok cur' live.le lhs rhs go last).2.2
  exact live.ne eq

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenSuccess
