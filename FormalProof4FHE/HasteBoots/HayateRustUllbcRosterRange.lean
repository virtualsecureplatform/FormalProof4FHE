module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterState

@[expose] public section
/-!
# Follow the slice iterator and the exhausted return path
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRosterRange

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

open HayateRustUllbcRosterFrame
variable {f : Kind} {x : Batch} {e : Entry}
open HayateRustUllbcRosterState

theorem step_range (fr : Loop f x base mem n)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 9 mem s r) :
    Advanced f x base n 9 r := by
  let m := movedHeap f 9 (replace mem (.localSlot 7) (x.iterator n))
  have moved : moves (method f) 9 mem = some (request (method f) 9 [ptr 7],m) := by
    conv => lhs; rw [← overwrite fr.iter]
    cases f <;> rfl
  have got : response codec p read s (method f) 9 m [ptr 7] =
      some (HayateRustUllbcRosterServices.advance (optionId f) x.target x.rows.length n,s) := by
    cases f <;> rfl
  rw [HayateRustUllbcRosterServices.advance] at got
  by_cases lt : n < x.rows.length
  · rw [ite_eq_left lt] at got
    let more := replace m (.localSlot 7) (x.iterator (n+1))
    obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel)
      ran moved got (changed := more) rfl
    have atRow : x.rows[n]? = some x.rows[n] := List.getElem?_eq_getElem lt
    unfold Advanced
    rw [pos,heap]
    cases f <;> refine ⟨rfl,Phase.someIndex ⟨⟨?_⟩,fr.seen,rfl,atRow⟩ rfl⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
  rw [ite_eq_right lt] at got
  obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel)
    ran moved got (changed := m) rfl
  unfold Advanced
  rw [pos,heap]
  have done := Nat.le_antisymm fr.le (Nat.le_of_not_lt lt)
  cases f <;> exact ⟨rfl,Phase.noIndex fr.seen rfl done⟩

theorem next_row (fr : Active f x base mem n e) (index : mem (.localSlot 8) = yielded f x n)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 10 mem s r) :
    Advanced f x base n 10 r := by
  let m := replace mem (.localSlot 8) (yielded f x n)
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) 10) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite index]
    cases f <;> rfl
  have lt := (List.getElem?_eq_some_iff.mp fr.row).choose
  rw [ex,Advanced,successor,ite_eq_left lt]
  cases f <;> refine ⟨rfl,Phase.chosen ⟨⟨?_⟩,fr.seen,fr.iter,fr.row⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem stop (seen : mem (.localSlot 2) = .vector (prefixOf f x n))
    (index : mem (.localSlot 8) = exhausted f) (final : n = x.rows.length)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 10 mem s r) :
    Advanced f x base n 10 r := by
  let m := replace mem (.localSlot 8) (exhausted f)
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) 10) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite index]
    cases f <;> rfl
  rw [ex,Advanced,successor,ite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq final.symm))]
  cases f <;> exact ⟨rfl,Phase.returning seen final⟩

theorem returned (seen : mem (.localSlot 2) = .vector (prefixOf f x n))
    (final : n = x.rows.length)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 11 mem s r) :
    Advanced f x base n 11 r := by
  subst n
  rw [prefixOf,List.take_length] at seen
  let m := replace mem (.localSlot 2) (.vector (x.rows.map (Entry.pushed f)))
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) 11) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite seen]
    cases f <;> rfl
  rw [ex]
  cases f <;> exact ⟨rfl,Phase.done rfl⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRosterRange
