module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryWords

@[expose] public section
/-!
# Recover compatible trusted widths and dimensions at each matrix call
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryCompare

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


open HayateRustUllbcGeometryServices (dimensions dims validWidth defined short variablesFor
  ownedArray successDims badWidth enumerated someItem noItem pair)
open HayateRustUllbcGeometryFrame
variable {x : Input}
open HayateRustUllbcGeometryState

open HayateRustUllbcGeometryWords (eq_flag le_flag pos_flag ne_flag aboveWord differentWord)
open HayateRustUllbcGeometryReject (Accept zero_helper mismatch variables_mismatch)

theorem source_eq (st : Stored x base) (fr : Point x base mem n)
    (slot₀ : mem (.localSlot 37) = .bits (x.rows n).width)
    (eq : n % 2 = 0)
    (ran : block h cleanup method (raw method 30) mem s = some r) :
    Advanced x base n 30 r := by
  rw [← overwrite slot₀,← overwrite fr.width] at ran
  cases ran
  refine ⟨rfl,.decision ⟨⟨⟨?_,rfl,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩,fr.pointer,fr.count₀⟩ (eq_flag st fr.bound eq)⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem helper_le (st : Stored x base) (fr : Point x base mem n)
    (slot₀ : mem (.localSlot 43) = .bits (x.rows n).width)
    (ne : n % 2 ≠ 0) (positive : 0 < (x.rows n).width)
    (ran : block h cleanup method (raw method 37) mem s = some r) :
    Advanced x base n 37 r := by
  rw [← overwrite slot₀,← overwrite fr.width] at ran
  cases ran
  refine ⟨rfl,.pending ⟨⟨⟨?_,rfl,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩,fr.pointer,fr.count₀⟩ (le_flag st fr.bound ne positive)⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem join (fr : Point x base mem n) (mark : mem (.localSlot 32) = widthFlag x n)
    (ran : block h cleanup method (raw method 38) mem s = some r) :
    Advanced x base n 38 r := by
  cases ran
  refine ⟨rfl,.decision ⟨⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩,fr.pointer,fr.count₀⟩ mark⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem choice (safe : SafeDrop cleanup) (fr : Point x base mem n)
    (mark : mem (.localSlot 32) = widthFlag x n)
    (ran : block h cleanup method (raw method 32) mem s = some r)
    (ok : Valid x ∨ Accept h cleanup r.pc r.heap r.state) :
    Advanced x base n 32 r := by
  rw [← overwrite mark,widthFlag] at ran
  split at ran
  · rename_i wide
    cases ran
    refine ⟨rfl,.vars ⟨⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩,fr.pointer,fr.count₀⟩ wide⟩
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  rename_i bad
  rcases ok with all|tail
  · exact (bad (all.2 n fr.bound).1).elim
  cases ran
  exact (mismatch safe tail).elim

theorem positive (safe : SafeDrop cleanup) (st : Stored x base) (fr : Point x base mem n)
    (val : mem (.localSlot 41) = .bits (x.rows n).width) (ne : n % 2 ≠ 0)
    (ran : block h cleanup method (raw method 31) mem s = some r)
    (ok : Valid x ∨ Accept h cleanup r.pc r.heap r.state) :
    Advanced x base n 31 r := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  rw [← overwrite val] at body
  have flag : cur (.localSlot 40) = .bits (aboveWord (x.rows n).width) := by
    cases body
    rfl
  rw [pos_flag st fr.bound] at flag
  rw [← overwrite flag] at go
  split at go
  · rename_i pos
    obtain ⟨loc,heap⟩ := Prod.mk.inj (Option.some.inj go)
    unfold Advanced
    rw [← loc,← heap]
    cases body
    refine ⟨rfl,.upper ⟨⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩,fr.pointer,fr.count₀⟩ ne pos⟩
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  rename_i bad
  rcases ok with all|tail
  · have wide := (all.2 n fr.bound).1
    rw [Wide,ite_eq_right ne] at wide
    exact (bad wide.1).elim
  have next : r.pc = some 34 := (Prod.mk.inj (Option.some.inj go)).1.symm
  rw [next] at tail
  exact (zero_helper safe tail).elim

theorem match_count (safe : SafeDrop cleanup) (st : Stored x base) (fr : Point x base mem n)
    (val : mem (.localSlot 48) = .bits (x.rows n).vars) (wide : Wide x n)
    (ran : block h cleanup method (raw method 39) mem s = some r)
    (ok : Valid x ∨ Accept h cleanup r.pc r.heap r.state) :
    Advanced x base n 39 r := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  rw [← overwrite val,← overwrite fr.count₀] at body
  have flag : cur (.localSlot 47) = .bits (differentWord (x.rows n).vars (x.dimAt n)) := by
    cases body
    rfl
  rw [ne_flag st fr.bound] at flag
  rw [← overwrite flag] at go
  split at go
  · rename_i same
    obtain ⟨loc,heap⟩ := Prod.mk.inj (Option.some.inj go)
    unfold Advanced
    rw [← loc,← heap]
    cases body
    refine ⟨rfl,.item ⟨⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩,fr.pointer,rfl⟩ ⟨wide,same⟩⟩
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  rename_i bad
  rcases ok with all|tail
  · exact (bad (all.2 n fr.bound).2).elim
  have next : r.pc = some 41 := (Prod.mk.inj (Option.some.inj go)).1.symm
  rw [next] at tail
  exact (variables_mismatch safe tail).elim

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryCompare
