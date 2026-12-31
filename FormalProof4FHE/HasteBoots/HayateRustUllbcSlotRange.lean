module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlotFrame

@[expose] public section
/-!
# Distinguish yielded slots from the exhausted Rust iterator
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSlotRange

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

theorem request_index (fr : Loop x base read mem n)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 7 mem s r) :
    Advanced x base read n 7 r := by
  let m := movedHeap 7 (replace mem (.localSlot 8) (span n x.count))
  have moved : moves method 7 mem = some (request method 7 [ptr 8],m) := by
    conv => lhs; rw [← overwrite fr.iter]
    rfl
  have got : response codec p read s method 7 m [ptr 8] =
      some (HayateRustUllbcStackedServices.advance n x.count,s) := rfl
  rw [HayateRustUllbcStackedServices.advance] at got
  by_cases lt : n < x.count
  · rw [ite_eq_left lt] at got
    let change₀ := replace m (.localSlot 8) (span (n+1) x.count)
    obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := change₀) rfl
    refine ⟨pos,?_,trivial⟩
    rw [pos,heap]
    refine Phase.someIndex ⟨⟨?_,fr.arg⟩,fr.seen,rfl,lt⟩ rfl
    intro q inuse
    refine Eq.trans ?_ (fr.im q inuse)
    cases q <;> rfl
  rw [ite_eq_right lt] at got
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  refine ⟨pos,?_,trivial⟩
  rw [pos,heap]
  exact Phase.noIndex fr.seen rfl (Nat.le_antisymm fr.le (Nat.le_of_not_lt lt))

theorem continue_loop (fr : Active x base read mem n)
    (index : mem (.localSlot 9) = .data 194 (some 1) [.bits n])
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 8 mem s r) :
    Advanced x base read n 8 r := by
  let m := replace mem (.localSlot 9) (.data 194 (some 1) [.bits n])
  let f := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block f cleanup method (raw method 8) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite index]
    rfl
  rw [ex]
  refine ⟨by rw [successor,ite_eq_left fr.lt]; rfl,?_,trivial⟩
  refine Phase.chosen ⟨⟨?_,fr.arg⟩,fr.seen,fr.iter,fr.lt⟩ rfl
  intro q inuse
  refine Eq.trans ?_ (fr.im q inuse)
  cases q <;> rfl

theorem stop (seen : mem (.localSlot 3) = .vector (vector read x n))
    (index : mem (.localSlot 9) = .data 194 (some 0) []) (final : n = x.count)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 8 mem s r) :
    Advanced x base read n 8 r := by
  let m := replace mem (.localSlot 9) (.data 194 (some 0) [])
  let f := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block f cleanup method (raw method 8) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite index]
    rfl
  rw [ex]
  have le : ¬n < x.count := Nat.not_lt.mpr (Nat.le_of_eq final.symm)
  refine ⟨by rw [successor,ite_eq_right le]; rfl,?_,trivial⟩
  exact Phase.returning seen final

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSlotRange
