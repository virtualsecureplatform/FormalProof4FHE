module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUniformBorrow

@[expose] public section
/-!
# The two result adapters and success discriminants in each checker
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUniformResults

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

theorem map_anchor (fr : LiveFrame x base mem)
    (val : mem (.localSlot 5) = wrapped x.anchor)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 2 mem s r) :
    Advanced f x base 0 2 r := by
  let m := replace mem (.localSlot 5) (wrapped x.anchor)
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) 2) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    cases f <;> rfl
  rw [ex]
  cases f <;> refine ⟨rfl,Phase.converted ⟨?_,fr.arg⟩ rfl rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem try_anchor (fr : LiveFrame x base mem)
    (val : mem (.localSlot 4) = mapped f x.anchor)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 4 mem s r) :
    Advanced f x base 0 4 r := by
  let m := replace mem (.localSlot 4) (mapped f x.anchor)
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) 4) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    cases f <;> rfl
  rw [ex]
  cases f <;> refine ⟨rfl,Phase.branch ⟨?_,fr.arg⟩ rfl rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem test_anchor (fr : LiveFrame x base mem)
    (val : mem (.localSlot 3) = tested f x.anchor)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 5 mem s r) :
    Advanced f x base 0 5 r := by
  let m := replace mem (.localSlot 3) (tested f x.anchor)
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) 5) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    cases f <;> rfl
  rw [ex]
  cases f <;> refine ⟨rfl,Phase.checked ⟨?_,fr.arg⟩ rfl rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem anchor_ok (fr : LiveFrame x base mem)
    (val : mem (.localSlot 3) = tested f x.anchor)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 6 mem s r) :
    Advanced f x base 0 6 r := by
  let m := replace mem (.localSlot 3) (tested f x.anchor)
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) 6) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    cases f <;> rfl
  rw [ex]
  cases f <;> refine ⟨rfl,Phase.gather ⟨⟨?_,fr.arg⟩,rfl⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem map_item (fr : Active f x base mem n)
    (val : mem (.localSlot (f.pick 41 28)) = wrapped (x.current f n))
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) (f.pick 31 23) mem s r) :
    Advanced f x base n (f.pick 31 23) r := by
  let m := replace mem (.localSlot (f.pick 41 28)) (wrapped (x.current f n))
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) (f.pick 31 23)) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    cases f <;> rfl
  rw [ex]
  cases f <;> refine ⟨rfl,Phase.mapped₁ ⟨⟨?_,fr.head⟩,fr.iter,fr.bound,fr.seen⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem try_item (fr : Active f x base mem n)
    (val : mem (.localSlot (f.pick 40 27)) = mapped f (x.current f n))
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) (f.pick 32 24) mem s r) :
    Advanced f x base n (f.pick 32 24) r := by
  let m := replace mem (.localSlot (f.pick 40 27)) (mapped f (x.current f n))
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) (f.pick 32 24)) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    cases f <;> rfl
  rw [ex]
  cases f <;> refine ⟨rfl,Phase.branch₁ ⟨⟨?_,fr.head⟩,fr.iter,fr.bound,fr.seen⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem test_item (fr : Active f x base mem n)
    (val : mem (.localSlot (f.pick 39 26)) = tested f (x.current f n))
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) (f.pick 33 25) mem s r) :
    Advanced f x base n (f.pick 33 25) r := by
  let m := replace mem (.localSlot (f.pick 39 26)) (tested f (x.current f n))
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) (f.pick 33 25)) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    cases f <;> rfl
  rw [ex]
  cases f <;> refine ⟨rfl,Phase.test ⟨⟨?_,fr.head⟩,fr.iter,fr.bound,fr.seen⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUniformResults
