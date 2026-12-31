module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryStart

@[expose] public section
/-!
# The four parameter and dimension pairs in the setup loop
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryIter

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

open HayateRustUllbcGeometryFields (body72_10)

theorem collect (st : Stored x base) (fr : ReadyFrame x base mem) (ok : Regular x)
    (val : mem (.localSlot 5) = dims x.counts)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 10 mem s r) :
    Advanced x base 0 10 r := by
  rw [Ran,block,← List.take_append_drop 17 (raw method 10).body,
    List.foldlM_append,body72_10 st fr.toLive] at ran
  cases ran
  refine ⟨rfl,.zip ⟨?_,fr.width,ok,fun i hi => (Nat.not_lt_zero i hi).elim⟩ rfl rfl val⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem prepare14 (fr : Held x base mem 0)
    (val : mem (.localSlot 17) = ownedArray x.refs) (counts : mem (.localSlot 5) = dims x.counts)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 14 mem s r) :
    Advanced x base 0 14 r := by
  rw [← overwrite val,← overwrite counts] at ran
  cases ran
  refine ⟨rfl,.number ⟨?_,fr.width,fr.regular,fr.seen⟩ rfl rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem prepare16 (fr : Held x base mem 0)
    (val : mem (.localSlot 16) = ownedArray x.pairs)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 16 mem s r) :
    Advanced x base 0 16 r := by
  rw [← overwrite val] at ran
  cases ran
  refine ⟨rfl,.iter ⟨?_,fr.width,fr.regular,fr.seen⟩ rfl rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem prepare18 (fr : Held x base mem 0)
    (val : mem (.localSlot 15) = x.iterator 0)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 18 mem s r) :
    Advanced x base 0 18 r := by
  rw [← overwrite val] at ran
  cases ran
  refine ⟨rfl,.start ⟨?_,fr.width,fr.regular,fr.seen⟩ rfl rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem prepare19 (fr : Held x base mem 0)
    (val : mem (.localSlot 14) = x.iterator 0)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 19 mem s r) :
    Advanced x base 0 19 r := by
  rw [← overwrite val] at ran
  cases ran
  refine ⟨rfl,.loop ⟨⟨?_,fr.width,fr.regular,fr.seen⟩,rfl,by decide⟩⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem iterate (fr : Loop x base mem n)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 20 mem s r) :
    Advanced x base n 20 r := by
  have atIter := fr.iter
  by_cases lt : n < 4
  · rw [Input.iterator,current x lt] at atIter
    rw [← overwrite atIter] at ran
    cases ran
    refine ⟨rfl,.more ⟨⟨?_,fr.width,fr.regular,fr.seen⟩,rfl,lt⟩ rfl⟩
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have stop := Nat.le_antisymm fr.bound (Nat.le_of_not_lt lt)
  subst n
  rw [← overwrite atIter] at ran
  cases ran
  exact ⟨rfl,.empty rfl rfl ⟨fr.regular,fr.seen⟩⟩

theorem more (fr : Active x base mem n)
    (val : mem (.localSlot 25) = slot x n)
    (ran : block h cleanup method (raw method 22) mem s = some r) :
    Advanced x base n 22 r := by
  rw [← overwrite val] at ran
  cases ran
  refine ⟨(ite_eq_left fr.bound).symm,.row ⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩ rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem empty (all : Valid x) (val : mem (.localSlot 25) = noItem)
    (ran : block h cleanup method (raw method 22) mem s = some r) :
    Advanced x base 4 22 r := by
  rw [← overwrite val] at ran
  cases ran
  exact ⟨rfl,.drop rfl all⟩

theorem cleared (all : Valid x)
    (ran : block h cleanup method (raw method 24) mem s = some r) :
    Advanced x base 4 24 r := by
  obtain ⟨cur,out,_,_,go⟩ := completed ran
  have term : (raw method 24).exit = .drop (.slot 24 43040) 1592 26 5 := rfl
  rw [term,leave] at go
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp go
  have pc := (Prod.mk.inj (Option.some.inj done)).1.symm
  unfold Advanced
  rw [pc]
  exact ⟨rfl,.exit rfl all⟩

theorem finish (all : Valid x)
    (ran : block h cleanup method (raw method 26) mem s = some r) :
    Advanced x base n 26 r := by
  cases ran
  exact ⟨rfl,.done rfl all⟩

theorem unpack (fr : Active x base mem n) (val : mem (.localSlot 25) = slot x n)
    (ran : block h cleanup method (raw method 25) mem s = some r) :
    Advanced x base n 25 r := by
  rw [← overwrite val] at ran
  cases ran
  refine ⟨rfl,.parity ⟨⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩,rfl,rfl⟩ rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryIter
