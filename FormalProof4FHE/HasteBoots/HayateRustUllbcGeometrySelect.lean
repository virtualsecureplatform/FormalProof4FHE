module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryIter

@[expose] public section
/-!
# Width and variable accesses use the current row selected by role parity
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGeometrySelect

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

open HayateRustUllbcGeometryFields (load_width load_count)

/-- The role number, rather than a property of the parameter, selects
    the source or helper width predicate. -/
theorem parity (fr : Point x base mem n) (val : mem (.localSlot 35) = .bits n)
    (ran : block h cleanup method (raw method 27) mem s = some r) :
    Advanced x base n 27 r := by
  have lt := fr.bound
  have cases₀ : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rw [← overwrite val] at ran
  rcases cases₀ with rfl|rfl|rfl|rfl <;> cases ran
  · refine ⟨rfl,.even ⟨⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩,fr.pointer,fr.count₀⟩ rfl⟩
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  · refine ⟨rfl,.odd ⟨⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩,fr.pointer,fr.count₀⟩ (by decide)⟩
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  · refine ⟨rfl,.even ⟨⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩,fr.pointer,fr.count₀⟩ rfl⟩
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  refine ⟨rfl,.odd ⟨⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩,fr.pointer,fr.count₀⟩ (by decide)⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem read28 (st : Stored x base) (fr : Point x base mem n)
    (eq : n % 2 = 0)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 28 mem s r) :
    Advanced x base n 28 r := by
  let pre := replace mem (.localSlot 30) (x.ref n)
  let m := ((moves method 28 pre).map Prod.snd).getD pre
  have moved : moves method 28 mem = some (request method 28 [x.ref n],m) := by
    conv => lhs; rw [← overwrite fr.pointer]
    rfl
  have im : Mirror base m := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have got : response codec p read s method 28 m [x.ref n] =
      some (⟨.bits (x.rows n).width,[]⟩,s) := by
    change (HayateRustUllbcGeometryServices.matrixField m 1 [x.ref n]).map _ = _
    rw [load_width st im fr.bound]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  unfold Advanced
  rw [heap,pos]
  refine ⟨rfl,.source ⟨⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩,rfl,fr.count₀⟩ rfl eq⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem read29 (st : Stored x base) (fr : Point x base mem n)
    (ne : n % 2 ≠ 0)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 29 mem s r) :
    Advanced x base n 29 r := by
  let pre := replace mem (.localSlot 30) (x.ref n)
  let m := ((moves method 29 pre).map Prod.snd).getD pre
  have moved : moves method 29 mem = some (request method 29 [x.ref n],m) := by
    conv => lhs; rw [← overwrite fr.pointer]
    rfl
  have im : Mirror base m := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have got : response codec p read s method 29 m [x.ref n] =
      some (⟨.bits (x.rows n).width,[]⟩,s) := by
    change (HayateRustUllbcGeometryServices.matrixField m 1 [x.ref n]).map _ = _
    rw [load_width st im fr.bound]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  unfold Advanced
  rw [heap,pos]
  refine ⟨rfl,.helper ⟨⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩,rfl,fr.count₀⟩ rfl ne⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem read33 (st : Stored x base) (fr : Point x base mem n)
    (ne : n % 2 ≠ 0) (positive : 0 < (x.rows n).width)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 33 mem s r) :
    Advanced x base n 33 r := by
  let pre := replace mem (.localSlot 30) (x.ref n)
  let m := ((moves method 33 pre).map Prod.snd).getD pre
  have moved : moves method 33 mem = some (request method 33 [x.ref n],m) := by
    conv => lhs; rw [← overwrite fr.pointer]
    rfl
  have im : Mirror base m := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have got : response codec p read s method 33 m [x.ref n] =
      some (⟨.bits (x.rows n).width,[]⟩,s) := by
    change (HayateRustUllbcGeometryServices.matrixField m 1 [x.ref n]).map _ = _
    rw [load_width st im fr.bound]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  unfold Advanced
  rw [heap,pos]
  refine ⟨rfl,.limit ⟨⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩,rfl,fr.count₀⟩ rfl ne positive⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem read35 (st : Stored x base) (fr : Point x base mem n)
    (wide : Wide x n)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 35 mem s r) :
    Advanced x base n 35 r := by
  let pre := replace mem (.localSlot 30) (x.ref n)
  let m := ((moves method 35 pre).map Prod.snd).getD pre
  have moved : moves method 35 mem = some (request method 35 [x.ref n],m) := by
    conv => lhs; rw [← overwrite fr.pointer]
    rfl
  have im : Mirror base m := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have got : response codec p read s method 35 m [x.ref n] =
      some (⟨.bits (x.rows n).vars,[]⟩,s) := by
    change (HayateRustUllbcGeometryServices.matrixField m 0 [x.ref n]).map _ = _
    rw [load_count st im fr.bound]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  unfold Advanced
  rw [heap,pos]
  refine ⟨rfl,.count ⟨⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩,rfl,fr.count₀⟩ rfl wide⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGeometrySelect
