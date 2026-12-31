module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenCompare

@[expose] public section
/-!
# Allocate the leaf buffer and project the exact block and length
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenSelect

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
variable {x : Packet} {f : Nat → List Datum → Output}

theorem capacity (ok : Stored x base) (fr : Frame x base mem) (len₀ : mem (.localSlot 19) = .bits x.ids.length)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 11 mem s r) :
    Frame x base r.heap ∧ r.pc = some 13 ∧ r.heap (.localSlot 18) = .vector [] := by
  let m := afterMoves method 11 (replace mem (.localSlot 19) (.bits x.ids.length))
  have moved : moves method 11 mem = some (request method 11 [.bits x.ids.length],m) := by
    conv => lhs; rw [← overwrite len₀]
    rfl
  have got : response codec p read s method 11 m [.bits x.ids.length] =
      some (⟨.vector [],[]⟩,s) := by
    change (HayateRustUllbcVectors.eval m .withCapacity [.bits x.ids.length]).map _ = _
    rw [HayateRustUllbcVectors.eval,ite_eq_left ok.length]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  rw [heap,pos]
  refine ⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,rfl,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem start (fr : Frame x base mem) (empty : mem (.localSlot 18) = .vector [])
    (ran : block h cleanup method (raw method 13) mem s = some r) :
    Cursor x base r.heap 0 [] ∧ r.pc = some 14 := by
  cases ran
  refine ⟨⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,rfl,empty⟩,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl


theorem select (ok : Stored x base) (fr : Cursor x base mem n ds)
    (hit : x.rows[n]? = some row)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 19 mem s r) :
    Cursor x base r.heap n ds ∧ r.pc = some 21 ∧
      r.heap (.localSlot 27) = .pointer (x.atRow n) none := by
  let m := afterMoves method 19 (replace (replace mem (.localSlot 21) (.bits n))
    (.localSlot 10) (.pointer x.opened none))
  have moved : moves method 19 mem =
      some (request method 19 [.pointer x.blocks none,.bits n],m) := by
    conv => lhs; rw [← overwrite fr.borrows,← overwrite fr.index]
    rfl
  have im : Mirror base m := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have read₀ : items m x.blocks = some (x.rows.map Datum.vector) := by
    rw [items,HayateRustUllbcOpenLoads.blocks_load ok im fr.some₀]
    simp
    exact ok.count
  have got : response codec p read s method 19 m [.pointer x.blocks none,.bits n] =
      some (⟨.pointer (x.atRow n) none,[]⟩,s) := by
    change (HayateRustUllbcVectors.element m x.blocks n).map _ = _
    rw [HayateRustUllbcVectors.element,read₀]
    simp only [Option.bind_eq_bind,Option.bind_some,List.getElem?_map,hit]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  rw [heap,pos]
  refine ⟨⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,rfl⟩,rfl,fr.leaves⟩,rfl,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem width_of_row (ok : Stored x base) (fr : Cursor x base mem n ds)
    (hit : x.rows[n]? = some row) (picked : mem (.localSlot 27) = .pointer (x.atRow n) none)
    (ran : block h cleanup method (raw method 21) mem s = some r) :
    Cursor x base r.heap n ds ∧ r.pc = some 23 ∧
      r.heap (.localSlot 26) = .pointer (x.atRow n) none ∧ r.heap (.localSlot 31) = .bits row.length := by
  let m := afterMoves method 21 (replace mem (.localSlot 27) (.pointer (x.atRow n) none))
  have moved : moves method 21 mem =
      some (request method 21 [.pointer (x.atRow n) none],m) := by
    conv => lhs; rw [← overwrite picked]
    rfl
  have im : Mirror base m := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  obtain ⟨heap,pos⟩ := HayateRustUllbcOpenSize.measured (.inr rfl) ran moved
    (HayateRustUllbcOpenLoads.row_load ok im fr.some₀ hit)
  rw [heap,pos]
  refine ⟨⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,fr.index,fr.leaves⟩,rfl,rfl,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenSelect
