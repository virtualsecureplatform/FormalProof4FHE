module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenSize

@[expose] public section
/-!
# Identify the query slice counts at all four reads
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenLengths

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

theorem expected_count (fr : Frame x base mem)
    (len : mem (.localSlot 13) = .bits x.rows.length)
    (ran : block h cleanup method (raw method 4) mem s = some r) :
    Frame x base r.heap ∧ r.pc = some 6 ∧ r.heap (.localSlot 13) = .bits x.rows.length ∧
      r.heap (.localSlot 15) = .bits x.ids.length := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  let m := edit mem
    [(14,.vacant),(15,.vacant),(16,.vacant)]
  change (step m (.assign (.slot 16 56194) (.ref .shared (.deref (.slot 6 30711) 30708)
    (.copy (.metadata (.slot 6 30711) 827)))) >>= some) = some cur at body
  have label : m (.localSlot 6) = .pointer (address push x.indices) (some x.ids.length) := fr.ids
  rw [reborrow label] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  obtain ⟨pc₀,mem₀⟩ := Prod.mk.inj (Option.some.inj go)
  rw [← pc₀,← mem₀]
  refine ⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,rfl,len,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem capacity (fr : Frame x base mem)
    (ran : block h cleanup method (raw method 8) mem s = some r) :
    Frame x base r.heap ∧ r.pc = some 11 ∧
      r.heap (.localSlot 19) = .bits x.ids.length := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  let m := edit mem
    [(15,.vacant),(13,.vacant),(12,.vacant),(18,.vacant),(19,.vacant),(20,.vacant)]
  change (step m (.assign (.slot 20 60708) (.ref .shared (.deref (.slot 6 30711) 30708)
    (.copy (.metadata (.slot 6 30711) 827)))) >>= some) = some cur at body
  have label : m (.localSlot 6) = .pointer (address push x.indices) (some x.ids.length) := fr.ids
  rw [reborrow label] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  obtain ⟨pc₀,mem₀⟩ := Prod.mk.inj (Option.some.inj go)
  rw [← pc₀,← mem₀]
  refine ⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,rfl,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem guard (fr : Cursor x base mem n ds)
    (ran : block h cleanup method (raw method 14) mem s = some r) :
    Cursor x base r.heap n ds ∧ r.pc = some 16 ∧ r.heap (.localSlot 23) = .bits n ∧
      r.heap (.localSlot 24) = .bits x.ids.length := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite fr.index] at body
  let m := edit (replace mem (.localSlot 21) (.bits n))
    [(22,.vacant),(23,.vacant),(23,.bits n),(24,.vacant),(25,.vacant)]
  change (step m (.assign (.slot 25 49976) (.ref .shared (.deref (.slot 6 30711) 30708)
    (.copy (.metadata (.slot 6 30711) 827)))) >>= some) = some cur at body
  have label : m (.localSlot 6) = .pointer (address push x.indices) (some x.ids.length) := fr.ids
  rw [reborrow label] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  obtain ⟨pc₀,mem₀⟩ := Prod.mk.inj (Option.some.inj go)
  rw [← pc₀,← mem₀]
  refine ⟨⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,rfl,fr.leaves⟩,rfl,rfl,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem total (fr : Cursor x base mem n ds)
    (ran : block h cleanup method (raw method 22) mem s = some r) :
    Cursor x base r.heap n ds ∧ r.pc = some 24 ∧ r.heap (.localSlot 47) = .bits n ∧
      r.heap (.localSlot 48) = .bits x.ids.length := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite fr.index] at body
  let m := edit (replace mem (.localSlot 21) (.bits n))
    [(22,.vacant),(46,.vacant),(47,.vacant),(47,.bits n),(48,.vacant),(49,.vacant)]
  change (step m (.assign (.slot 49 73969) (.ref .shared (.deref (.slot 6 30711) 30708)
    (.copy (.metadata (.slot 6 30711) 827)))) >>= some) = some cur at body
  have label : m (.localSlot 6) = .pointer (address push x.indices) (some x.ids.length) := fr.ids
  rw [reborrow label] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  obtain ⟨pc₀,mem₀⟩ := Prod.mk.inj (Option.some.inj go)
  rw [← pc₀,← mem₀]
  refine ⟨⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,rfl,fr.leaves⟩,rfl,rfl,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenLengths
