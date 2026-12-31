module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenReject

@[expose] public section
/-!
# Keep the exact returned borrow or error across the digest-vector drop
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenDrop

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

theorem drop_error (safe : SafeDrop cleanup)
    (ran : block h cleanup method (raw method 30) mem s = some r) :
    r.pc = some 33 ∧ r.heap (.localSlot 0) = mem (.localSlot 0) := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 30).exit = .drop (.slot 18 4687) 1129 33 17 := rfl
  rw [term,leave] at go
  obtain ⟨out,dropped,eq₀⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj eq₀)
  rw [← heap,HayateRustUllbcGuardTail.dropped safe (by decide) dropped]
  cases body
  exact ⟨pc.symm,rfl⟩

theorem finish_error (ran : block h cleanup method (raw method 33) mem s = some r) :
    r.pc = some 9 ∧ r.heap (.localSlot 0) = mem (.localSlot 0) := by
  cases ran
  exact ⟨rfl,rfl⟩

theorem drop_success (safe : SafeDrop cleanup) (fr : Frame x base mem)
    (ran : block h cleanup method (raw method 36) mem s = some r) :
    r.pc = some 39 ∧ r.heap (.localSlot 0) = x.returned := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 36).exit = .drop (.slot 18 4687) 1129 39 17 := rfl
  rw [term,leave] at go
  obtain ⟨out,dropped,eq₀⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj eq₀)
  rw [← heap,HayateRustUllbcGuardTail.dropped safe (by decide) dropped]
  rw [← overwrite fr.borrows] at body
  cases body
  exact ⟨pc.symm,rfl⟩

theorem finish (at₀ : j = 9 ∨ j = 39)
    (ran : block h cleanup method (raw method j) mem s = some r) :
    r.pc = none ∧ r.heap (.localSlot 0) = mem (.localSlot 0) := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have term : (raw method j).exit = .ret := by rcases at₀ with rfl|rfl <;> rfl
  rw [term] at called
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  rw [term,leave] at go
  obtain ⟨_,_,eq₀⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj eq₀)
  rw [← heap]
  rcases at₀ with rfl|rfl <;> cases body <;> exact ⟨pc.symm,rfl⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenDrop
