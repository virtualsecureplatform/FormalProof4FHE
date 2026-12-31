module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcKeyState

@[expose] public section
/-!
# A mismatched public key context can return only Err
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcKeyReject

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


open HayateRustUllbcKeyServices (columns shifted_columns)
open HayateRustUllbcKeyFrame
variable {x : Input} {f : Side}
open HayateRustUllbcKeyState

def Accept (h : Handler S) (cleanup : Dispose) (f : Side) (pc : Option Nat) (mem : Heap) (s : S) :=
  ∃ gas post t, run h cleanup (method f) gas pc mem s = some (post,t) ∧
    success (post (.localSlot 0)) = true

theorem Accept.step (ok : Accept h cleanup f (some j) mem s) :
    ∃ r, block h cleanup (method f) (raw (method f) j) mem s = some r ∧
      Accept h cleanup f r.pc r.heap r.state := by
  obtain ⟨gas,post,t,ran,ret⟩ := ok
  obtain ⟨n,r,one,tail⟩ := proceed ran
  exact ⟨r,one,n,post,t,tail,ret⟩

theorem Accept.final (ok : Accept h cleanup f none mem s) :
    success (mem (.localSlot 0)) = true := by
  obtain ⟨gas,post,t,ran,ret⟩ := ok
  rw [run] at ran
  cases ran
  exact ret

theorem error_exit (ran : block h cleanup (method f)
    (raw (method f) 17) mem s = some r) :
    r.pc = none ∧ r.heap (.localSlot 0) = mem (.localSlot 0) := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq : cur = out := by cases f <;> exact (Prod.mk.inj (Option.some.inj called)).1
  subst out
  rw [show (raw (method f) 17).exit = .ret by cases f <;> rfl,leave] at go
  obtain ⟨_,_,eq₀⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj eq₀)
  rw [← heap]
  cases f <;> cases body <;> exact ⟨pc.symm,rfl⟩

theorem error_written (ran : block h cleanup (method f)
    (raw (method f) 19) mem s = some r) :
    r.pc = some 17 ∧ success (r.heap (.localSlot 0)) = false := by
  cases val : mem (.localSlot (f.pick 16 15)) <;> rw [← overwrite val] at ran <;>
    cases f <;> cases ran <;> exact ⟨rfl,rfl⟩

theorem error_call (ran : block h cleanup (method f)
    (raw (method f) 15) mem s = some r) :
    r.pc = some 19 := by
  obtain ⟨_,_,_,_,go⟩ := completed ran
  cases f <;> exact (Prod.mk.inj (Option.some.inj go)).1.symm

theorem error_start (val : mem (.localSlot 6) = tested f z)
    (ran : block h cleanup (method f) (raw (method f) 12) mem s = some r) :
    r.pc = some 15 := by
  rw [← overwrite val] at ran
  cases f <;> cases ran <;> rfl

/-- Both error constructors are opaque here. Whatever they return,
    the following aggregate is Err and cannot give an accepted result. -/
theorem rejected (val : mem (.localSlot 6) = tested f z)
    (ok : Accept h cleanup f (some 12) mem s) : False := by
  obtain ⟨r₁,b₁,t₁⟩ := ok.step
  rw [error_start val b₁] at t₁
  obtain ⟨r₂,b₂,t₂⟩ := t₁.step
  rw [error_call b₂] at t₂
  obtain ⟨r₃,b₃,t₃⟩ := t₂.step
  obtain ⟨p₃,err⟩ := error_written b₃
  rw [p₃] at t₃
  obtain ⟨r₄,b₄,t₄⟩ := t₃.step
  obtain ⟨p₄,keep₄⟩ := error_exit b₄
  rw [p₄] at t₄
  have good := t₄.final
  rw [keep₄,err] at good
  contradiction

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcKeyReject
