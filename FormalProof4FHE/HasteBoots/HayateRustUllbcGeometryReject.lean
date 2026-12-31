module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryState

@[expose] public section
/-!
# Incompatible widths or variable counts force an error return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryReject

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

def Accept (h : Handler S) (cleanup : Dispose) (pc : Option Nat) (mem : Heap) (s : S) :=
  ∃ gas post t, run h cleanup method gas pc mem s = some (post,t) ∧
    success (post (.localSlot 0)) = true

theorem Accept.step (ok : Accept h cleanup (some j) mem s) :
    ∃ r, block h cleanup method (raw method j) mem s = some r ∧
      Accept h cleanup r.pc r.heap r.state := by
  obtain ⟨gas,post,t,ran,ret⟩ := ok
  obtain ⟨n,r,one,tail⟩ := proceed ran
  exact ⟨r,one,n,post,t,tail,ret⟩

theorem Accept.final (ok : Accept h cleanup none mem s) :
    success (mem (.localSlot 0)) = true := by
  obtain ⟨gas,post,t,ran,ret⟩ := ok
  rw [run] at ran
  cases ran
  exact ret

theorem finish_error (ok : Accept h cleanup (some 17) mem s) :
    success (mem (.localSlot 0)) = true := by
  obtain ⟨r,run,tail⟩ := ok.step
  obtain ⟨cur,out,body,called,go⟩ := completed run
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  rw [show (raw method 17).exit = .ret from rfl,leave] at go
  obtain ⟨_,_,eq₀⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj eq₀)
  rw [← pc,← heap] at tail
  have final := tail.final
  cases body
  exact final

theorem bad_width (val : mem (.localSlot 7) = badWidth)
    (ok : Accept (handler (libraryAt codec full eval p orders read env) cleanup fuel depth) cleanup (some 4) mem s) : False := by
  obtain ⟨r₄,b₄,t₄⟩ := ok.step
  rw [← overwrite val] at b₄
  cases b₄
  obtain ⟨r₆,b₆,t₆⟩ := t₄.step
  cases b₆
  obtain ⟨r₈,b₈,t₈⟩ := t₆.step
  cases b₈
  obtain ⟨r₁,b₁,t₁⟩ := t₈.step
  cases b₁
  obtain ⟨r₂,b₂,t₂⟩ := t₁.step
  cases b₂
  have failed := finish_error t₂
  contradiction

theorem dropped (safe : SafeDrop cleanup)
    (ran : block h cleanup method (raw method 43) mem s = some r) :
    r.pc = some 45 ∧ r.heap (.localSlot 0) = mem (.localSlot 0) := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 43).exit = .drop (.slot 24 43040) 1592 45 5 := rfl
  rw [term,leave] at go
  obtain ⟨out,dropped,eq₀⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj eq₀)
  rw [← heap,HayateRustUllbcGuardTail.dropped safe rfl dropped]
  cases body
  exact ⟨pc.symm,rfl⟩

theorem written (ran : block h cleanup method (raw method 40) mem s = some r) :
    r.pc = some 43 ∧ success (r.heap (.localSlot 0)) = false := by
  cases val : mem (.localSlot 51) <;> rw [← overwrite val] at ran <;>
    cases ran <;> exact ⟨rfl,rfl⟩

theorem mismatch (safe : SafeDrop cleanup) (ok : Accept h cleanup (some 36) mem s) : False := by
  obtain ⟨r₁,b₁,t₁⟩ := ok.step
  obtain ⟨_,_,_,_,go⟩ := completed b₁
  have next : r₁.pc = some 40 := (Prod.mk.inj (Option.some.inj go)).1.symm
  rw [next] at t₁
  obtain ⟨r₂,b₂,t₂⟩ := t₁.step
  obtain ⟨p₂,err⟩ := written b₂
  rw [p₂] at t₂
  obtain ⟨r₃,b₃,t₃⟩ := t₂.step
  obtain ⟨p₃,eq⟩ := dropped safe b₃
  rw [p₃] at t₃
  obtain ⟨r₄,b₄,t₄⟩ := t₃.step
  cases b₄
  have bad := finish_error t₄
  change success (r₃.heap (.localSlot 0)) = true at bad
  rw [eq,err] at bad
  contradiction

theorem variables_mismatch (safe : SafeDrop cleanup)
    (ok : Accept h cleanup (some 41) mem s) : False := by
  obtain ⟨r,b,t⟩ := ok.step
  cases b
  exact mismatch safe t

theorem zero_helper (safe : SafeDrop cleanup)
    (ok : Accept h cleanup (some 34) mem s) : False := by
  obtain ⟨r₁,b₁,t₁⟩ := ok.step
  cases b₁
  obtain ⟨r₂,b₂,t₂⟩ := t₁.step
  cases b₂
  obtain ⟨r₃,b₃,t₃⟩ := t₂.step
  cases b₃
  exact mismatch safe t₃

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryReject
