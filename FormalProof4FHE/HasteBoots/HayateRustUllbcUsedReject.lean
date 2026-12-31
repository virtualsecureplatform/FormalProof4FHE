module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedState

@[expose] public section
/-!
# Excluding the empty, nonuniform and inconsistent-alias error paths
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedReject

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
variable {idx : Nat} {expected dg : Output}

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


open HayateRustUllbcRosterFrame (Entry Batch answerOf)
open HayateRustUllbcUsedServices (canonical)

open HayateRustUllbcUsedModel
variable {f : Backend} {x : Data} {e : Entry} {use : Bool} {js : List Nat}
    {as₀ bs : List Nat} {prior : Output}

open HayateRustUllbcUsedFrame
open HayateRustUllbcUsedProperties (lookup_valid checked_valid skip more fresh found)
open HayateRustUllbcUsedServices (scan nextRow)
local notation "pick" => HayateRustUllbcUsedServices.index
variable {m : Nat}

open HayateRustUllbcUsedState

def Accept (f : Backend) (h : Handler S) (cleanup : Dispose) (pc : Option Nat) (mem : Heap) (s : S) :=
  ∃ gas post t, run h cleanup (method f) gas pc mem s = some (post,t) ∧
    success (post (.localSlot 0)) = true

theorem Accept.step (ok : Accept f h cleanup (some j) mem s) :
    ∃ r, block h cleanup (method f) (raw (method f) j) mem s = some r ∧
      Accept f h cleanup r.pc r.heap r.state := by
  obtain ⟨gas,post,t,ran,ret⟩ := ok
  obtain ⟨n,r,one,tail⟩ := proceed ran
  exact ⟨r,one,n,post,t,tail,ret⟩

theorem Accept.final (ok : Accept f h cleanup none mem s) :
    success (mem (.localSlot 0)) = true := by
  obtain ⟨gas,post,t,ran,ret⟩ := ok
  rw [run] at ran
  cases ran
  exact ret

theorem finish_error (ok : Accept f h cleanup (some 24) mem s) :
    success (mem (.localSlot 0)) = true := by
  obtain ⟨r,run,tail⟩ := ok.step
  obtain ⟨cur,out,body,called,go⟩ := completed run
  have eq : cur = out := by cases f <;> exact (Prod.mk.inj (Option.some.inj called)).1
  subst out
  rw [show (raw (method f) 24).exit = .ret by cases f <;> rfl,leave] at go
  obtain ⟨_,_,eq₀⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj eq₀)
  rw [← pc,← heap] at tail
  have final := tail.final
  cases f <;> cases body <;> exact final

theorem dropped (safe : SafeDrop cleanup) (ok : Accept f h cleanup (some 22) mem s)
    (bad : success (mem (.localSlot 0)) = false) : False := by
  obtain ⟨r,ran,tail⟩ := ok.step
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq : cur = out := by cases f <;> exact (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw (method f) 22).exit = .drop (.slot 4 4199) 978 24 5 := by
    cases f <;> rfl
  rw [term,leave] at go
  obtain ⟨out,dropped,eq₀⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj eq₀)
  rw [← pc,← heap] at tail
  have yes := finish_error tail
  rw [HayateRustUllbcGuardTail.dropped safe rfl dropped] at yes
  have eq₀ : success (mem (.localSlot 0)) = true := by
    cases f <;> cases body <;> exact yes
  exact Bool.noConfusion (bad.symm.trans eq₀)

theorem partial_result (safe : SafeDrop cleanup) (ok : Accept f h cleanup (some 36) mem s)
    (bad : success (mem (.localSlot 0)) = false) : False := by
  obtain ⟨r,ran,tail⟩ := ok.step
  cases f <;> cases ran <;> exact dropped safe tail bad

theorem empty_return (ran : block h cleanup (method f) (raw (method f) 20) mem s = some r) :
    r.pc = some 22 ∧ success (r.heap (.localSlot 0)) = false := by
  cases val : mem (.localSlot 73) <;> rw [← overwrite val] at ran <;>
    cases f <;> cases ran <;> exact ⟨rfl,rfl⟩

theorem empty (safe : SafeDrop cleanup) (ok : Accept f h cleanup (some 16) mem s) : False := by
  obtain ⟨r₁,b₁,t₁⟩ := ok.step
  obtain ⟨_,_,_,_,go⟩ := completed b₁
  have next : r₁.pc = some 20 := by cases f <;> exact (Prod.mk.inj (Option.some.inj go)).1.symm
  rw [next] at t₁
  obtain ⟨r₂,b₂,t₂⟩ := t₁.step
  obtain ⟨p₂,err⟩ := empty_return b₂
  rw [p₂] at t₂
  exact dropped safe t₂ err

theorem context_return (ran : block h cleanup (method f) (raw (method f) 40) mem s = some r) :
    r.pc = some 36 ∧ success (r.heap (.localSlot 0)) = false := by
  cases val : mem (.localSlot 35) <;> rw [← overwrite val] at ran <;>
    cases f <;> cases ran <;> exact ⟨rfl,rfl⟩

theorem context (safe : SafeDrop cleanup) (ok : Accept f h cleanup (some 37) mem s) : False := by
  obtain ⟨r₁,b₁,t₁⟩ := ok.step
  obtain ⟨_,_,_,_,go⟩ := completed b₁
  have next : r₁.pc = some 40 := by cases f <;> exact (Prod.mk.inj (Option.some.inj go)).1.symm
  rw [next] at t₁
  obtain ⟨r₂,b₂,t₂⟩ := t₁.step
  obtain ⟨p₂,err⟩ := context_return b₂
  rw [p₂] at t₂
  exact partial_result safe t₂ err

theorem alias_return (ran : block h cleanup (method f) (raw (method f) 53) mem s = some r) :
    r.pc = some 36 ∧ success (r.heap (.localSlot 0)) = false := by
  cases val : mem (.localSlot 64) <;> rw [← overwrite val] at ran <;>
    cases f <;> cases ran <;> exact ⟨rfl,rfl⟩

theorem inconsistent (safe : SafeDrop cleanup) (ok : Accept f h cleanup (some 52) mem s) : False := by
  obtain ⟨r₁,b₁,t₁⟩ := ok.step
  obtain ⟨_,_,_,_,go⟩ := completed b₁
  have next : r₁.pc = some 53 := by cases f <;> exact (Prod.mk.inj (Option.some.inj go)).1.symm
  rw [next] at t₁
  obtain ⟨r₂,b₂,t₂⟩ := t₁.step
  obtain ⟨p₂,err⟩ := alias_return b₂
  rw [p₂] at t₂
  exact partial_result safe t₂ err

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedReject
