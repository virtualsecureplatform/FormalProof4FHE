module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindMoves
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindResult
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindBypass

@[expose] public section
/-!
# Recover the selected root branch and the exact child execution
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBindRoute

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
set_option maxHeartbeats 2000000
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
variable {n₀ d₀ : Nat} {bytes words : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardFrames (pop_flag)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcBindSites (Selected short warm)
open HayateRustUllbcForwardSites (sends)
open HayateRustUllbcContextFrame (afterMoves)
variable {idx size : Nat} {v₁ v₂ : Datum}
open HayateRustUllbcBindFrame (args plainTag liftTag groupTag Inputs Stage Work equal equal_eq)

open HayateRustUllbcForwardChoice (proceed)
open HayateRustUllbcBindChoice (test147_0 test147_1 test160_0 test160_1)
open HayateRustUllbcBindLabels (plain lift grouped)
open HayateRustUllbcBindResult (child)
open HayateRustUllbcDigestReturns (exported)
open HayateRustUllbcForwardResult (Called)

def Forwarded (lib : Imports S) (cleanup : Dispose) (fuel depth i j k : Nat)
    (base : Heap) (a b : Address) (idx size : Nat) (post : Heap) :=
  ∃ cur req after d last s t, depth = d+1 ∧ Work base cur a b idx size i (some j) ∧
    AtCall i j cur req after ∧
    run (handler lib cleanup fuel d) cleanup k fuel (some 0)
      (enter k after req.values) s = some (last,t) ∧
    ∀ z, last (.localSlot 0) = digest z → post (.localSlot 0) = digest z

theorem forward (sel : k ∈ HayateRustUllbcDigestReturns.methods)
    (work : Work base cur a b idx size i (some j))
    (got : Called lib cleanup fuel depth i j k cur post) :
    Forwarded lib cleanup fuel depth i j k base a b idx size post := by
  obtain ⟨req,after,d,last,ans,s,t,lower,atCall,frame,reply⟩ := got
  refine ⟨cur,req,after,d,last,s,t,lower,work,atCall,frame.executed,?_⟩
  intro z h
  have eq := Option.some.inj (frame.returned.symm.trans (exported sel h))
  rw [reply,eq]

theorem call_lift (safe : SafeDrop cleanup)
    (ran : run (handler lib cleanup fuel depth) cleanup 146 gas (some 0)
      (enter 146 base (args 146 a b idx size v₁ v₂)) s = some (post,s')) :
    Forwarded lib cleanup fuel depth 146 0 160 base a b idx size post := by
  have work := HayateRustUllbcBindFrame.initial (base := base) (a := a) (b := b)
    (idx := idx) (size := size) (v₁ := v₁) (v₂ := v₂) (i := 146) (by unfold Selected; decide +kernel)
  exact forward (by decide +kernel) work
    (child (i := 146) (j := 0) (k := 160) safe (by unfold Selected; decide +kernel) (by decide +kernel) ran)

theorem merge (which : i = 147 ∨ i = 160) (step : j = 2 ∨ j = 4)
    (frame : Inputs base mem a b idx size)
    (ran : run h cleanup i gas (some j) mem s = some (post,s')) :
    ∃ m t n, Inputs base m a b idx size ∧
      run h cleanup i n (some 5) m t = some (post,s') := by
  obtain ⟨n,r,step₀,rest⟩ := proceed ran
  obtain ⟨work,arc⟩ := HayateRustUllbcBindStep.jump which step frame step₀
  have pos : r.pc = some 5 := by
    rcases which with rfl|rfl <;> rcases step with rfl|rfl <;>
      simpa [HayateRustUllbcBindStep.arcs] using arc
  rw [pos] at rest
  exact ⟨_,_,n,work.toInputs,rest⟩

theorem choose (which : i = 147 ∨ i = 160) (si : idx < 2^32) (sn : size < 2^32)
    (frame : Inputs base mem a b idx size)
    (ran : run h cleanup i gas (some 0) mem s = some (post,s')) :
    ∃ m t n, Inputs base m a b idx size ∧
      run h cleanup i n (some (if size = 1 ∧ idx = 0 then 3 else 5))
        m t = some (post,s') := by
  obtain ⟨n,r,first,rest⟩ := proceed ran
  have got : Inputs base r.heap a b idx size ∧
      r.pc = some (if size = 1 then 1 else 2) := by
    rcases which with rfl|rfl
    · exact test147_0 frame sn first
    exact test160_0 frame sn first
  rw [got.2] at rest
  by_cases count : size = 1
  · rw [ite_eq_left count] at rest
    obtain ⟨n,u,second,tail⟩ := proceed rest
    have next₀ : Inputs base u.heap a b idx size ∧
        u.pc = some (if idx = 0 then 3 else 4) := by
      rcases which with rfl|rfl
      · exact test147_1 got.1 si second
      exact test160_1 got.1 si second
    rw [next₀.2] at tail
    by_cases zero : idx = 0
    · rw [ite_eq_left zero] at tail
      rw [ite_eq_left ⟨count,zero⟩]
      exact ⟨_,_,n,next₀.1,tail⟩
    rw [ite_eq_right zero] at tail
    rw [ite_eq_right (fun e => zero e.2)]
    exact merge which (.inr rfl) next₀.1 tail
  rw [ite_eq_right count] at rest
  rw [ite_eq_right (fun e => count e.1)]
  exact merge which (.inl rfl) got.1 rest

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBindRoute
