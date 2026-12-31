module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcContextMove

@[expose] public section
/-!
# Recover the context hash child and propagate its return through tuple cleanup
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcContextRoute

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
open HayateRustUllbcForwardFrames (Held)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (Globals Work Carry ordinary lifted modulus inherited)
open HayateRustUllbcForwardSites (Selected sends)
open HayateRustUllbcPhases (instructions)
open HayateRustUllbcForwardChoice (proceed)
open HayateRustUllbcForwardResult (Called child)
open HayateRustUllbcContextFrame (array plain_decimal lift_decimal)
open HayateRustUllbcDigestReturns (exported)
open HayateRustUllbcStack (Frame)

/-- The child is entered with the operands moved out of the wrapper.
    The successful tuple drop and return preserve its output. -/
def Forwarded (lib : Imports S) (cleanup : Dispose) (fuel depth i j k : Nat)
    (base : Heap) (a : Address) (post : Heap) :=
  ∃ cur req after d last s t, depth = d+1 ∧ Work i base a (some j) cur ∧
    AtCall i j cur req after ∧
    run (handler lib cleanup fuel d) cleanup k fuel (some 0)
      (enter k after req.values) s = some (last,t) ∧
    ∀ z, last (.localSlot 0) = digest z → post (.localSlot 0) = digest z

theorem forward (sel : k ∈ HayateRustUllbcDigestReturns.methods) (work : Work i base a (some j) cur)
    (got : Called lib cleanup fuel depth i j k cur post) :
    Forwarded lib cleanup fuel depth i j k base a post := by
  obtain ⟨req,after,d,last,ans,s,t,lower,atCall,frame,reply⟩ := got
  refine ⟨cur,req,after,d,last,s,t,lower,work,atCall,frame.executed,?_⟩
  intro z h
  have eq := Option.some.inj (frame.returned.symm.trans (exported sel h))
  rw [reply,eq]

theorem start (arity : (sourceBody i).arity = 1) :
    Start base a (enter i base [.pointer a none]) := by
  refine ⟨visible (mirror i base _),?_⟩
  exact HayateRustUllbcMirror.argument (k := 0) (v := .pointer a none) arity.symm rfl

theorem plain (safe : SafeDrop cleanup) (g : Globals base)
    (ran : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup plainContext.id gas (some 0) (enter plainContext.id base [.pointer a none])
      s = some (post,s')) :
    Forwarded (libraryAt codec full eval p orders read env) cleanup fuel depth
      plainContext.id 4 plainDigest.id base a post := by
  obtain ⟨_,r,first,rest⟩ := proceed ran
  obtain ⟨work,pos⟩ := array (start rfl) first
  rw [pos] at work rest
  cases work with
  | raised same => contradiction
  | slice _ h label slice =>
    obtain ⟨_,r,second,rest⟩ := proceed rest
    obtain ⟨work,pos⟩ := plain_decimal g h label slice second
    rw [pos] at work rest
    exact forward (by decide +kernel) work
      (child safe (by unfold Selected; decide +kernel) rfl rest)

theorem raised (safe : SafeDrop cleanup) (g : Globals base)
    (ran : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup liftContext.id gas (some 0) (enter liftContext.id base [.pointer a none])
      s = some (post,s')) :
    Forwarded (libraryAt codec full eval p orders read env) cleanup fuel depth
      liftContext.id 2 liftDigest.id base a post := by
  obtain ⟨_,r,first,rest⟩ := proceed ran
  obtain ⟨work,pos⟩ := lift_decimal g (start rfl) first
  rw [pos] at work rest
  exact forward (by decide +kernel) work
    (child safe (by unfold Selected; decide +kernel) rfl rest)

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcContextRoute
