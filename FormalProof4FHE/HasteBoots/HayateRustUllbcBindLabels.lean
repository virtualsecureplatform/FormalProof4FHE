module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindFrame

@[expose] public section
/-!
# Obtain the three borrowed WHIR labels from the actual array and slice calls
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBindLabels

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

theorem plain (frame : Inputs base mem a b idx size)
    (ran : Ran codec full eval p orders read env cleanup fuel depth 147 5 mem s r) :
    Work base r.heap a b idx size 147 r.pc ∧ r.pc = some 7 := by
  let m := afterMoves 147 5 mem
  have moved : moves 147 5 mem = some (request 147 5 [ptr 19],m) := rfl
  have ok : response codec p read s 147 5 m [ptr 19] =
      some (⟨view 19 35,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  rw [heap,pos]
  refine ⟨⟨⟨?_,frame.one,frame.two,frame.three,frame.four⟩,.plain rfl rfl⟩,rfl⟩
  intro q
  refine Eq.trans ?_ (frame.im q)
  cases q <;> rfl

theorem lift (frame : Inputs base mem a b idx size)
    (ran : Ran codec full eval p orders read env cleanup fuel depth 160 3 mem s r) :
    Work base r.heap a b idx size 160 r.pc ∧ r.pc = some 7 := by
  let m := afterMoves 160 3 mem
  have moved : moves 160 3 mem = some (request 160 3 [ptr 31],m) := rfl
  have ok : response codec p read s 160 3 m [ptr 31] =
      some (⟨view 31 33,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  rw [heap,pos]
  refine ⟨⟨⟨?_,frame.one,frame.two,frame.three,frame.four⟩,.lift rfl rfl rfl⟩,rfl⟩
  intro q
  refine Eq.trans ?_ (frame.im q)
  cases q <;> rfl

theorem grouped (frame : Inputs base mem a b idx size)
    (ran : Ran codec full eval p orders read env cleanup fuel depth 160 5 mem s r) :
    Work base r.heap a b idx size 160 r.pc ∧ r.pc = some 8 := by
  let m := afterMoves 160 5 mem
  have moved : moves 160 5 mem = some (request 160 5 [ptr 33],m) := rfl
  have ok : response codec p read s 160 5 m [ptr 33] =
      some (⟨view 33 39,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  rw [heap,pos]
  refine ⟨⟨⟨?_,frame.one,frame.two,frame.three,frame.four⟩,.many rfl rfl rfl⟩,rfl⟩
  intro q
  refine Eq.trans ?_ (frame.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBindLabels
