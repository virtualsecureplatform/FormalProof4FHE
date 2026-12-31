module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindLabels

@[expose] public section
/-!
# Identify all four child requests after evaluating and moving the ULLBC operands
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBindMoves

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

open HayateRustUllbcForwardAdapters (fnArgs)

def fields (p n : Nat) (a b : Address) (xs : List Datum) :=
  [view p n, .pointer (address push a) none,.pointer (address push b) none] ++ xs

def single (a b : Address) := fnArgs (ptr 5) (fields 31 33 a b [])

def many (a b : Address) (idx size : Nat) :=
  fnArgs (ptr 6) (fields 33 39 a b [.bits idx,.bits size])

def simple (a b : Address) (idx size : Nat) :=
  Datum.tuple (fields 19 35 a b [.bits idx,.bits size])

def closure (d : Nat) := Datum.data d none []

theorem forward (frame : Inputs base mem a b idx size)
    (call : AtCall 146 0 mem req after) :
    req.values = args 160 (address push a) (address push b) idx size
      (closure 1280) (closure 1281) ∧ Mirror base after := by
  obtain ⟨cur,inv,l,u,ran,e,packed⟩ := call
  rw [← overwrite frame.one,← overwrite frame.two,← overwrite frame.three,
    ← overwrite frame.four] at ran
  cases ran
  cases e
  cases packed
  refine ⟨rfl,?_⟩
  intro q
  refine Eq.trans ?_ (frame.im q)
  cases q <;> rfl

theorem plain (frame : Work base mem a b idx size 147 (some 7))
    (call : AtCall 147 7 mem req after) :
    req.values = [ptr 11] ∧ (rootAt 11).load after = some (simple a b idx size) ∧
    (Address.slice (rootAt 19) 35).load after = some plainTag ∧ Mirror base after := by
  cases frame.stage with
  | skip _ edge => rcases edge with e|e <;> contradiction
  | plain label slice =>
    obtain ⟨cur,inv,l,u,ran,e,packed⟩ := call
    rw [← overwrite slice,← overwrite frame.one,← overwrite frame.two,
      ← overwrite frame.three,← overwrite frame.four] at ran
    cases ran
    cases e
    cases packed
    refine ⟨rfl,rfl,?_,?_⟩
    · rw [← overwrite label]
      rfl
    intro q
    refine Eq.trans ?_ (frame.im q)
    cases q <;> rfl

theorem lift (frame : Work base mem a b idx size 160 (some 7))
    (call : AtCall 160 7 mem req after) :
    req.values = single a b ∧
    (Address.slice (rootAt 31) 33).load after = some liftTag ∧ Mirror base after := by
  cases frame.stage with
  | skip _ edge => rcases edge with e|e <;> contradiction
  | lift label slice fun₀ =>
    obtain ⟨cur,inv,l,u,ran,e,packed⟩ := call
    rw [← overwrite slice,← overwrite fun₀,← overwrite frame.one,← overwrite frame.two] at ran
    cases ran
    cases e
    cases packed
    refine ⟨rfl,?_,?_⟩
    · rw [← overwrite label]
      rfl
    intro q
    refine Eq.trans ?_ (frame.im q)
    cases q <;> rfl

theorem group (frame : Work base mem a b idx size 160 (some 8))
    (call : AtCall 160 8 mem req after) :
    req.values = many a b idx size ∧
    (Address.slice (rootAt 33) 39).load after = some groupTag ∧ Mirror base after := by
  cases frame.stage with
  | skip _ edge => rcases edge with e|e <;> contradiction
  | many label slice fun₀ =>
    obtain ⟨cur,inv,l,u,ran,e,packed⟩ := call
    rw [← overwrite slice,← overwrite fun₀,← overwrite frame.one,← overwrite frame.two,
      ← overwrite frame.three,← overwrite frame.four] at ran
    cases ran
    cases e
    cases packed
    refine ⟨rfl,?_,?_⟩
    · rw [← overwrite label]
      rfl
    intro q
    refine Eq.trans ?_ (frame.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBindMoves
