module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcContextFrame

@[expose] public section
/-!
# Identify the tuple, its stored label and the schedule pointer at each child call
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcContextMove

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

def payload (label : Datum) (a : Address) :=
  Datum.tuple [label,modulus,.bits 6,.pointer (address push a) none]

theorem plain (g : Globals base)
    (work : Work plainContext.id base a (some 4) mem)
    (call : AtCall plainContext.id 4 mem req after) :
    req.values = [ptr 4] ∧ (rootAt 4).load after = some (payload (view 12 29) a) ∧
    (Address.slice (rootAt 12) 29).load after = some ordinary ∧ Visible base after := by
  cases work with
  | text _ h label slice decimal =>
    obtain ⟨cur,inv,l,u,ran,e,packed⟩ := call
    have deg := (inherited h.vis g).2
    rw [← overwrite slice,← overwrite decimal,← overwrite h.one,← overwrite deg] at ran
    cases ran
    cases e
    cases packed
    refine ⟨rfl,rfl,?_,h.vis.change ?_⟩
    · rw [← overwrite label]
      rfl
    intro q
    trans replace mem (.global 5) (.bits 6) (push q)
    · cases q <;> rfl
    rw [overwrite deg]

theorem raised (g : Globals base)
    (work : Work liftContext.id base a (some 2) mem)
    (call : AtCall liftContext.id 2 mem req after) :
    req.values = [ptr 4] ∧ (rootAt 4).load after = some (payload (ptr 9) a) ∧
    (rootAt 9).load after = some lifted ∧ Visible base after := by
  cases work with
  | slice same => contradiction
  | raised _ h decimal =>
    obtain ⟨cur,inv,l,u,ran,e,packed⟩ := call
    have deg := (inherited h.vis g).2
    rw [← overwrite decimal,← overwrite h.one,← overwrite deg] at ran
    cases ran
    cases e
    cases packed
    refine ⟨rfl,rfl,rfl,h.vis.change ?_⟩
    intro q
    trans replace mem (.global 5) (.bits 6) (push q)
    · cases q <;> rfl
    rw [overwrite deg]


theorem progress (sel : Selected i) (hit : source i bb.number = some bb)
    (g : i = plainContext.id ∨ i = liftContext.id → Globals base)
    (layout : HayateRustUllbcForwardFrames.Layout i vs)
    (carry : Carry base mem i vs (some bb.number))
    (ran : block (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup i bb mem s = some r)
    (early : sends i bb (instructions i bb).length = false) :
    Carry base r.heap i vs r.pc := by
  by_cases eq : i = plainContext.id ∨ i = liftContext.id
  · have g₀ := g eq
    rw [Carry,ite_eq_left eq] at carry ⊢
    intro a vals
    have work := carry a vals
    rcases HayateRustUllbcForwardControl.only_before sel hit early with
      ⟨rfl,_⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
    · rcases eq with bad|bad <;> contradiction
    · change Work _ _ _ (some 0) _ at work
      cases work with
      | start h => exact (HayateRustUllbcContextFrame.array h ran).1
    · change Work _ _ _ (some 2) _ at work
      cases work with
      | slice _ h label ptr₀ =>
        exact (HayateRustUllbcContextFrame.plain_decimal g₀ h label ptr₀ ran).1
      | raised bad => contradiction
    change Work _ _ _ (some 0) _ at work
    cases work with
    | start h => exact (HayateRustUllbcContextFrame.lift_decimal g₀ h ran).1
  rw [Carry,ite_eq_right eq] at carry ⊢
  exact HayateRustUllbcForwardFrames.next (not_or.mp eq) sel hit carry layout ran early

theorem position (hit : HayateRustUllbcForwardFrames.Prefix i bb)
    (context : i = plainContext.id ∨ i = liftContext.id)
    (ran : block h cleanup i bb mem s = some r) :
    r.pc = some (if bb.number = 0 then 2 else 4) := by
  obtain ⟨_,_,_,_,go⟩ := completed ran
  rcases hit with ⟨rfl,_⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
  · rcases context with bad|bad <;> contradiction
  all_goals
    exact (Prod.mk.inj (Option.some.inj go)).1.symm

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcContextMove
