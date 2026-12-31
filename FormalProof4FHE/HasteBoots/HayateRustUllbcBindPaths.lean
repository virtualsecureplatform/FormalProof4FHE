module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindRoute

@[expose] public section
/-!
# Recover the root of each complete plain or lifted execution
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBindPaths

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
open HayateRustUllbcBindLabels (plain lift grouped)
open HayateRustUllbcBindResult (child)
open HayateRustUllbcBindRoute (Forwarded forward choose)
open HayateRustUllbcBindFrame (initial)
local notation "sys" => libraryAt codec full eval p orders read env

theorem plain_root (safe : SafeDrop cleanup) (si : idx < 2^32) (sn : size < 2^32)
    (tree : b.load base = some (digest z))
    (ran : run (handler sys cleanup fuel depth) cleanup 147 gas (some 0)
      (enter 147 base (args 147 a b idx size .vacant .vacant)) s = some (post,s')) :
    if size = 1 ∧ idx = 0 then post (.localSlot 0) = digest z
    else Forwarded sys cleanup fuel depth 147 7 161 base a b idx size post := by
  have work := initial (base := base) (a := a) (b := b) (idx := idx) (size := size)
    (v₁ := .vacant) (v₂ := .vacant) (i := 147) (by unfold Selected; decide +kernel)
  obtain ⟨m,t,n,frame,tail⟩ := choose (.inl rfl) si sn work.toInputs ran
  split <;> rename_i guard₀
  · rw [ite_eq_left guard₀] at tail
    obtain ⟨m₀,r,done,last⟩ := proceed tail
    have ok := HayateRustUllbcBindBypass.returned
      ⟨frame,.single (.inl rfl) guard₀.1 guard₀.2⟩ tree done
    rw [ok.2.2.1] at last
    cases m₀ <;> cases last <;> exact ok.2.2.2
  rw [ite_eq_right guard₀] at tail
  obtain ⟨_,r,step₀,last⟩ := proceed tail
  obtain ⟨frame₁,pc₀⟩ := plain frame step₀
  rw [pc₀] at frame₁ last
  exact forward (by decide +kernel) frame₁
    (child (i := 147) (j := 7) (k := 161) safe (by unfold Selected; decide +kernel)
      (by decide +kernel) last)

theorem lift_root (safe : SafeDrop cleanup) (si : idx < 2^32) (sn : size < 2^32)
    (ran : run (handler sys cleanup fuel depth) cleanup 160 gas (some 0)
      (enter 160 base (args 160 a b idx size v₁ v₂)) s = some (post,s')) :
    if size = 1 ∧ idx = 0 then Forwarded sys cleanup fuel depth 160 7 168 base a b idx size post
    else Forwarded sys cleanup fuel depth 160 8 169 base a b idx size post := by
  have work := initial (base := base) (a := a) (b := b) (idx := idx) (size := size)
    (v₁ := v₁) (v₂ := v₂) (i := 160) (by unfold Selected; decide +kernel)
  obtain ⟨m,t,n,frame,tail⟩ := choose (.inr rfl) si sn work.toInputs ran
  split <;> rename_i guard₀
  · rw [ite_eq_left guard₀] at tail
    obtain ⟨_,r,step₀,last⟩ := proceed tail
    obtain ⟨frame₁,pc₀⟩ := lift frame step₀
    rw [pc₀] at frame₁ last
    exact forward (by decide +kernel) frame₁
      (child (i := 160) (j := 7) (k := 168) safe (by unfold Selected; decide +kernel)
        (by decide +kernel) last)
  rw [ite_eq_right guard₀] at tail
  obtain ⟨_,r,step₀,last⟩ := proceed tail
  obtain ⟨frame₁,pc₀⟩ := grouped frame step₀
  rw [pc₀] at frame₁ last
  exact forward (by decide +kernel) frame₁
    (child (i := 160) (j := 8) (k := 169) safe (by unfold Selected; decide +kernel)
      (by decide +kernel) last)

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBindPaths
