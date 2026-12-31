module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindFrame

@[expose] public section
/-!
# Read the Rust comparison against the u32 group count and group index
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBindChoice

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

open HayateRustUllbcExit (readBits)
theorem choice {x y l₁ l₂ : Nat} {test : Operand} {check : Bool}
    (small : x < 2^32) (lt : y < 2^32)
    (ran : leave cleanup check cur (.bool test l₁ l₂) = some (pc,out))
    (bit : readBits cur test = some (equal x y,post)) :
    out = post ∧ pc = some (if x = y then l₁ else l₂) := by
  rw [equal_eq x y small lt] at bit
  rcases branch ran with ⟨got,at₀⟩|⟨got,at₀⟩
  · obtain ⟨flag,heap⟩ := Prod.mk.inj (Option.some.inj (got.symm.trans bit))
    have ne : x ≠ y := by rintro rfl; simp at flag
    exact ⟨heap,by rw [at₀,ite_eq_right ne]⟩
  obtain ⟨flag,heap⟩ := Prod.mk.inj (Option.some.inj (got.symm.trans bit))
  have eq : x = y := by
    apply beq_iff_eq.mp
    cases h₀ : (x == y) <;> simp [h₀] at flag ⊢
  exact ⟨heap,by rw [at₀,ite_eq_left eq]⟩

theorem test147_0 (frame : Inputs base mem a b idx size)
    (small : size < 2^32)
    (ran : block h cleanup 147 (raw 147 0) mem s = some r) :
    Inputs base r.heap a b idx size ∧ r.pc = some (if size = 1 then 1 else 2) := by
  rw [← overwrite frame.four] at ran
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw 147 0).exit = .bool (.move (.slot 5 2098)) 1 2 := rfl
  rw [term] at go
  obtain ⟨step,pc₁⟩ := choice (x := size) (y := 1) small (by decide) go rfl
  rw [pc₁,step]
  refine ⟨⟨?_,frame.one,frame.two,frame.three,rfl⟩,rfl⟩
  intro p
  refine Eq.trans ?_ (frame.im p)
  cases p <;> rfl

theorem test147_1 (frame : Inputs base mem a b idx size)
    (small : idx < 2^32)
    (ran : block h cleanup 147 (raw 147 1) mem s = some r) :
    Inputs base r.heap a b idx size ∧ r.pc = some (if idx = 0 then 3 else 4) := by
  rw [← overwrite frame.three] at ran
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw 147 1).exit = .bool (.move (.slot 7 2098)) 3 4 := rfl
  rw [term] at go
  obtain ⟨step,pc₁⟩ := choice (x := idx) (y := 0) small (by decide) go rfl
  rw [pc₁,step]
  refine ⟨⟨?_,frame.one,frame.two,rfl,frame.four⟩,rfl⟩
  intro p
  refine Eq.trans ?_ (frame.im p)
  cases p <;> rfl

theorem test160_0 (frame : Inputs base mem a b idx size)
    (small : size < 2^32)
    (ran : block h cleanup 160 (raw 160 0) mem s = some r) :
    Inputs base r.heap a b idx size ∧ r.pc = some (if size = 1 then 1 else 2) := by
  rw [← overwrite frame.four] at ran
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw 160 0).exit = .bool (.move (.slot 7 2098)) 1 2 := rfl
  rw [term] at go
  obtain ⟨step,pc₁⟩ := choice (x := size) (y := 1) small (by decide) go rfl
  rw [pc₁,step]
  refine ⟨⟨?_,frame.one,frame.two,frame.three,rfl⟩,rfl⟩
  intro p
  refine Eq.trans ?_ (frame.im p)
  cases p <;> rfl

theorem test160_1 (frame : Inputs base mem a b idx size)
    (small : idx < 2^32)
    (ran : block h cleanup 160 (raw 160 1) mem s = some r) :
    Inputs base r.heap a b idx size ∧ r.pc = some (if idx = 0 then 3 else 4) := by
  rw [← overwrite frame.three] at ran
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw 160 1).exit = .bool (.move (.slot 9 2098)) 3 4 := rfl
  rw [term] at go
  obtain ⟨step,pc₁⟩ := choice (x := idx) (y := 0) small (by decide) go rfl
  rw [pc₁,step]
  refine ⟨⟨?_,frame.one,frame.two,rfl,frame.four⟩,rfl⟩
  intro p
  refine Eq.trans ?_ (frame.im p)
  cases p <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBindChoice
