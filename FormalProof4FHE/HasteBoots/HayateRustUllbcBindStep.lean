module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindChoice
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindLabels

@[expose] public section
/-!
# Induct through both tests, the merge and the three label constructors
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBindStep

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

open HayateRustUllbcPhases (instructions)
open HayateRustUllbcBindChoice (test147_0 test147_1 test160_0 test160_1)
open HayateRustUllbcBindLabels (plain lift grouped)

/-- Only the two tests, their merge jumps and the array-to-slice adapters
    can precede a private call or the plain identity return. -/
def arcs : List (Nat × Nat × Option Nat) :=
  [(147,0,some 1),(147,0,some 2),(147,1,some 3),(147,1,some 4),
   (147,2,some 5),(147,4,some 5),(147,5,some 7),
   (160,0,some 1),(160,0,some 2),(160,1,some 3),(160,1,some 4),
   (160,2,some 5),(160,4,some 5),(160,3,some 7),(160,5,some 8)]

theorem jump (which : i = 147 ∨ i = 160) (skip : j = 2 ∨ j = 4)
    (frame : Inputs base mem a b idx size)
    (ran : block h cleanup i (raw i j) mem s = some r) :
    Work base r.heap a b idx size i r.pc ∧ (i,j,r.pc) ∈ arcs := by
  rcases which with rfl|rfl <;> rcases skip with rfl|rfl <;> cases ran <;>
    refine ⟨⟨⟨?_,frame.one,frame.two,frame.three,frame.four⟩,.group (by decide)⟩,by dsimp only; decide +kernel⟩
  all_goals
    intro q
    refine Eq.trans ?_ (frame.im q)
    cases q <;> rfl

theorem size_step (which : i = 147 ∨ i = 160) (frame : Inputs base mem a b idx size)
    (small : size < 2^32) (ran : block h cleanup i (raw i 0) mem s = some r) :
    Work base r.heap a b idx size i r.pc ∧ (i,0,r.pc) ∈ arcs := by
  have got : Inputs base r.heap a b idx size ∧
      r.pc = some (if size = 1 then 1 else 2) := by
    rcases which with rfl|rfl
    · exact test147_0 frame small ran
    exact test160_0 frame small ran
  rw [got.2]
  split
  · exact ⟨⟨got.1,.first which (by assumption)⟩,by rcases which with rfl|rfl <;> decide +kernel⟩
  exact ⟨⟨got.1,.skip which (.inl rfl)⟩,by rcases which with rfl|rfl <;> decide +kernel⟩

theorem index_step (which : i = 147 ∨ i = 160) (frame : Inputs base mem a b idx size)
    (one : size = 1) (small : idx < 2^32) (ran : block h cleanup i (raw i 1) mem s = some r) :
    Work base r.heap a b idx size i r.pc ∧ (i,1,r.pc) ∈ arcs := by
  have got : Inputs base r.heap a b idx size ∧
      r.pc = some (if idx = 0 then 3 else 4) := by
    rcases which with rfl|rfl
    · exact test147_1 frame small ran
    exact test160_1 frame small ran
  rw [got.2]
  split
  · exact ⟨⟨got.1,.single which one (by assumption)⟩,by rcases which with rfl|rfl <;> decide +kernel⟩
  exact ⟨⟨got.1,.skip which (.inr rfl)⟩,by rcases which with rfl|rfl <;> decide +kernel⟩

theorem advance (sel : Selected i) (si : idx < 2^32) (sn : size < 2^32)
    (work : Work base mem a b idx size i (some j))
    (ran : Ran codec full eval p orders read env cleanup fuel depth i j mem s r)
    (early : sends i (raw i j) (instructions i (raw i j)).length = false) :
    Work base r.heap a b idx size i r.pc ∧ (i,j,r.pc) ∈ arcs := by
  obtain ⟨frame,stage⟩ := work
  cases stage with
  | start =>
    rcases HayateRustUllbcBindSites.cases_of sel with rfl|which
    · contradiction
    exact size_step which frame sn ran
  | first which one => exact index_step which frame one si ran
  | skip which skip => exact jump which skip frame ran
  | single which =>
    rcases which with rfl|rfl
    · contradiction
    obtain ⟨ok,pos⟩ := lift frame ran
    exact ⟨ok,by rw [pos]; decide +kernel⟩
  | group which =>
    rcases which with rfl|rfl
    · obtain ⟨ok,pos⟩ := plain frame ran
      exact ⟨ok,by rw [pos]; decide +kernel⟩
    obtain ⟨ok,pos⟩ := grouped frame ran
    exact ⟨ok,by rw [pos]; decide +kernel⟩
  | plain | lift | many => contradiction

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBindStep
