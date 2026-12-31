module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPlainFrame

@[expose] public section
/-!
# Construct the ordinary stack buffer and its standard encoder arguments
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPlainSetup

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
open HayateRustUllbcPlainFrame (method Frame Advanced Written Retry afterMoves marked)

theorem create (h : Start base a mem)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 0 mem s r) :
    Advanced base a buf read 0 r := by
  let m := afterMoves 0 mem
  have moved : moves method 0 mem = some (request method 0 [],m) := by
    rfl
  have ok : response codec p read s method 0 m [] = some (⟨owner .shake [],[]⟩,s) := rfl
  obtain ⟨heap,pos,event⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨?_,⟨m,event⟩⟩
  rw [pos,heap]
  refine Frame.init ⟨⟨h.vis.change ?_,h.one⟩,rfl,rfl⟩
  intro q
  cases q <;> rfl


theorem config (h : Ready base a mem)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 2 mem s r) :
    Advanced base a buf read 2 r := by
  let m := afterMoves 2 (replace mem (.localSlot 1) (.pointer (address push a) none))
  have moved : moves method 2 mem = some (request method 2 [],m) := by
    conv => lhs; rw [← overwrite h.one]
    rfl
  have ok : response codec p read s method 2 m [] = some (⟨standard,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  refine Frame.config ⟨⟨h.vis.change ?_,rfl⟩,h.two,h.three⟩ rfl rfl rfl
  intro q
  cases q <;> rfl

def args (a : Address) := [Datum.pointer a none,view 2 2048,standard]

theorem stored (two : mem (.localSlot 2) = zeros)
    (ok : effects mem (args a) (writeBytes len data).changes = some after) :
    data.length = 2048 ∧ after = replace mem (.localSlot 2) (.array (encode data)) :=
  HayateRustUllbcFixedStack.stored (a := a) (len := len) two ok

theorem encoded (vis : Visible base mem) (same : Encoded codec method base a buf) :
    response codec p read s method 4 mem (args (address push a)) =
      buf.stack.map (fun x => (writeBytes x.1 x.2,s)) := by
  change ((do let (len,data) ← (← codec method mem (address push a)).stack
              pure (writeBytes len data)) : Option Reply).map (fun x => (x,s)) = _
  simp only [same vis,Option.bind_eq_bind,Option.bind_some]
  cases buf.stack with
  | none => rfl
  | some x => cases x; rfl

theorem write_stack (same : Encoded codec method base a buf) (h : Ready base a mem)
    (five : mem (.localSlot 5) = .pointer (address push a) none)
    (six : mem (.localSlot 6) = view 2 2048) (nine : mem (.localSlot 9) = standard)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 4 mem s r) :
    Advanced base a buf read 4 r := by
  let m := afterMoves 4 (edit mem [(5,.pointer (address push a) none),(6,view 2 2048),(9,standard)])
  have moved : moves method 4 mem = some (request method 4 (args (address push a)),m) := by
    conv => lhs; rw [← overwrite nine,← overwrite six,← overwrite five]
    rfl
  have vis : Visible base m := by
    apply h.vis.change
    intro q
    cases q <;> rfl
  obtain ⟨ans,changed,got,eff,heap,pos,_⟩ := replied (by decide +kernel) ran moved
  rw [encoded vis same] at got
  obtain ⟨⟨len,data⟩,stack₀,eq⟩ := Option.map_eq_some_iff.mp got
  cases (Prod.mk.inj eq).1
  obtain ⟨size,rfl⟩ := stored (mem := m) h.two eff
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  exact Frame.branch (data := data) (len := len)
    ⟨⟨⟨(vis.write _ _).write _ _,h.one⟩,h.three⟩,rfl,rfl,stack₀,size⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPlainSetup
