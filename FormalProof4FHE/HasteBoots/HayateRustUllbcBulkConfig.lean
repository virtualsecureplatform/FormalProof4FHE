module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkSum

@[expose] public section
/-!
# Select the fixed-width Goldilocks callback from the global option
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkConfig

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
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {tree expected dg : Output}
open HayateRustUllbcExit (asserted readBits success)
open HayateRustUllbcBindFrame (equal equal_eq)
open HayateRustUllbcRootLoads (preserve less less_eq)
open HayateRustUllbcBulkServices
open HayateRustUllbcFixedServices (fixed)
open HayateRustUllbcStatic (image)
open TranscriptFrame (littleEndian)
variable {cb : Nat}
open HayateRustUllbcBulkFrame (Scalar gold Row Group method serializeWords Stored Frame Loop)
variable {x : Group} {row : Row}
open HayateRustUllbcBulkLoads (load_context load_callback load_rows load_row load_vals)
open HayateRustUllbcForwardFrames (pop_flag)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcMove (take)
open HayateRustUllbcRvalue (assign evaluate)

theorem config (fr : Frame x base mem) (len₀ : mem (.localSlot 13) = .bits x.total)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 14 mem s r) :
    Frame x base r.heap ∧ r.pc = some 16 ∧
      r.heap (.localSlot 19) = standard ∧ r.heap (.localSlot 13) = .bits x.total := by
  let m := afterMoves method 14 mem
  have moved : moves method 14 mem = some (request method 14 [],m) := by
    rfl
  have got : response codec p read s method 14 m [] =
      some (⟨standard,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  rw [heap,pos]
  refine ⟨⟨?_,fr.ctx,fr.idx,fr.blocks⟩,rfl,rfl,len₀⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem fixed_config (fr : Frame x base mem) (len₀ : mem (.localSlot 13) = .bits x.total)
    (cfg : mem (.localSlot 19) = standard)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 16 mem s r) :
    Frame x base r.heap ∧ r.pc = some 18 ∧
      r.heap (.localSlot 18) = fixed ∧ r.heap (.localSlot 13) = .bits x.total := by
  let m := afterMoves method 16 (replace mem (.localSlot 19) (standard))
  have moved : moves method 16 mem = some (request method 16 [standard],m) := by
    conv => lhs; rw [← overwrite cfg]
    rfl
  have got : response codec p read s method 16 m [standard] =
      some (⟨fixed,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  rw [heap,pos]
  refine ⟨⟨?_,fr.ctx,fr.idx,fr.blocks⟩,rfl,rfl,len₀⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

structure Selected (x : Group) (cb : Nat) (base mem : Heap) : Prop extends Frame x base mem where
  len₀ : mem (.localSlot 13) = .bits x.total
  cfg : mem (.localSlot 18) = fixed
  tag : mem (.localSlot 20) = .data 1322 (some 1) [.function cb]

/-- The static Option changes declaration ID at the copy into slot 20.
    Its actual discriminant fixes the successor to block 19. -/
theorem select (ok : Stored x cb base) (fr : Frame x base mem)
    (len₀ : mem (.localSlot 13) = .bits x.total) (cfg : mem (.localSlot 18) = fixed)
    (ran : block h cleanup method (raw method 18) mem s = some r) :
    Selected x cb base r.heap ∧ r.pc = some 19 := by
  have eq := overwrite (load_callback ok fr.im)
  rw [← eq] at ran
  cases ran
  refine ⟨⟨⟨?_,fr.ctx,fr.idx,fr.blocks⟩,len₀,cfg,rfl⟩,rfl⟩
  have im : Mirror base (replace mem (.global 385) (image cb 385)) := by rw [eq]; exact fr.im
  intro q
  refine Eq.trans ?_ (im q)
  cases q <;> rfl

structure Header (x : Group) (cb : Nat) (base mem : Heap) : Prop extends Frame x base mem where
  len₀ : mem (.localSlot 13) = .bits x.total
  cfg : mem (.localSlot 18) = fixed
  callback : mem (.localSlot 22) = .function cb
  size : mem (.localSlot 23) = .bits 8

theorem width (fr : Selected x cb base mem)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 19 mem s r) :
    Header x cb base r.heap ∧ r.pc = some 22 := by
  let m := afterMoves method 19 (replace mem (.localSlot 20) (.data 1322 (some 1) [.function cb]))
  have moved : moves method 19 mem = some (request method 19 [],m) := by
    conv => lhs; rw [← overwrite fr.tag]
    rfl
  have got : response codec p read s method 19 m [] = some (⟨.bits 8,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  rw [heap,pos]
  refine ⟨⟨⟨?_,fr.ctx,fr.idx,fr.blocks⟩,fr.len₀,fr.cfg,rfl,rfl⟩,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkConfig
