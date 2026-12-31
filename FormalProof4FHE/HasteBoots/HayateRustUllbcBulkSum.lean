module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkLoads

@[expose] public section
/-!
# Calculate the release iterator sum from the lengths in memory
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkSum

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

theorem iterate (fr : Frame x base mem)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 4 mem s r) :
    Frame x base r.heap ∧ r.pc = some 8 ∧
      r.heap (.localSlot 15) = x.iter 0 := by
  let pre := ([Step.dead 5,.dead 4,.live 13,.live 14,.live 15,.live 16].foldlM step mem).getD mem
  let m := replace (replace pre (.localSlot 16) (.pointer x.addr (some x.rows.length)))
    (.localSlot 16) .vacant
  have label : pre (.localSlot 3) = .pointer x.addr (some x.rows.length) := fr.blocks
  have moved : moves method 4 mem = some (request method 4 [.pointer x.addr (some x.rows.length)],m) := by
    change ((step pre (.assign (.slot 16 23939) (.ref .shared
                  (.deref (.slot 3 82536) 111768) (.copy (.metadata (.slot 3 82536) 827)))) >>= some) >>=
      fun cur => prepare cur (site method 4)) = _
    rw [reborrow label]
    rfl
  have got : response codec p read s method 4 m [.pointer x.addr (some x.rows.length)] =
      some (⟨x.iter 0,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  rw [heap,pos]
  refine ⟨⟨?_,fr.ctx,fr.idx,fr.blocks⟩,rfl,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem map_lengths (fr : Frame x base mem) (it : mem (.localSlot 15) = x.iter 0)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 8 mem s r) :
    Frame x base r.heap ∧ r.pc = some 12 ∧
      r.heap (.localSlot 14) = x.iter 0 := by
  let m := afterMoves method 8 (replace mem (.localSlot 15) (x.iter 0))
  have moved : moves method 8 mem = some (request method 8 [x.iter 0,.data 1321 none []],m) := by
    conv => lhs; rw [← overwrite it]
    rfl
  have got : response codec p read s method 8 m [x.iter 0,.data 1321 none []] =
      some (⟨x.iter 0,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  rw [heap,pos]
  refine ⟨⟨?_,fr.ctx,fr.idx,fr.blocks⟩,rfl,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem sum (ok : Stored x cb base) (fr : Frame x base mem)
    (it : mem (.localSlot 14) = x.iter 0)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 12 mem s r) :
    Frame x base r.heap ∧ r.pc = some 14 ∧
      r.heap (.localSlot 13) = .bits x.total := by
  let m := afterMoves method 12 (replace mem (.localSlot 14) (x.iter 0))
  have moved : moves method 12 mem = some (request method 12 [x.iter 0],m) := by
    conv => lhs; rw [← overwrite it]
    rfl
  have im : Mirror base m := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have got : response codec p read s method 12 m [x.iter 0] =
      some (⟨.bits x.total,[]⟩,s) := by
    change (lengths m [cursor x.addr x.rows.length 0]).map _ = _
    rw [cursor,lengths,load_rows ok im]
    simp only [Option.bind_eq_bind,Option.bind_some,HayateRustUllbcBulkLoads.sizes,
      HayateRustUllbcBulkLoads.total]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  rw [heap,pos]
  refine ⟨⟨?_,fr.ctx,fr.idx,fr.blocks⟩,rfl,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkSum
