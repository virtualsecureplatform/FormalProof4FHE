module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkHeader

@[expose] public section
/-!
# Resolve the indirect Goldilocks callback at its precise call site
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkIndirect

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
open HayateRustUllbcBulkConfig (Header)
open HayateRustUllbcHashState (decode bytes_iff)
open HayateRustUllbcBulkHeader (Writing)

def indirect (cb : Nat) (vs : List Datum) : Request :=
  ⟨site method 50,.indirect cb,vs⟩

def returned (cb : Nat) (s : S) (mem : Heap) (vs : List Datum) :=
  (bytesView mem cb vs).map fun x => (x,s)

theorem answering :
    answer (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      method 50 s mem (indirect cb vs) =
      (do let (r,u) ← returned cb s mem vs
          return (r,u,some ⟨mem,indirect cb vs,r⟩)) := by
  rfl

theorem called
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 50 mem s r)
    (moved : moves method 50 mem = some (indirect cb vs,after)) :
    ∃ ans changed, returned cb s after vs = some (ans,r.state) ∧
      effects after vs ans.changes = some changed ∧
      write changed (site method 50).dest ans.value = some r.heap ∧
      r.pc = some 52 ∧ r.receipt = some ⟨after,indirect cb vs,ans⟩ := by
  have num : (raw method 50).number = 50 := rfl
  have term : (raw method 50).exit = .call (site method 50) 52 33 := rfl
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [moves,body,Option.bind_eq_bind,Option.bind_some] at moved
  rw [term,num,call,invoke,moved,Option.bind_eq_bind,Option.bind_some] at called
  simp only [answering (vs := vs) (cb := cb)] at called
  rw [term,leave] at go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj go)
  subst out
  cases got : returned cb s after vs with
  | none => rw [got] at called; contradiction
  | some pair =>
    rcases pair with ⟨ans,t⟩
    rw [got] at called
    simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def] at called
    obtain ⟨v,read,called⟩ := Option.bind_eq_some_iff.mp called
    cases HayateRustUllbcBranchReads.present read
    obtain ⟨changed,done,called⟩ := Option.bind_eq_some_iff.mp called
    obtain ⟨result,wrote,eq⟩ := Option.bind_eq_some_iff.mp called
    have same := Prod.mk.inj (Option.some.inj eq)
    rw [same.1] at wrote
    exact ⟨_,_,by rw [← (Prod.mk.inj same.2).1],done,wrote,pc.symm,(Prod.mk.inj same.2).2.symm⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkIndirect
