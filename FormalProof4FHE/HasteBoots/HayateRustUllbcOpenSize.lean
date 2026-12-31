module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenChoice

@[expose] public section
/-!
# Recover vector lengths on the extension-opening paths
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenSize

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
set_option maxHeartbeats 3200000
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
variable {n₀ d₀ : Nat} {bytes : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {expected dg : Output}

open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcPathData (Tree path path_owned owned_value)
open HayateRustUllbcExit (success)
open HayateRustUllbcVectors (items)
variable {row : List Datum} {ds : List Output}
open HayateRustUllbcOpenFrame
variable {x : Packet} {f : Nat → List Datum → Output}

open HayateRustUllbcOpenLoads (blocks_load row_load)
open HayateRustUllbcEval (vectorLen)
open HayateRustUllbcFixedResponses (local_write)

theorem measured (loc : j = 1 ∨ j = 21)
    (ran : block h cleanup method (raw method j) mem s = some r)
    (moved : moves method j mem = some (request method j [.pointer a none],after))
    (load : a.load after = some (.vector xs)) :
    r.heap = replace after (.localSlot (dst method j)) (.bits xs.length) ∧
      r.pc = some (next method j) := by
  have shape : (raw method j).number = j ∧
      (raw method j).exit = .call (site method j) (next method j)
        (HayateRustUllbcParameterSteps.cleanupAt method j) ∧
      (site method j).dest.direct = some (dst method j) := by
    rcases loc with rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
  have result : vectorLen after (.pointer a none) = some xs.length := by
    simp [vectorLen,Datum.target,load]
  have got : answer h method j s after (request method j [.pointer a none]) =
      some (⟨.bits xs.length,[]⟩,s,none) := by
    have eq : answer h method j s after (request method j [.pointer a none]) =
        (vectorLen after (.pointer a none) >>= fun n => some (⟨.bits n,[]⟩,s,none)) := by
      rcases loc with rfl|rfl <;> rfl
    rw [eq,result]
    rfl
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [moves,body,Option.bind_eq_bind,Option.bind_some] at moved
  rw [shape.2.1,shape.1,call,invoke,moved,Option.bind_eq_bind,Option.bind_some] at called
  simp only [got] at called
  rw [shape.2.1,leave] at go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj go)
  change (write after (site method j).dest (.bits xs.length) >>= fun out =>
    some (out,s,none)) = some (out,r.state,r.receipt) at called
  obtain ⟨_,written,same⟩ := Option.bind_eq_some_iff.mp called
  rw [(Prod.mk.inj (Option.some.inj same)).1,heap] at written
  exact ⟨local_write shape.2.2 written,pc.symm⟩

theorem count_rows (ok : Stored x base) (fr : Initial x base mem) (sent : x.sent = true)
    (ran : block h cleanup method (raw method 1) mem s = some r) :
    Frame x base r.heap ∧ r.pc = some 4 ∧ r.heap (.localSlot 13) = .bits x.rows.length := by
  let m := afterMoves method 1 (replace mem (.localSlot 7)
    (.pointer (address push x.submission) none))
  have moved : moves method 1 mem =
      some (request method 1 [.pointer x.blocks none],m) := by
    conv => lhs; rw [← overwrite fr.sent]
    rfl
  have im : Mirror base m := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  obtain ⟨heap,pos⟩ := measured (.inl rfl) ran moved (blocks_load ok im sent)
  rw [heap,pos,List.length_map]
  refine ⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,rfl⟩,sent,rfl⟩,rfl,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenSize
