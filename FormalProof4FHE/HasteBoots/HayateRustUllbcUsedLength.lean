module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedIter

@[expose] public section
/-!
# Measuring the actual representative vector after iteration
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedLength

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
variable {idx : Nat} {expected dg : Output}

open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcPathData (Tree path path_owned owned_value)
open HayateRustUllbcExit (success)
open HayateRustUllbcVectors (items)
variable {row : List Datum} {ds : List Output}
open HayateRustUllbcStackedServices renaming bytes → wordArray
open HayateRustUllbcDigestAdapters (field as_ref)
open TranscriptFrame (littleEndian)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWriteback (reply reply_iff)


open HayateRustUllbcRosterFrame (Entry Batch answerOf)
open HayateRustUllbcUsedServices (canonical)

open HayateRustUllbcUsedModel
variable {f : Backend} {x : Data} {e : Entry} {use : Bool} {js : List Nat}
    {as₀ bs : List Nat} {prior : Output}

open HayateRustUllbcUsedFrame
open HayateRustUllbcUsedProperties (lookup_valid checked_valid skip more fresh found)
open HayateRustUllbcUsedServices (scan nextRow)
local notation "pick" => HayateRustUllbcUsedServices.index
variable {m : Nat}

open HayateRustUllbcUsedState
open HayateRustUllbcUsedReject (Accept)

open HayateRustUllbcEval (vectorLen)
open HayateRustUllbcFixedResponses (local_write)

theorem measured
    (ran : block h cleanup (method f) (raw (method f) 11) mem s = some r)
    (moved : moves (method f) 11 mem = some (request (method f) 11 [.pointer a none],after))
    (load : a.load after = some (.vector xs)) :
    r.heap = replace after (.localSlot (dst (method f) 11)) (.bits xs.length) ∧
      r.pc = some (next (method f) 11) := by
  have shape : (raw (method f) 11).number = 11 ∧
      (raw (method f) 11).exit = .call (site (method f) 11) (next (method f) 11)
        (HayateRustUllbcParameterSteps.cleanupAt (method f) 11) ∧
      (site (method f) 11).dest.direct = some (dst (method f) 11) := by
    cases f <;> exact ⟨rfl,rfl,rfl⟩
  have result : vectorLen after (.pointer a none) = some xs.length := by
    simp [vectorLen,Datum.target,load]
  have got : answer h (method f) 11 s after (request (method f) 11 [.pointer a none]) =
      some (⟨.bits xs.length,[]⟩,s,none) := by
    have eq : answer h (method f) 11 s after (request (method f) 11 [.pointer a none]) =
        (vectorLen after (.pointer a none) >>= fun n => some (⟨.bits n,[]⟩,s,none)) := by
      cases f <;> rfl
    rw [eq,result]
    rfl
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [moves,body,Option.bind_eq_bind,Option.bind_some] at moved
  rw [shape.2.1,shape.1,call,invoke,moved,Option.bind_eq_bind,Option.bind_some] at called
  simp only [got] at called
  rw [shape.2.1,leave] at go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj go)
  change (write after (site (method f) 11).dest (.bits xs.length) >>= fun out =>
    some (out,s,none)) = some (out,r.state,r.receipt) at called
  obtain ⟨_,written,same⟩ := Option.bind_eq_some_iff.mp called
  rw [(Prod.mk.inj (Option.some.inj same)).1,heap] at written
  exact ⟨local_write shape.2.2 written,pc.symm⟩

theorem measure (fr : Carry x base mem x.size)
    (ran : block h cleanup (method f) (raw (method f) 11) mem s = some r) :
    Advanced f x base x.size 11 r := by
  let mid := edit mem [(13,.vacant),(11,.vacant),(10,.vacant),(6,.vacant),
    (70,.vacant),(71,.vacant),(72,.vacant),(72,ptr 4),(72,.vacant)]
  have args : moves (method f) 11 mem = some (request (method f) 11 [ptr 4],mid) := by
    cases f <;> rfl
  have load : (rootAt 4).load mid = some (.vector (x.indices.map Datum.bits)) := by
    have v : mid (.localSlot 4) = bits x.indices := fr.seen
    rw [rootAt,Address.load,v]
    rfl
  obtain ⟨heap,pos⟩ := measured ran args load
  unfold Advanced
  rw [heap,pos,List.length_map]
  cases f <;> refine ⟨rfl,.test ⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩ rfl rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedLength
