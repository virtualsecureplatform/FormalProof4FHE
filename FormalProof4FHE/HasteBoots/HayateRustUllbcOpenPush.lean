module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenLeaf
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafCounter

@[expose] public section
/-!
# Preserve the ordered digest prefix and exclude counter wraparound
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenPush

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
variable {x : Packet} {f : Nat → Output}

open HayateRustUllbcOpenLeaf (Hashed)

theorem append (ok : Stored x base) (fr : Hashed x base mem n ds dg)
    (count : ds.length = n) (live : n < x.ids.length)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 35 mem s r) :
    Cursor x base r.heap n (ds ++ [dg]) ∧ r.pc = some 38 := by
  let m := afterMoves method 35 (replace (replace mem (.localSlot 36) (digest dg))
    (.localSlot 35) (ptr 18))
  have moved : moves method 35 mem = some (request method 35 [ptr 18,digest dg],m) := by
    conv => lhs; rw [← overwrite fr.dest,← overwrite fr.answer]
    rfl
  have le : n+1 < 2^64 := Nat.lt_of_le_of_lt live ok.length
  have read₀ : (rootAt 18).load m = some (buffer ds) := by
    change (mem (.localSlot 18)).present = _
    rw [fr.leaves]
    rfl
  have data₀ : items m (rootAt 18) = some (ds.map digest) := by
    rw [items,read₀]
    simp [buffer,count]
    exact Nat.lt_trans live ok.length
  let reply := HayateRustUllbcVectors.update (ds.map digest ++ [digest dg])
  have resp : response codec p read s method 35 m [ptr 18,digest dg] = some (reply,s) := by
    change (HayateRustUllbcVectors.eval m .push [.pointer (rootAt 18) none,digest dg]).map _ = _
    rw [HayateRustUllbcVectors.eval,data₀]
    change (if (ds.map digest).length + 1 < 2^64 then some reply else none).map _ = _
    rw [List.length_map,count,ite_eq_left le]
    rfl
  let v₀ := Datum.vector (ds.map digest ++ [digest dg])
  have eff : effects m [ptr 18,digest dg] reply.changes =
      some (replace m (.localSlot 18) v₀) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved resp eff
  rw [heap,pos]
  refine ⟨⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,fr.index,?_⟩,rfl⟩
  · intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  rw [buffer,List.map_append]
  rfl

theorem advance (ok : Stored x base) (fr : Cursor x base mem n ds) (live : n < x.ids.length)
    (ran : block h cleanup method (raw method 38) mem s = some r) :
    Cursor x base r.heap (n+1) ds ∧ r.pc = some 14 := by
  rw [← overwrite fr.index] at ran
  cases ran
  refine ⟨⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,?_,fr.leaves⟩,rfl⟩
  · intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  exact congrArg Datum.bits (HayateRustUllbcLeafCounter.nonwrapping
    (Nat.lt_of_le_of_lt live ok.length))

theorem leave_loop (fr : Cursor x base mem n ds)
    (edge : j = 20 ∨ j = 25) (ran : block h cleanup method (raw method j) mem s = some r) :
    Cursor x base r.heap n ds ∧ r.pc = some 22 := by
  rcases edge with rfl|rfl <;> cases ran <;>
    refine ⟨⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,fr.index,fr.leaves⟩,rfl⟩ <;>
    intro q <;> refine Eq.trans ?_ (fr.im q) <;> cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenPush
