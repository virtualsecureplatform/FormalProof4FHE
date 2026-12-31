module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterPrepare

@[expose] public section
/-!
# Advance the output prefix by the paired digest and root reference
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRosterAppend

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
open HayateRustUllbcStackedServices renaming bytes → wordArray
open HayateRustUllbcDigestAdapters (field as_ref)
open TranscriptFrame (littleEndian)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWriteback (reply reply_iff)

open HayateRustUllbcRosterFrame
variable {f : Kind} {x : Batch} {e : Entry}
open HayateRustUllbcRosterState
open HayateRustUllbcRosterPrepare (last push_args)
theorem append (st : Stored f x base) (fr : Pending f x base mem n e)
    (val : mem (.localSlot (flowSlot f)) = tested f e.result)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 16 mem s r) :
    Advanced f x base n 16 r := by
  let m := last f x n e mem
  let elem := Entry.pushed f e
  have live₀ := (List.getElem?_eq_some_iff.mp fr.row).choose
  have lt := Nat.lt_trans live₀ st.fits
  have le := Nat.lt_of_le_of_lt live₀ st.fits
  have len : (prefixOf f x n).length = n := by
    simp [prefixOf,List.length_take,Nat.min_eq_left (Nat.le_of_lt live₀)]
  have read₀ : (rootAt 2).load m = some (.vector (prefixOf f x n)) := by
    have eq : m (.localSlot 2) = mem (.localSlot 2) := by cases f <;> rfl
    rw [rootAt,Address.load,eq,fr.seen]
    rfl
  have items₀ : items m (rootAt 2) = some (prefixOf f x n) := by
    rw [items,read₀]
    simp [len]
    exact lt
  let answer := HayateRustUllbcVectors.update (prefixOf f x n ++ [elem])
  have resp : response codec p read s (method f) 16 m [ptr 2,elem] = some (answer,s) := by
    have ok : (HayateRustUllbcVectors.eval m .push [.pointer (rootAt 2) none,elem]).map
        (fun x => (x,s)) = some (answer,s) := by
      have present : elem.present = some elem := by cases f <;> rfl
      rw [HayateRustUllbcVectors.eval,items₀,present]
      change (if (prefixOf f x n).length + 1 < 2^64 then some answer else none).map _ = _
      rw [len,ite_eq_left le]
      rfl
    cases f <;> exact ok
  let v := Datum.vector (prefixOf f x n ++ [elem])
  have eff : effects m [ptr 2,elem] answer.changes = some (replace m (.localSlot 2) v) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel) ran
    (push_args st fr val) resp eff
  unfold Advanced
  rw [heap,pos]
  have same : v = .vector (prefixOf f x (n+1)) := by rw [prefix_more fr.row]
  cases f <;> refine ⟨rfl,Phase.pushed (e := e) ⟨⟨?_⟩,same,fr.iter,live₀⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRosterAppend
