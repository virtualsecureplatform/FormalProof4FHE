module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedProperties

@[expose] public section
/-!
# First matching root in the borrowed, ordered representative slice
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedRoots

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

open HayateRustUllbcRosterFrame (selected)
open HayateRustUllbcUsedServices (scan representative scalar consistent)

theorem digest_inj : Function.Injective digest := by
  intro a b h
  simp only [digest,Datum.data.injEq,List.cons.injEq,Datum.array.injEq,true_and,and_true] at h
  have e := List.ofFn_injective h
  funext i
  exact Fin.ext (Datum.bits.inj (congrFun e i))

theorem root (st : Stored f x base) (im : Mirror base mem)
    (row : x.columns.rows[n]? = some e) :
    (address push e.root).load mem = some (HayateRustUllbcSlotFrame.wrap (x.roots n)) := by
  have h := im.load e.root
  rw [st.roots n e row,Option.map_some,HayateRustUllbcSlotFrame.wrap,value,map_eq,
    List.map_cons,List.map_nil,relocated] at h
  exact h

theorem lookup (st : Stored f x base) (im : Mirror base mem)
    (row : x.columns.rows[n]? = some e) :
    HayateRustUllbcUsedServices.rootAt mem x.columns.target x.size n =
      some (digest (x.roots n)) := by
  have elem := selected st.sources im row
  have read := root st im row
  unfold HayateRustUllbcUsedServices.rootAt
  change ((x.columns.element n).load mem >>= _) = _
  rw [elem]
  cases f <;> change ((address push e.root).load mem >>= _) = _ <;> rw [read] <;> rfl

theorem scan_eq (st : Stored f x base) (im : Mirror base mem)
    (le : n ≤ x.size) (good : ∀ i ∈ js, i < n) :
    scan (HayateRustUllbcUsedServices.rootAt mem x.columns.target x.size)
      (digest (x.roots n)) (js.map Datum.bits) = some (x.find n js) := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    have lt : i < x.columns.rows.length := lt_of_lt_of_le (good i (by simp)) le
    have eq := lookup st im (List.getElem?_eq_getElem lt)
    have tail := ih (fun k h => good k (List.mem_cons_of_mem _ h))
    rw [List.map_cons,scan,eq]
    by_cases same : x.roots i = x.roots n
    · simp [Data.find,same]
    simp only [Option.bind_eq_bind,Option.bind_some,ite_eq_right (mt (@digest_inj _ _) same),tail]
    simp [Data.find,same]

theorem search (st : Stored f x base) (im : Mirror base mem) (le : n ≤ x.size)
    (load : a.load mem = some (bits (x.reps n))) :
    representative mem [.pointer x.columns.target (some x.size),
      .pointer a (some (x.reps n).length),digest (x.roots n)] =
      some ⟨HayateRustUllbcUsedServices.index (x.previous n),[]⟩ := by
  have arr : (Address.slice a (x.reps n).length).load mem =
      some (.array ((x.reps n).map Datum.bits)) := by
    rw [Address.load,load]
    simp [bits,Datum.elements]
  have eq := scan_eq (js := x.reps n) st im le
    (fun _ h => HayateRustUllbcUsedProperties.earlier h)
  rw [representative,arr]
  simp only [Option.bind_eq_bind,Option.bind_some,eq]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedRoots
