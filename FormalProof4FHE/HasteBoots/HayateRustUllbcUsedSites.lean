module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedExecution

@[expose] public section
/-!
# Exact nested context and result sites for both selectors
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedSites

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

open HayateRustMir (Instruction SiteRef Poll)
open HayateRustUllbcPhases (instructions phases)
open HayateRustUllbcTableState (noTrailer)
variable {op : Instruction} {ref : SiteRef} {how : Poll} {ph : HayateRustUllbcPhases.Phase} {answer : Option SiteRef}


local instance : DecidableEq SiteRef := by
  intro x y
  rcases x with ⟨l,f,n⟩
  rcases y with ⟨l',f',n'⟩
  exact decidable_of_iff (l = l' ∧ f = f' ∧ n = n')
    ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,SiteRef.mk.inj⟩

def test (j k : Nat) : Instruction → Bool
  | .put .. => true
  | .visit ref => decide (j = 17 ∧ k = 3 ∧ ref = ⟨2,0,34⟩)
  | .invoke ref d .result none => decide (j = 18 ∧ k = 7 ∧ ref = ⟨1,0,36⟩ ∧ d = 24)
  | _ => false

def valid (f : Backend) (bb : BasicBlock) :=
  if bb.number ∈ route then
    noTrailer (siteHooks (method f) bb.number) &&
      (List.range (instructions (method f) bb).length).all fun k =>
        ((instructions (method f) bb)[k]?).all (test bb.number k)
  else true

theorem verified : (sourceBody (method f)).blocks.all (valid f) = true := by cases f <;> decide +kernel

theorem ok (hit : source (method f) bb.number = some bb) (live : bb.number ∈ route) :
    noTrailer (siteHooks (method f) bb.number) = true ∧
    (List.range (instructions (method f) bb).length).all (fun k =>
      ((instructions (method f) bb)[k]?).all (test bb.number k)) = true := by
  have h := List.all_eq_true.mp (verified (f := f)) bb (source_mem hit)
  rwa [valid,ite_eq_left live,Bool.and_eq_true] at h

theorem step (hit : source (method f) bb.number = some bb) (live : bb.number ∈ route)
    (pos : (instructions (method f) bb)[k]? = some op) : test bb.number k op = true := by
  have h := List.all_eq_true.mp (ok hit live).2 k
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).choose)
  rw [pos] at h
  exact h

theorem visits (hit : source (method f) bb.number = some bb) (live : bb.number ∈ route)
    (pos : (instructions (method f) bb)[k]? = some (.visit ref)) :
    (bb.number = 17 ∧ k = 3 ∧ ref = ⟨2,0,34⟩) := by
  have h := step hit live pos
  simpa only [test,Bool.or_eq_true,decide_eq_true_eq,or_assoc] using h

theorem invokes (hit : source (method f) bb.number = some bb) (live : bb.number ∈ route)
    (pos : (instructions (method f) bb)[k]? = some (.invoke ref d how answer)) :
    bb.number = 18 ∧ k = 7 ∧ ref = ⟨1,0,36⟩ ∧ d = 24 ∧ how = .result ∧ answer = none := by
  have h := step hit live pos
  cases how <;> cases answer <;> simp [test] at h ⊢
  exact h

theorem marker (hit : source (method f) bb.number = some bb) (here : bb.number = 17)
    (phase : (phases (method f) bb)[3]? = some ph) : ph.action = .emit := by
  rw [here] at hit
  have eq : source (method f) 17 = some (raw (method f) 17) := by cases f <;> rfl
  cases eq.symm.trans hit
  let end₀ := (phases (method f) (raw (method f) 17))[3]'(by cases f <;> decide +kernel)
  have e : (phases (method f) (raw (method f) 17))[3]? = some end₀ := by cases f <;> rfl
  rw [← Option.some.inj (e.symm.trans phase)]
  cases f <;> rfl

theorem no_trailer (hit : source (method f) bb.number = some bb) (live : bb.number ∈ route)
    (here : siteHooks (method f) bb.number = .trailer ref) : False := by
  have off := (ok hit live).1
  rw [here] at off
  contradiction

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedSites
