module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterExecution

@[expose] public section
/-!
# Locate the context call and the successful return marker
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRosterSites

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
open HayateRustMir (Instruction SiteRef Poll)
open HayateRustUllbcPhases (instructions phases)
open HayateRustUllbcTableState (noTrailer)
variable {op : Instruction} {ref : SiteRef} {how : Poll} {ph : HayateRustUllbcPhases.Phase} {answer : Option SiteRef}


theorem located (hit : source (method f) bb.number = some bb) (here : bb.number ∈ route) :
    bb = raw (method f) 0 ∨
    bb = raw (method f) 2 ∨
    bb = raw (method f) 4 ∨
    bb = raw (method f) 6 ∨
    bb = raw (method f) 9 ∨
    bb = raw (method f) 10 ∨
    bb = raw (method f) 11 ∨
    bb = raw (method f) 12 ∨
    bb = raw (method f) 14 ∨
    bb = raw (method f) 15 ∨
    bb = raw (method f) 16 ∨
    bb = raw (method f) 19 ∨
    bb = raw (method f) 21 := by
  have h := List.mem_map_of_mem (f := source (method f)) here
  rw [hit] at h
  have eq : route.map (source (method f)) =
      [raw (method f) 0,
        raw (method f) 2,
        raw (method f) 4,
        raw (method f) 6,
        raw (method f) 9,
        raw (method f) 10,
        raw (method f) 11,
        raw (method f) 12,
        raw (method f) 14,
        raw (method f) 15,
        raw (method f) 16,
        raw (method f) 19,
        raw (method f) 21].map some := by cases f <;> rfl
  rw [eq] at h
  simpa only [List.map_cons,List.map_nil,List.mem_cons,Option.some.injEq,
    List.not_mem_nil,or_false] using h

local instance : DecidableEq SiteRef := by
  intro x y
  rcases x with ⟨l,f,n⟩
  rcases y with ⟨l',f',n'⟩
  exact decidable_of_iff (l = l' ∧ f = f' ∧ n = n')
    ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,SiteRef.mk.inj⟩

def callAt : Kind → Nat
  | .manifest => 11
  | _ => 12

def test (f : Kind) (j k : Nat) : Instruction → Bool
  | .put .. => true
  | .visit ref =>
      decide (j = 11 ∧ k = 3 ∧ ref = ⟨2,0,22⟩)
  | .invoke ref d .result none =>
      decide (j = 12 ∧ k = callAt f ∧ ref = ⟨1,0,24⟩ ∧ d = resultSlot f)
  | _ => false

def valid (f : Kind) (bb : BasicBlock) :=
  if bb.number ∈ route then
    noTrailer (siteHooks (method f) bb.number) &&
      (List.range (instructions (method f) bb).length).all fun k =>
        ((instructions (method f) bb)[k]?).all (test f bb.number k)
  else true

theorem verified : (sourceBody (method f)).blocks.all (valid f) = true := by cases f <;> decide +kernel

theorem ok (hit : source (method f) bb.number = some bb) (live : bb.number ∈ route) :
    noTrailer (siteHooks (method f) bb.number) = true ∧
    (List.range (instructions (method f) bb).length).all (fun k =>
      ((instructions (method f) bb)[k]?).all (test f bb.number k)) = true := by
  have h := List.all_eq_true.mp (verified (f := f)) bb (source_mem hit)
  rwa [valid,ite_eq_left live,Bool.and_eq_true] at h

theorem step (hit : source (method f) bb.number = some bb) (live : bb.number ∈ route)
    (pos : (instructions (method f) bb)[k]? = some op) : test f bb.number k op = true := by
  have h := List.all_eq_true.mp (ok hit live).2 k
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).choose)
  rw [pos] at h
  exact h

theorem visits (hit : source (method f) bb.number = some bb) (live : bb.number ∈ route)
    (pos : (instructions (method f) bb)[k]? = some (.visit ref)) :
    (bb.number = 11 ∧ k = 3 ∧ ref = ⟨2,0,22⟩) := by
  have h := step hit live pos
  simpa only [test,Bool.or_eq_true,decide_eq_true_eq,or_assoc] using h

theorem invokes (hit : source (method f) bb.number = some bb) (live : bb.number ∈ route)
    (pos : (instructions (method f) bb)[k]? = some (.invoke ref d how answer)) :
    bb.number = 12 ∧ k = callAt f ∧ ref = ⟨1,0,24⟩ ∧ d = resultSlot f ∧
      how = .result ∧ answer = none := by
  have h := step hit live pos
  cases how <;> cases answer <;> simp [test] at h ⊢
  exact h

theorem marker11 (hit : source (method f) bb.number = some bb) (here : bb.number = 11)
    (phase : (phases (method f) bb)[3]? = some ph) : ph.action = .emit := by
  rw [here] at hit
  have eq : source (method f) 11 = some (raw (method f) 11) := by cases f <;> rfl
  cases eq.symm.trans hit
  let end₀ := (phases (method f) (raw (method f) 11))[3]'(by cases f <;> decide +kernel)
  have e : (phases (method f) (raw (method f) 11))[3]? = some end₀ := by cases f <;> rfl
  rw [← Option.some.inj (e.symm.trans phase)]
  cases f <;> rfl

theorem no_trailer (hit : source (method f) bb.number = some bb) (live : bb.number ∈ route)
    (here : siteHooks (method f) bb.number = .trailer ref) : False := by
  have off := (ok hit live).1
  rw [here] at off
  contradiction

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRosterSites
