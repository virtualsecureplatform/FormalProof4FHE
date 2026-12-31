module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlotExecution

@[expose] public section
/-!
# Slot call sites and return marker for the release body
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSlotSites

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

open HayateRustUllbcStackedServices (span)
open HayateRustUllbcSlotFrame (method route)
open HayateRustMir (Instruction SiteRef Poll)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcTableState (noTrailer)
variable {op : Instruction} {ref : SiteRef} {how : Poll} {ph : Phase} {answer : Option SiteRef}


theorem located (hit : source method bb.number = some bb) (here : bb.number ∈ route) :
    bb = raw method 0 ∨
    bb = raw method 2 ∨
    bb = raw method 4 ∨
    bb = raw method 7 ∨
    bb = raw method 8 ∨
    bb = raw method 9 ∨
    bb = raw method 10 ∨
    bb = raw method 12 ∨
    bb = raw method 14 ∨
    bb = raw method 16 ∨
    bb = raw method 17 ∨
    bb = raw method 18 ∨
    bb = raw method 19 ∨
    bb = raw method 20 ∨
    bb = raw method 21 ∨
    bb = raw method 22 := by
  have h := List.mem_map_of_mem (f := source method) here
  rw [hit] at h
  have eq : route.map (source method) =
      [raw method 0,
        raw method 2,
        raw method 4,
        raw method 7,
        raw method 8,
        raw method 9,
        raw method 10,
        raw method 12,
        raw method 14,
        raw method 16,
        raw method 17,
        raw method 18,
        raw method 19,
        raw method 20,
        raw method 21,
        raw method 22].map some := rfl
  rw [eq] at h
  simpa only [List.map_cons,List.map_nil,List.mem_cons,Option.some.injEq,
    List.not_mem_nil,or_false] using h

local instance : DecidableEq SiteRef := by
  intro x y
  rcases x with ⟨l,f,n⟩
  rcases y with ⟨l',f',n'⟩
  exact decidable_of_iff (l = l' ∧ f = f' ∧ n = n')
    ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,SiteRef.mk.inj⟩

def test (j k : Nat) : Instruction → Bool
  | .put .. => true
  | .visit ref =>
      decide (j = 10 ∧ k = 3 ∧ ref = ⟨1,0,20⟩) ||
      decide (j = 12 ∧ k = 13 ∧ ref = ⟨2,0,24⟩) ||
      decide (j = 16 ∧ k = 1 ∧ ref = ⟨3,0,32⟩) ||
      decide (j = 18 ∧ k = 3 ∧ ref = ⟨4,0,36⟩) ||
      decide (j = 19 ∧ k = 7 ∧ ref = ⟨5,0,38⟩) ||
      decide (j = 9 ∧ k = 1 ∧ ref = ⟨6,0,18⟩)
  | _ => false

def valid (bb : BasicBlock) :=
  if bb.number ∈ route then
    noTrailer (siteHooks method bb.number) &&
      (List.range (instructions method bb).length).all fun k =>
        ((instructions method bb)[k]?).all (test bb.number k)
  else true

theorem verified : (sourceBody method).blocks.all valid = true := by decide +kernel

theorem ok (hit : source method bb.number = some bb) (live : bb.number ∈ route) :
    noTrailer (siteHooks method bb.number) = true ∧
    (List.range (instructions method bb).length).all (fun k =>
      ((instructions method bb)[k]?).all (test bb.number k)) = true := by
  have h := List.all_eq_true.mp verified bb (source_mem hit)
  rwa [valid,ite_eq_left live,Bool.and_eq_true] at h

theorem step (hit : source method bb.number = some bb) (live : bb.number ∈ route)
    (pos : (instructions method bb)[k]? = some op) : test bb.number k op = true := by
  have h := List.all_eq_true.mp (ok hit live).2 k
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).choose)
  rw [pos] at h
  exact h

theorem visits (hit : source method bb.number = some bb) (live : bb.number ∈ route)
    (pos : (instructions method bb)[k]? = some (.visit ref)) :
    (bb.number = 10 ∧ k = 3 ∧ ref = ⟨1,0,20⟩) ∨
    (bb.number = 12 ∧ k = 13 ∧ ref = ⟨2,0,24⟩) ∨
    (bb.number = 16 ∧ k = 1 ∧ ref = ⟨3,0,32⟩) ∨
    (bb.number = 18 ∧ k = 3 ∧ ref = ⟨4,0,36⟩) ∨
    (bb.number = 19 ∧ k = 7 ∧ ref = ⟨5,0,38⟩) ∨
    (bb.number = 9 ∧ k = 1 ∧ ref = ⟨6,0,18⟩) := by
  have h := step hit live pos
  simpa only [test,Bool.or_eq_true,decide_eq_true_eq,or_assoc] using h

theorem marker9 (hit : source method bb.number = some bb) (here : bb.number = 9)
    (phase : (phases method bb)[1]? = some ph) : ph.action = .emit := by
  rw [here] at hit
  have eq : source method 9 = some (raw method 9) := rfl
  cases eq.symm.trans hit
  let end₀ := (phases method (raw method 9))[1]'(by decide +kernel)
  have e : (phases method (raw method 9))[1]? = some end₀ := rfl
  rw [← Option.some.inj (e.symm.trans phase)]
  rfl

theorem no_trailer (hit : source method bb.number = some bb) (live : bb.number ∈ route)
    (here : siteHooks method bb.number = .trailer ref) : False := by
  have off := (ok hit live).1
  rw [here] at off
  contradiction

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSlotSites
