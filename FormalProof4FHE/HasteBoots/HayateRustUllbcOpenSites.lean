module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenGuards

@[expose] public section
/-!
# Identify every projected child and the successful borrowed return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenSites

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
open HayateRustUllbcOpenStage (Pre Prefix At Advanced Reached nextIndex leaves route)
open HayateRustUllbcOpenSuccess (Accept)
open HayateRustUllbcOpenLeaf (Hashes)
open HayateRustUllbcOpenVote (Authenticated)
local notation "nextPC" => HayateRustUllbcOpenStage.target

open HayateRustMir (Instruction SiteRef Poll)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcTableState (noTrailer)
variable {op : Instruction} {ref : SiteRef} {how : Poll} {ph : Phase} {answer : Option SiteRef}

def leafSite : SiteRef := ⟨2,0,64⟩
def checkSite : SiteRef := ⟨1,0,62⟩
def returnSite : SiteRef := ⟨3,0,78⟩

local instance : DecidableEq SiteRef := by
  intro x y
  rcases x with ⟨l,f,n⟩
  rcases y with ⟨l',f',n'⟩
  exact decidable_of_iff (l = l' ∧ f = f' ∧ n = n')
    ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,SiteRef.mk.inj⟩

def test (j k : Nat) : Instruction → Bool
  | .put .. => true
  | .visit ref => decide (j = 32 ∧ k = 1 ∧ ref = leafSite) ||
      decide (j = 39 ∧ k = 0 ∧ ref = returnSite)
  | .invoke ref d .expectTrue none => decide (j = 31 ∧ k = 5 ∧ ref = checkSite ∧ d = 51)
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
    (bb.number = 32 ∧ k = 1 ∧ ref = leafSite) ∨
      (bb.number = 39 ∧ k = 0 ∧ ref = returnSite) := by
  have h := step hit live pos
  simpa only [test,Bool.or_eq_true,decide_eq_true_eq] using h

theorem invokes (hit : source method bb.number = some bb) (live : bb.number ∈ route)
    (pos : (instructions method bb)[k]? = some (.invoke ref d how answer)) :
    bb.number = 31 ∧ k = 5 ∧ ref = checkSite ∧ d = 51 ∧ how = .expectTrue ∧ answer = none := by
  have h := step hit live pos
  cases how <;> cases answer <;> simp [test] at h ⊢
  exact h

theorem marker39 (hit : source method bb.number = some bb) (here : bb.number = 39)
    (phase : (phases method bb)[0]? = some ph) : ph.action = .emit := by
  rw [here] at hit
  have eq : source method 39 = some (raw method 39) := rfl
  cases eq.symm.trans hit
  let end₀ := (phases method (raw method 39))[0]'(by decide +kernel)
  have e : (phases method (raw method 39))[0]? = some end₀ := rfl
  rw [← Option.some.inj (e.symm.trans phase)]
  rfl

theorem no_trailer (hit : source method bb.number = some bb) (live : bb.number ∈ route)
    (here : siteHooks method bb.number = .trailer ref) : False := by
  have off := (ok hit live).1
  rw [here] at off
  contradiction

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenSites
