module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcDigestReceiver

@[expose] public section
/-!
# Preserve both sides of the receiver interpretation throughout tablePaths
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableState

open HayateRustSource (sourceBody siteHooks count digestBodies)
open HayateRustUllbc (BasicBlock Invocation Target)
open HayateRustUllbcCall (Request Reply Service prepare)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcTargets (implementation route)
open HayateRustUllbcWorkerTargets (resolve raw)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcDriver (Handler Next block run)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcStack (Child Imports Frame children handler)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcWorkerLibrary (libraryFor scheduled)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcWorkerInputs (Plan)
open HayateRustMir (SiteRef)
open HayateRustUllbcDigestSites (check hashing separate Digests verified)
open HayateRustUllbcWorkerAdapters (active)
open HayateRustUllbcLocalReceipt (entered)
open HayateRustUllbcConditions (source_mem)
open HayateRustUllbcDigestCalls (Stable call)
open HayateRustSource
open HayateRustUllbcPhases (instructions)
open HayateRustMir (Instruction Poll)
open HayateRustUllbcDigestReceiver (step_state nested)
open HayateRustUllbcProjection (Hook)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d u c fuel depth : Nat} {bb : BasicBlock} {inv : Invocation}
    {req : Request} {mem after out : Heap} {s t : S} {ans : Reply}
    {lib : Imports S} {cleanup : Dispose} {child : Child S} {ref : SiteRef}
    {p : Local} {orders : Order S} {env h : Handler S} {r : Next S}
    {mode : Bool} {a : Plan} {ns : List Nat} {xs : List Datum} {pc : Option Nat}
variable {dig : Digests} {gas : Nat}
variable {n : Nat} {how : Poll} {op : Instruction}
/-- Up to and including block four the only projected call is the
    batch. Block six has a separate result hook after the batch. -/
def localOp : Instruction → Bool
  | .visit _ | .invoke _ _ _ none => false
  | _ => true

def noTrailer : Hook → Bool
  | .trailer _ => false
  | _ => true
theorem verified :
    tablePaths.id ∈ digestBodies ∧
    (sourceBody tablePaths.id).blocks.all (fun b =>
      (decide (4 < b.number) || (instructions tablePaths.id b).all localOp) &&
      noTrailer (siteHooks tablePaths.id b.number)) = true := by
  decide +kernel

theorem instructions_local (hit : bb ∈ (sourceBody tablePaths.id).blocks)
    (early : bb.number ≤ 4) (pos : (instructions tablePaths.id bb)[n]? = some op) : localOp op = true := by
  have test := Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified.2 bb hit)
  have ok := test.1
  simp only [decide_eq_false (Nat.not_lt.mpr early),Bool.false_or] at ok
  exact List.all_eq_true.mp ok op (List.mem_of_getElem? pos)

theorem no_trailer (hit : bb ∈ (sourceBody tablePaths.id).blocks)
    (label : siteHooks tablePaths.id bb.number = .trailer ref) : False := by
  have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified.2 bb hit)).2
  rw [label] at test
  contradiction
theorem preserves (hit : bb ∈ (sourceBody tablePaths.id).blocks)
    (ran : block (handler (libraryFor p orders (separate dig env)) cleanup fuel depth)
      cleanup tablePaths.id bb mem s = some r) : r.state = s :=
  step_state (nested p orders dig env cleanup fuel depth) verified.1 hit ran
theorem early (hit : bb ∈ (sourceBody tablePaths.id).blocks)
    (ran : block h cleanup tablePaths.id bb mem s = some r)
    (pc : r.pc = some n) (small : n ≤ 4) : bb.number ≤ 4 := by
  rcases HayateRustUllbcTableSize.cases_table hit with rfl|rfl|rfl|rfl
  · exact Nat.zero_le _
  · decide +kernel
  · obtain ⟨_,_,_,_,exit⟩ := HayateRustUllbcReplay.completed ran
    have next : r.pc = some 6 := (Prod.mk.inj (Option.some.inj exit)).1.symm
    have eq := Option.some.inj (pc.symm.trans next)
    omega
  · obtain ⟨_,cur,_,_,exit⟩ := HayateRustUllbcReplay.completed ran
    change ((HayateRustUllbcExit.result false cur).bind
      fun _ => some (none,cur)) = some (r.pc,r.heap) at exit
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp exit
    have next : r.pc = none := (Prod.mk.inj (Option.some.inj eq)).1.symm
    rw [pc] at next
    contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableState
