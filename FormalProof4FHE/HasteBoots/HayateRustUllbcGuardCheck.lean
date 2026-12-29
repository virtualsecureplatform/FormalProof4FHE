module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGuardBlocks

@[expose] public section
/-!
# Verify the return invariant at every ULLBC block and monitored invocation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGuardCheck

open HayateRustSource (sourceBody siteHooks releaseLayout count resultImplementation ResultOp)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Function Request Reply prepare)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcExit (checked success Dispose)
open HayateRustUllbcDriver (Handler Receipt invoke answer)
open HayateRustUllbcStack (Imports Child handler children)
open HayateRustUllbcResult
open HayateRustUllbcTargets (index)
open HayateRustUllbcInput (Input call)
open HayateRustUllbcProjection (regular)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcResultSites
open HayateRustUllbcStore (write replace root_eq)
open HayateRustUllbcMove (takeAll take)
open HayateRustSource (returnNeeds ReturnNeed equivalentDecls)
open HayateRustUllbc (End Step Value Place)
open HayateRustUllbcRvalue (step assign evaluate ascribe)
open HayateRustUllbcProjection (Hook)
open HayateRustUllbcHeap (Root address operand read)
open HayateRustUllbcExit (leave choose drop readBits)
open HayateRustUllbcDriver (Next block)
open HayateRustUllbcGuards
open HayateRustUllbcProjection (callee)
open HayateRustMir (Instruction Poll SiteRef)
open HayateRustUllbcGuardBlocks
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n u : Nat} {bb : BasicBlock} {inv : Invocation}
    {req : Request} {mem after out : Heap} {s t : S} {ev : Option Receipt}
variable {op : ResultOp} {f : Payload} {lib : Imports S} {cleanup : Dispose}
    {fuel depth id : Nat}
variable {p : Place} {v : Datum} {test : Operand} {st : Step} {rhs : Value} {xs : List Step}
    {e : End} {pc : Option Nat} {result : Next S} {h : Handler S}
variable {how : Poll} {ref : SiteRef} {job : Option SiteRef} {b : Bool}
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem verified :
    (List.range count).all (fun i => (sourceBody i).blocks.all (check i)) = true := by
  decide +kernel
theorem rule (top : i < count) (hit : bb ∈ (sourceBody i).blocks) :
    condition i bb (need i bb.number) = true :=
  (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp verified i (List.mem_range.mpr top)) bb hit)).1

theorem guard (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) :
    entry i j inv (first i bb inv) = true := by
  have h := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp verified i (List.mem_range.mpr top)) bb hit)).2
  rw [term] at h
  exact h

theorem poll (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u)
    (pos : first i bb inv = some (.invoke ref d how job)) :
    inv.dest.direct = some d ∧ need i j = required d how := by
  have h := guard top hit term
  rw [pos,entry] at h
  exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1,
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGuardCheck
