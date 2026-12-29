module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerLink

@[expose] public section
/-!
# Separate private calls from calls with indexed worker callbacks
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerPosition

open HayateRustSource (sourceBody siteHooks releaseLayout count workerImplementation)
open HayateRustUllbc (BasicBlock Invocation Target)
open HayateRustUllbcCall (Function Request Reply prepare)
open HayateRustUllbcHeap (Datum Heap Address)
open HayateRustUllbcTargets (index implementation)
open HayateRustUllbcCallSites (primary body)
open HayateRustUllbcProjection (Hook callee)
open HayateRustUllbcWriteback (paths)
open HayateRustUllbcExit (checked success)
open HayateRustReturnValues (target)
open HayateRustMir (SiteRef)
open HayateRustUllbcWorkerTargets
open HayateRustUllbcPhases (Phase phases instructions)
open HayateRustMir (Instruction Poll)
open HayateRustUllbcCallPosition (Head located)
open HayateRustUllbcPrivateEvent (head)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d u closure : Nat} {bb : BasicBlock} {ref job : SiteRef}
    {inv : Invocation} {req : Request} {mem after : Heap} {enumerated : Bool}
variable {op : Instruction} {p : Phase} {how : Poll} {opt : Option SiteRef}
theorem from_callee {label : Hook} {dst : Nat}
    (first : ((callee releaseLayout label inv).interpret dst)[0]? =
      some (.invoke ref d how (some job))) : label = .worker ref job := by
  unfold callee at first
  split at first
  · cases first
  cases label <;> simp only at first <;> try contradiction
  all_goals first
    | cases first <;> rfl
    | split at first <;> cases first
    | have e := HayateRustUllbcCallPrefix.unnamed inv dst
      rw [first] at e
      contradiction
theorem worker (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (ph : (phases i bb)[k]? = some p)
    (pos : (instructions i bb)[k]? = some (.invoke ref d how (some job)))
    (act : p.action = .invoke inv)
    (args : prepare mem inv = some (req,after)) :
    implementation i bb.number req.func = none ∧
    ∃ n c mode, resolve req.func = some (n,c,mode) ∧ req.values.length = 2 ∧
      target i job = .body n ∧ n < count ∧ (sourceBody n).arity = 2 ∧
      paths n = [] ∧ checked n = true := by
  obtain ⟨_,_,_,_,term,first⟩ := located ph pos (.invoke act)
  exact HayateRustUllbcWorkerLink.callback top hit (from_callee first) term args
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerPosition
