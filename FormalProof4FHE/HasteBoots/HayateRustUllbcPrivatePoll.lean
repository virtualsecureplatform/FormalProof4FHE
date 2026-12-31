module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateKinds

@[expose] public section
/-!
# Derive the poll and the Rust return check for each monitored private method
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPrivatePoll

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
open HayateRustUllbcProjection (regular)
open HayateRustUllbcWorkerLink (primary_not_body)
open HayateRustUllbcCallPrefix (unnamed)
open HayateRustUllbcPrivateKinds (at_site matchesShape)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d u closure : Nat} {bb : BasicBlock} {ref job : SiteRef}
    {inv : Invocation} {req : Request} {mem after : Heap} {enumerated : Bool}
variable {op : Instruction} {p : Phase} {how : Poll} {opt : Option SiteRef}
variable {label : Hook} {n dst : Nat}
theorem visit_kind (shape : matchesShape label inv n = true)
    (first : ((callee releaseLayout label inv).interpret dst)[0]? = some (.visit ref)) :
    checked n = false ∧ n ≠ HayateRustSource.multiPath.id := by
  unfold callee at first
  split at first
  · cases first
  cases label <;> try contradiction
  case visit =>
    simpa only [matchesShape,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] using shape
  case «call» => simp only at first; split at first <;> cases first
  case predicate => cases first

theorem invoke_kind (shape : matchesShape label inv n = true)
    (first : ((callee releaseLayout label inv).interpret dst)[0]? =
      some (.invoke ref d how opt)) :
    opt = none ∧ ((how = .result ∧ checked n = true) ∨
      (how = .expectTrue ∧ checked n = false ∧ n = HayateRustSource.multiPath.id)) := by
  unfold callee at first
  split at first
  · cases first
  cases label <;> try contradiction
  case visit => cases first
  case «call» =>
    obtain ⟨checked,ty⟩ := Bool.and_eq_true_iff.mp shape
    simp only [ty,ite_true] at first
    cases first
    exact ⟨rfl,.inl ⟨rfl,checked⟩⟩
  case predicate =>
    cases first
    simp [matchesShape] at shape
    exact ⟨rfl,.inr ⟨rfl,shape.1.2,shape.1.1⟩⟩

theorem visit_target (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (ph : (phases i bb)[k]? = some p)
    (pos : (instructions i bb)[k]? = some (.visit ref))
    (internal : target i ref = .body n) :
    checked n = false ∧ n ≠ HayateRustSource.multiPath.id := by
  obtain ⟨inv,seen⟩ := head top hit ph pos rfl internal
  obtain ⟨_,_,_,_,term,first⟩ := located ph pos seen
  have site := HayateRustUllbcCallPrefix.site ph pos seen (ref := ref) rfl
  exact visit_kind (at_site top hit term site internal) first

theorem visit (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (ph : (phases i bb)[k]? = some p)
    (pos : (instructions i bb)[k]? = some (.visit ref))
    (internal : target i ref = .body n) : checked n = false :=
  (visit_target top hit ph pos internal).1

theorem poll (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (ph : (phases i bb)[k]? = some p)
    (pos : (instructions i bb)[k]? = some (.invoke ref d how opt))
    (internal : target i ref = .body n) :
    opt = none ∧ ((how = .result ∧ checked n = true) ∨
      (how = .expectTrue ∧ checked n = false ∧ n = HayateRustSource.multiPath.id)) := by
  obtain ⟨inv,seen⟩ := head top hit ph pos rfl internal
  obtain ⟨_,_,_,_,term,first⟩ := located ph pos seen
  have site := HayateRustUllbcCallPrefix.site ph pos seen (ref := ref) rfl
  exact invoke_kind (at_site top hit term site internal) first
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPrivatePoll
