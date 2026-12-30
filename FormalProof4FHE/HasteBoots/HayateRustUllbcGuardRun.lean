module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGuardBack

@[expose] public section
/-!
# Prove the Rust poll result from an arbitrary successful continuation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGuardRun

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
open HayateRustUllbcEffects (base store_away)
open HayateRustUllbcStore (store away)
open HayateRustUllbcHeap (Address)
open HayateRustUllbcSeparate
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcGuardMoves (followed observed wrote_error)
open HayateRustUllbcReplay (Good completed)
open HayateRustUllbcEffects (effects Change)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcResultLaws (no_error)
open HayateRustUllbcConditions (source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop later accepted)
open HayateRustUllbcResultCall (executed first_arg)
open HayateRustUllbcResultLaws (expect reflected)
open HayateRustUllbcGuardCalls (success_before excludes)
open HayateRustUllbcGuardCheck (rule poll)
open HayateRustUllbcGuardBack (backward)
open HayateRustUllbcDriver (run)
open HayateRustUllbcStackReturn (Returned)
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
variable {addr : Address} {values : List Datum}
variable {before final : Heap} {gas : Nat}
variable {dst : Nat}
theorem continuation (safe : SafeDrop cleanup) (top : i < count)
    (ok : run (handler (imports f lib) cleanup fuel depth) cleanup i gas pc mem s =
      some (out,t)) (good : Good i none out) : later i pc mem := by
  induction gas generalizing pc mem s with
  | zero =>
    cases pc with
    | none => cases ok; exact good
    | some => contradiction
  | succ gas ih =>
    cases pc with
    | none => cases ok; exact good
    | some j =>
      obtain ⟨bb,res,hit,ran,tail⟩ := HayateRustUllbcDriver.split ok
      have necessary := backward safe top (source_mem hit) ran (ih tail)
      rw [source_number hit] at necessary
      exact necessary
/-- Success of the remaining Rust computation forces the tag at
    this call, before any interpretation as a protocol operation. -/
theorem poll_value (safe : SafeDrop cleanup)
    (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u)
    (pos : first i bb inv = some (.invoke ref d how job))
    (ok : run (handler (imports f lib) cleanup fuel depth) cleanup i gas (some j) mem s =
      some (out,t)) (good : Good i none out) :
    inv.dest.direct = some d ∧ holds mem (required d how) := by
  have need := continuation safe top ok good
  obtain ⟨dst,eq⟩ := poll top hit term pos
  rw [later,eq] at need
  exact ⟨dst,need⟩

def accepts : Poll → Datum → Prop
  | .result, v => success v = true
  | .expectTrue, v => v = .bits 1
  | .expectFalse, v => v = .bits 0

theorem accepts_iff :
    holds mem (required d how) ↔ accepts how (mem (.localSlot d)) := by cases how <;> rfl
theorem reply {ans : Reply}
    (safe : SafeDrop cleanup) (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u)
    (pos : first i bb inv = some (.invoke ref d how job))
    (wrote : write after inv.dest ans.value = some mem)
    (ok : run (handler (imports f lib) cleanup fuel depth) cleanup i gas (some j) mem s =
      some (out,t)) (good : Good i none out) :
    accepts how ans.value := by
  obtain ⟨dst,ok⟩ := poll_value safe top hit term pos ok good
  rw [accepts_iff,assigned dst wrote] at ok
  exact ok

theorem private_reply {ans : Reply} {changed : Heap} {init : S} {n : Nat}
    (safe : SafeDrop cleanup) (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u)
    (pos : first i bb inv = some (.invoke ref d how job))
    (called : Returned (imports f lib) cleanup fuel depth k init after req inv mem s
      ev n final changed ans)
    (ok : run (handler (imports f lib) cleanup fuel depth) cleanup i gas (some j) mem s =
      some (out,t)) (good : Good i none out) : accepts how ans.value :=
  reply safe top hit term pos called.assigned ok good
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGuardRun
