module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGuardRun

@[expose] public section
/-!
# Check the seven version and dimension guards against the rejecting branches
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGuardCompare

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
open HayateRustUllbcGuardRun (accepts poll_value accepts_iff)
open HayateRustUllbcPhases (Phase phases ending invocation instructions localStep count_eq)
open HayateRustUllbcProjection (statements)
open HayateRustUllbcSchedule (clear schedule)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcEvent (Event)
open HayateRustUllbcOperands (Operands)
open HayateRustUllbcCallPosition (Head located)
open HayateRustUllbcCall (Service)
open HayateRustMir (Statement Callee)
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
variable {ph : Phase} {service : Service} {oper : Operands}
    {post : Heap} {op₀ : Instruction} {ds : List Nat}
def lastOnly (test : Operand) : List Instruction → Bool
  | [] => true
  | .invoke _ d _ _ :: rest => rest.isEmpty && test.direct == some d
  | _ :: rest => lastOnly test rest

def check (i : Nat) (bb : BasicBlock) : Bool :=
  match siteHooks i bb.number with
  | .comparison _ =>
    match bb.exit with
    | .bool test yes _ =>
      need i yes == .never && (schedule bb.body).finalDead.isEmpty &&
        lastOnly test (instructions i bb)
    | _ => false
  | _ => true

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 130000 in
theorem verified :
    (List.range count).all (fun i => (sourceBody i).blocks.all (check i)) = true := by
  decide +kernel
theorem at_end {ops : List Instruction}
    (all : lastOnly test ops = true)
    (pos : ops[k]? = some (.invoke ref d how job)) :
    k+1 = ops.length ∧ test.direct = some d := by
  induction ops generalizing k with
  | nil => contradiction
  | cons op rest ih =>
    cases op with
    | invoke =>
      obtain ⟨emp,eq⟩ := Bool.and_eq_true_iff.mp all
      cases List.isEmpty_iff.mp emp
      cases k <;> cases pos
      exact ⟨rfl,beq_iff_eq.mp eq⟩
    | _ =>
      cases k with
      | zero => cases pos
      | succ =>
        obtain ⟨len,eq⟩ := ih all pos
        exact ⟨congrArg Nat.succ len,eq⟩

theorem comparison (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (name : siteHooks i bb.number = .comparison ref)
    (pos : (instructions i bb)[k]? = some (.invoke ref d how job)) :
    ∃ test yes no, bb.exit = .bool test yes no ∧ need i yes = .never ∧
      (schedule bb.body).finalDead = [] ∧ k+1 = (phases i bb).length ∧ test.direct = some d := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp verified i (List.mem_range.mpr top)) bb hit
  simp only [check,name] at h
  split at h <;> try contradiction
  rename_i test yes no term
  simp only [Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at h
  rw [count_eq]
  exact ⟨_,_,_,term,h.1.1,h.1.2,at_end h.2 pos⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGuardCompare
