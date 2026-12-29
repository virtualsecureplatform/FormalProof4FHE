module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGuardCalls

@[expose] public section
/-!
# Pull the checked conditions back through a completed raw block
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGuardBack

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
theorem denied (bad : need i j = .never) (next : later i (some j) mem) : False := by
  rw [later,bad] at next
  exact next
theorem flow (plan : signal i d bb = true)
    (body : bb.body.foldlM step before = some mem)
    (ran : HayateRustUllbcDriver.call h i bb.number s mem bb.exit = some (after,t,ev))
    (ok : leave cleanup false after bb.exit = some (pc,out))
    (next : later i pc out) :
    failed (before (.localSlot d)) = false := by
  cases bad : failed (before (.localSlot d)) with
  | false => rfl
  | true =>
    unfold signal at plan
    split at plan <;> try contradiction
    rename_i test arms fallback term
    rw [term] at ran ok
    cases ran
    split at plan <;> try contradiction
    rename_i slot direct
    obtain ⟨pattern,reject⟩ := Bool.and_eq_true_iff.mp plan
    obtain ⟨n,read,rfl⟩ := HayateRustUllbcExit.switch ok
    have eq := (read_slot direct read).symm.trans (observed pattern body bad)
    cases eq
    exact (denied (beq_iff_eq.mp reject) next).elim

theorem boolean (plan : flag i d b bb = true)
    (body : bb.body.foldlM step before = some mem)
    (ran : HayateRustUllbcDriver.call h i bb.number s mem bb.exit = some (after,t,ev))
    (ok : leave cleanup false after bb.exit = some (pc,out))
    (next : later i pc out) :
    before (.localSlot d) = .bits b.toNat := by
  unfold flag at plan
  split at plan <;> try contradiction
  rename_i test yes no term
  rw [term] at ran ok
  cases ran
  simp only [Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at plan
  obtain ⟨⟨empty,direct⟩,reject⟩ := plan
  rw [empty] at body
  cases body
  rcases HayateRustUllbcExit.branch ok with ⟨read,rfl⟩|⟨read,rfl⟩
  · cases b with
    | false => exact read_slot direct read
    | true => exact (denied reject next).elim
  · cases b with
    | false => exact (denied reject next).elim
    | true => exact read_slot direct read
theorem passing (plan : pass i d bb = true)
    (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (body : bb.body.foldlM step before = some mem)
    (ran : HayateRustUllbcDriver.call (handler (imports f lib) cleanup fuel depth)
       i bb.number s mem bb.exit = some (after,t,ev))
    (ok : leave cleanup false after bb.exit = some (pc,out))
    (next : later i pc out) :
    success (before (.localSlot d)) = true := by
  unfold pass at plan
  split at plan <;> try contradiction
  rename_i slot forwarded
  rw [← followed forwarded body]
  split at plan <;> try contradiction
  · rename_i inv j u term
    rw [term] at ran ok
    cases ok
    exact success_before top hit term ran plan next
  · rename_i j term
    rw [term] at ran ok
    cases ran
    cases ok
    rw [later,beq_iff_eq.mp plan] at next
    exact next
theorem rejected (safe : SafeDrop cleanup) (plan : impossible i bb = true)
    (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (body : bb.body.foldlM step before = some mem)
    (ran : HayateRustUllbcDriver.call (handler (imports f lib) cleanup fuel depth)
       i bb.number s mem bb.exit = some (after,t,ev))
    (ok : leave cleanup false after bb.exit = some (pc,out))
    (next : later i pc out) : False := by
  unfold impossible at plan
  split at plan
  · rename_i bad
    have success := accepted safe plan ran ok next
    have error := wrote_error bad body
    rw [no_error success] at error
    contradiction
  split at plan <;> try contradiction
  · rename_i inv j u term
    rw [term] at ran ok
    cases ok
    rcases Bool.or_eq_true_iff.mp plan with bad|got
    · exact denied (beq_iff_eq.mp bad) next
    exact excludes top hit term ran got next
  · rename_i j term
    rw [term] at ok
    cases ok
    exact denied (beq_iff_eq.mp plan) next
  · rename_i test y n term
    rw [term] at ok
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp plan
    rcases HayateRustUllbcExit.branch ok with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact denied (beq_iff_eq.mp no) next
    exact denied (beq_iff_eq.mp yes) next

theorem backward (safe : SafeDrop cleanup)
    (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (ran : block (handler (imports f lib) cleanup fuel depth) cleanup i bb before s =
      some result) (next : later i result.pc result.heap) :
    holds before (need i bb.number) := by
  obtain ⟨cur,after,body,call,done⟩ := completed ran
  have plan := rule top hit
  cases e : need i bb.number <;> rw [e] at plan
  case any => trivial
  case ok d =>
    cases d with
    | zero =>
      obtain ⟨keep,endPlan⟩ := Bool.and_eq_true_iff.mp plan
      have normalized := accepted safe endPlan call done next
      rw [preserved keep body] at normalized
      exact normalized
    | succ => exact passing plan top hit body call done next
  case flow => exact flow plan body call done next
  case flag => exact boolean plan body call done next
  case never => exact rejected safe plan top hit body call done next
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGuardBack
