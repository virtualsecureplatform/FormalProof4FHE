module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGuardCheck
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGuardTail

@[expose] public section
/-!
# Pull successful continuations back through evaluated Rust Result operations
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGuardCalls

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
theorem unpacked
    (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u)
    (ran : invoke (handler (imports f lib) cleanup fuel depth) i bb.number s mem inv =
      some (out,t,ev))
    (pos : first i bb inv = some (.unwrap d)) :
    ∃ ty, success (mem (.localSlot d)) = true ∧
      ∃ dst, inv.dest.direct = some dst ∧
        mem (.localSlot d) = .data ty (some 0) [out (.localSlot dst)] := by
  have h := HayateRustUllbcGuardCheck.guard top hit term
  rw [pos,entry] at h
  split at h <;> try contradiction
  rename_i decl ty chosen
  have dest := (HayateRustUllbcResultCall.identified top hit term chosen).2.2.2.2.2.1
  obtain ⟨dst,eq⟩ := Option.isSome_iff_exists.mp dest
  obtain ⟨_,_,args,ok,_⟩ := executed top hit term chosen eq ran
  obtain ⟨_,hd⟩ := first_arg top hit term chosen (beq_iff_eq.mp h) args
  rw [hd] at ok
  exact ⟨ty,(expect ok).1,dst,eq,(expect ok).2⟩
theorem necessary {x : Datum} {xs : List Datum}
    (ok : eval f id op mem (x :: xs) = some (out (.localSlot dst)))
    (plan : (match op with
      | .expect .. => true
      | .branch .. => need i j == .flow dst
      | .map .. | .mapErr .. => need i j == .ok dst
      | .residual .. => false) = true)
    (next : later i (some j) out) : success x = true := by
  cases op with
  | expect => exact (expect ok).1
  | residual => contradiction
  | branch =>
    rw [later,beq_iff_eq.mp plan] at next
    exact reflected ok next
  | map | mapErr =>
    rw [later,beq_iff_eq.mp plan] at next
    exact reflected ok (no_error next)

theorem success_before
    (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u)
    (ran : invoke (handler (imports f lib) cleanup fuel depth) i bb.number s mem inv =
      some (out,t,ev))
    (plan : continuing i j inv d = true) (next : later i (some j) out) :
    success (mem (.localSlot d)) = true := by
  unfold continuing at plan
  split at plan <;> try contradiction
  rename_i slot id op dst chosen
  obtain ⟨src,kind⟩ := Bool.and_eq_true_iff.mp plan
  obtain ⟨req,after,args,ok,_⟩ := executed top hit term chosen dst ran
  obtain ⟨xs,hd⟩ := first_arg top hit term chosen (beq_iff_eq.mp src) args
  rw [hd] at ok
  cases op <;> exact necessary (i := i) (j := j) ok kind next
theorem excludes
    (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u)
    (ran : invoke (handler (imports f lib) cleanup fuel depth) i bb.number s mem inv =
      some (out,t,ev))
    (plan : residual i j inv = true) (next : later i (some j) out) : False := by
  unfold residual at plan
  split at plan <;> try contradiction
  rename_i _ _ _ _ chosen
  obtain ⟨dst,shape⟩ := Bool.and_eq_true_iff.mp plan
  obtain ⟨_,_,_,ok,_⟩ := executed top hit term chosen (beq_iff_eq.mp dst) ran
  rw [later,beq_iff_eq.mp shape] at next
  have bad := HayateRustUllbcResultLaws.residual ok
  rw [no_error next] at bad
  contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGuardCalls
