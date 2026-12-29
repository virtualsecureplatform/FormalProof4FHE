module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerTargets

@[expose] public section
/-!
# Verify the active callback and calling convention at a prepared parallel request
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerLink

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
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d u closure : Nat} {bb : BasicBlock} {ref job : SiteRef}
    {inv : Invocation} {req : Request} {mem after : Heap} {enumerated : Bool}
theorem block (top : i < count) (hit : bb ∈ (sourceBody i).blocks) :
    check i bb = true :=
  List.all_eq_true.mp (List.all_eq_true.mp verified.1 i (List.mem_range.mpr top)) bb hit

theorem identified (chosen : lookup d = some (k,closure,enumerated)) :
    k < count ∧ workerImplementation d = some ((sourceBody k).decl,closure,enumerated) := by
  obtain ⟨⟨decl,c,b⟩,fn,rest⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨n,sel,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨ok,rfl⟩ := HayateRustUllbcTargets.indexed sel
  exact ⟨ok,fn⟩

theorem resolved (args : prepare mem inv = some (req,after)) :
    resolve req.func = raw inv.func := by
  obtain ⟨_,_,cur,ok,_⟩ := HayateRustUllbcCall.prepared args
  rcases req with ⟨call,fn,values⟩
  cases e : inv.func <;> rw [e,HayateRustUllbcCall.resolve] at ok <;>
    first | cases ok; rfl | skip
  obtain ⟨⟨value,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp ok
  cases value <;> first | contradiction | cases got; rfl

theorem at_site (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (label : siteHooks i bb.number = .worker ref job) (term : bb.exit = .call inv j u) :
    (body i ref).isNone = true ∧ ∃ n c mode, raw inv.func = some (n,c,mode) ∧
      inv.func.path = methodName ∧ inv.args.length = 2 ∧ body i job = some n ∧
      (sourceBody n).arity = 2 ∧ paths n = [] ∧ checked n = true := by
  have h := block top hit
  simp only [check,label,term,checkWorker] at h
  cases e : raw inv.func with
  | none => rw [e] at h; contradiction
  | some r =>
    obtain ⟨n,c,b⟩ := r
    simp only [e,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨name,len⟩,lib⟩,fn⟩,arity⟩,empty⟩,ok⟩ := h
    exact ⟨lib,n,c,b,rfl,name,len,fn,arity,empty,ok⟩

theorem callback (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (label : siteHooks i bb.number = .worker ref job) (term : bb.exit = .call inv j u)
    (args : prepare mem inv = some (req,after)) :
    implementation i bb.number req.func = none ∧
    ∃ n c mode, resolve req.func = some (n,c,mode) ∧ req.values.length = 2 ∧
      target i job = .body n ∧ n < count ∧ (sourceBody n).arity = 2 ∧
      paths n = [] ∧ checked n = true := by
  obtain ⟨lib,n,c,b,chosen,_,len,fn,arity,empty,ok⟩ := at_site top hit label term
  constructor
  · rw [HayateRustUllbcTargets.resolved _ _ args,
      (HayateRustUllbcCallees.at_call top hit term).2.1,label,primary,Option.bind_some]
    exact Option.isNone_iff_eq_none.mp lib
  refine ⟨n,c,b,(resolved args).trans chosen,(HayateRustUllbcCall.prepared args).2.1.trans len,
    ?_,?_,arity,empty,ok⟩
  · rw [body] at fn
    cases e : target i job <;> rw [e] at fn <;> cases fn; rfl
  · cases e : inv.func <;> rw [e] at chosen <;> try contradiction
    exact (identified chosen).1

theorem primary_not_body (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (label : siteHooks i bb.number = .worker ref job) (term : bb.exit = .call inv j u)
    (isBody : target i ref = .body k) : False := by
  have h := (at_site top hit label term).1
  rw [body,isBody] at h
  contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerLink
